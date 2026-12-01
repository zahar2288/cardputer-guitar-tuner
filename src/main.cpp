/*
 * Тюнер для гитары — M5Stack Cardputer ADV
 * Микрофон: встроенный (через M5Unified Mic_Class)
 * Алгоритм: YIN (автокорреляционный детектор основного тона)
 *
 * Режимы:
 *   - Chromatic: любая нота
 *   - Пресеты строев (Standard EADGBE, Midwest FACGCE, Drop D, ...):
 *     тюнер сам определяет, какую струну вы настраиваете, и показывает
 *     отклонение именно от её целевой ноты
 *
 * Управление:
 *   ,  и  /   — предыдущий / следующий строй
 *   1 .. 6    — зафиксировать струну (6 = самая толстая, 1 = самая тонкая);
 *               повторное нажатие или 0 — вернуть автоопределение
 *   [  и  ]   — усиление микрофона (меньше / больше)
 *   ;  и  .   — порог срабатывания (выше / ниже)
 *   -  и  =   — понизить / повысить эталон A4 (415..466 Гц)
 *   r         — сбросить A4 = 440 Гц
 *   o         — повернуть изображение (запоминается после выключения)
 */

#include <Arduino.h>
#include <Preferences.h>
#include <M5Cardputer.h>
#include <math.h>

// ---------------- Параметры анализа ----------------
static const uint32_t SAMPLE_RATE = 16000;
static const int  W        = 1024;                 // окно анализа
static const int  TAU_MAX  = 288;                  // ~55 Гц минимум
static const int  TAU_MIN  = 11;                   // ~1450 Гц максимум
static const int  REC_LEN  = W + TAU_MAX + 64;     // длина записи
static const float YIN_THRESHOLD = 0.15f;

// Размер интерфейса (рисуется в спрайт и затем поворачивается под экран)
static const int UI_W = 240;
static const int UI_H = 135;

static int16_t recBuf[REC_LEN];

// ---------------- Строи ----------------
// MIDI-номера струн от самой толстой (6) к самой тонкой (1)
struct Tuning {
  const char* name;
  bool        flats;       // показывать бемоли (Eb вместо D#)
  uint8_t     midi[6];
};

static const Tuning TUNINGS[] = {
  {"Chromatic",         false, { 0,  0,  0,  0,  0,  0}},
  {"Standard EADGBE",   false, {40, 45, 50, 55, 59, 64}},
  {"Midwest FACGCE",    false, {41, 45, 48, 55, 60, 64}},
  {"Drop D",            false, {38, 45, 50, 55, 59, 64}},
  {"Half step down",    true,  {39, 44, 49, 54, 58, 63}},
  {"Full step down",    false, {38, 43, 48, 53, 57, 62}},
  {"DADGAD",            false, {38, 45, 50, 55, 57, 62}},
  {"Open G  DGDGBD",    false, {38, 43, 50, 55, 59, 62}},
  {"Open D  DADF#AD",   false, {38, 45, 50, 54, 57, 62}},
};
static const int NUM_TUNINGS = sizeof(TUNINGS) / sizeof(TUNINGS[0]);

// ---------------- Состояние ----------------
static float   refA4      = 440.0f;
static float   rmsThresh  = 60.0f;    // порог сигнала (в единицах int16, после усиления)
static float   micGain    = 2.0f;     // программное усиление поверх аппаратного
static float   curRms     = 0.0f;

static int     tuningIdx    = 1;      // по умолчанию Standard
static int     lockedString = -1;     // -1 = авто, 0..5 = индекс (0 — самая толстая)
static bool    tuned[6]     = {false, false, false, false, false, false};

static float   dispFreq   = 0.0f;
static int     dispNote   = -1;       // MIDI номер (цель или найденная нота)
static int     dispStr    = -1;       // индекс струны (в режиме пресета)
static float   dispCents  = 0.0f;
static uint32_t lastSignalMs = 0;
static const uint32_t HOLD_MS = 700;

M5Canvas canvas(&M5Cardputer.Display);
Preferences prefs;

// ---------------- Ориентация экрана ----------------
struct ViewState { uint8_t rot; int16_t angle; };
static ViewState views[8];
static int numViews = 0;
static int viewIdx  = 0;

// Собираем все варианты: аппаратные повороты 0..3, а если экран при этом
// "портретный" — дополнительно программный поворот содержимого на 90/270.
static void buildViews() {
  numViews = 0;
  for (int r = 0; r < 4; r++) {
    M5Cardputer.Display.setRotation(r);
    if (M5Cardputer.Display.width() >= M5Cardputer.Display.height()) {
      views[numViews++] = { (uint8_t)r, 0 };
    } else {
      views[numViews++] = { (uint8_t)r, 90 };
      views[numViews++] = { (uint8_t)r, 270 };
    }
  }
}

static void applyView(int i, bool save) {
  viewIdx = ((i % numViews) + numViews) % numViews;
  M5Cardputer.Display.setRotation(views[viewIdx].rot);
  M5Cardputer.Display.fillScreen(TFT_BLACK);
  if (save) prefs.putUChar("view", (uint8_t)viewIdx);
}

static void present() {
  if (views[viewIdx].angle == 0) {
    canvas.pushSprite(0, 0);
  } else {
    canvas.pushRotateZoom(M5Cardputer.Display.width() / 2.0f,
                          M5Cardputer.Display.height() / 2.0f,
                          (float)views[viewIdx].angle, 1.0f, 1.0f);
  }
}

static const char* NOTE_NAMES[12] = {
  "C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B"
};
static const char* FLAT_NAMES[12] = {
  "C", "Db", "D", "Eb", "E", "F", "Gb", "G", "Ab", "A", "Bb", "B"
};

static const char* noteName(int midi, bool flats) {
  int idx = ((midi % 12) + 12) % 12;
  return flats ? FLAT_NAMES[idx] : NOTE_NAMES[idx];
}

// ---------------- YIN ----------------
// Возвращает частоту в Гц или 0, если тон не найден
float detectPitchYIN(const int16_t* x) {
  static float d[TAU_MAX + 1];

  d[0] = 1.0f;
  float running = 0.0f;

  for (int tau = 1; tau < TAU_MAX; tau++) {
    int64_t sum = 0;
    for (int j = 0; j < W; j++) {
      int32_t diff = (int32_t)x[j] - (int32_t)x[j + tau];
      sum += (int64_t)diff * diff;
    }
    running += (float)sum;
    d[tau] = (running > 0.0f) ? ((float)sum * tau / running) : 1.0f;
  }

  int tauEst = -1;
  for (int tau = TAU_MIN; tau < TAU_MAX - 1; tau++) {
    if (d[tau] < YIN_THRESHOLD) {
      while (tau + 1 < TAU_MAX - 1 && d[tau + 1] < d[tau]) tau++;
      tauEst = tau;
      break;
    }
  }

  if (tauEst < 0) {
    // запасной вариант: глобальный минимум, если он достаточно хорош
    float best = 1e9f;
    int bestTau = -1;
    for (int tau = TAU_MIN; tau < TAU_MAX - 1; tau++) {
      if (d[tau] < best) { best = d[tau]; bestTau = tau; }
    }
    if (bestTau < 0 || best > 0.35f) return 0.0f;
    tauEst = bestTau;
  }

  // параболическая интерполяция
  float t = (float)tauEst;
  if (tauEst > 1 && tauEst < TAU_MAX - 1) {
    float s0 = d[tauEst - 1], s1 = d[tauEst], s2 = d[tauEst + 1];
    float denom = 2.0f * (2.0f * s1 - s2 - s0);
    if (fabsf(denom) > 1e-9f) t += (s2 - s0) / denom;
  }
  if (t <= 0.0f) return 0.0f;
  return (float)SAMPLE_RATE / t;
}

// ---------------- Запись с микрофона ----------------
bool captureAudio() {
  if (!M5Cardputer.Mic.record(recBuf, REC_LEN, SAMPLE_RATE)) return false;
  uint32_t t0 = millis();
  while (M5Cardputer.Mic.isRecording()) {
    delay(1);
    if (millis() - t0 > 500) return false;
  }

  // убираем постоянную составляющую, применяем усиление и считаем RMS
  int64_t sum = 0;
  for (int i = 0; i < REC_LEN; i++) sum += recBuf[i];
  int32_t mean = (int32_t)(sum / REC_LEN);

  double sq = 0.0;
  for (int i = 0; i < REC_LEN; i++) {
    int32_t v = (int32_t)(((int32_t)recBuf[i] - mean) * micGain);
    if (v > 32767) v = 32767;
    if (v < -32768) v = -32768;
    recBuf[i] = (int16_t)v;
    sq += (double)v * v;
  }
  curRms = sqrtf((float)(sq / REC_LEN));
  return true;
}

// ---------------- Отрисовка ----------------
uint16_t centsColor(float c) {
  float a = fabsf(c);
  if (a <= 5.0f)  return TFT_GREEN;
  if (a <= 15.0f) return TFT_YELLOW;
  return TFT_RED;
}

void draw(bool hasNote) {
  const int Wd = UI_W, Hd = UI_H;
  const Tuning& T = TUNINGS[tuningIdx];
  const bool chroma = (tuningIdx == 0);
  char buf[40];

  canvas.fillSprite(TFT_BLACK);

  // ---- заголовок: название строя и частота ----
  canvas.setFont(&fonts::Font2);
  canvas.setTextSize(1);
  canvas.setTextColor(TFT_CYAN, TFT_BLACK);
  canvas.setTextDatum(top_left);
  canvas.drawString(T.name, 4, 2);

  if (hasNote) {
    snprintf(buf, sizeof(buf), "%.1f Hz", dispFreq);
    canvas.setTextColor(TFT_LIGHTGREY, TFT_BLACK);
    canvas.setTextDatum(top_right);
    canvas.drawString(buf, Wd - 4, 2);
  }

  // ---- большая нота ----
  if (hasNote) {
    int n = dispNote;
    int oct = n / 12 - 1;
    uint16_t col = centsColor(dispCents);

    canvas.setFont(&fonts::FreeSansBold24pt7b);
    canvas.setTextSize(1);
    canvas.setTextColor(col, TFT_BLACK);
    canvas.setTextDatum(middle_center);
    canvas.drawString(noteName(n, T.flats), 90, 40);

    canvas.setFont(&fonts::FreeSansBold12pt7b);
    canvas.setTextDatum(middle_left);
    snprintf(buf, sizeof(buf), "%d", oct);
    canvas.drawString(buf, 124, 50);

    canvas.setFont(&fonts::Font2);
    canvas.setTextColor(col, TFT_BLACK);
    snprintf(buf, sizeof(buf), "%+.0f ct", dispCents);
    canvas.drawString(buf, 165, 40);
  } else {
    canvas.setFont(&fonts::FreeSansBold18pt7b);
    canvas.setTextColor(TFT_DARKGREY, TFT_BLACK);
    canvas.setTextDatum(middle_center);
    canvas.drawString("--", 120, 40);
  }

  // ---- шкала центов ----
  const int barY = 76;
  const int cx = 120;
  const int px = 2;                        // пикселей на цент
  canvas.drawFastHLine(cx - 50 * px, barY, 100 * px, TFT_DARKGREY);
  for (int c = -50; c <= 50; c += 10) {
    int x = cx + c * px;
    int h = (c == 0) ? 14 : ((c % 50 == 0) ? 10 : 6);
    canvas.drawFastVLine(x, barY - h / 2, h, (c == 0) ? TFT_WHITE : TFT_DARKGREY);
  }
  canvas.drawRect(cx - 5 * px, barY - 8, 10 * px, 16, TFT_DARKGREEN);

  canvas.setFont(&fonts::Font0);
  canvas.setTextSize(1);
  canvas.setTextColor(TFT_DARKGREY, TFT_BLACK);
  canvas.setTextDatum(middle_center);
  canvas.drawString("b", cx - 50 * px - 8, barY);
  canvas.drawString("#", cx + 50 * px + 8, barY);

  if (hasNote) {
    float c = dispCents;
    if (c > 50) c = 50;
    if (c < -50) c = -50;
    int x = cx + (int)(c * px);
    uint16_t col = centsColor(dispCents);
    canvas.fillTriangle(x, barY - 4, x - 5, barY - 14, x + 5, barY - 14, col);
    canvas.drawFastVLine(x, barY - 4, 8, col);
  }

  // ---- струны выбранного строя ----
  if (!chroma) {
    for (int i = 0; i < 6; i++) {
      const int bx = 8 + i * 38;
      const int by = 100;
      const int bw = 34, bh = 20;
      bool active = hasNote && (i == dispStr);
      bool locked = (i == lockedString);

      // номер струны над рамкой
      canvas.setFont(&fonts::Font0);
      canvas.setTextSize(1);
      canvas.setTextDatum(top_center);
      canvas.setTextColor(locked ? TFT_WHITE : TFT_DARKGREY, TFT_BLACK);
      snprintf(buf, sizeof(buf), "%d", 6 - i);
      canvas.drawString(buf, bx + bw / 2, 90);

      uint16_t border = TFT_DARKGREY;
      if (tuned[i]) border = TFT_GREEN;
      if (locked)   border = TFT_WHITE;

      if (active) {
        canvas.fillRoundRect(bx, by, bw, bh, 3, centsColor(dispCents));
      } else {
        canvas.drawRoundRect(bx, by, bw, bh, 3, border);
        if (tuned[i] || locked) canvas.drawRoundRect(bx + 1, by + 1, bw - 2, bh - 2, 2, border);
      }

      int m = T.midi[i];
      snprintf(buf, sizeof(buf), "%s%d", noteName(m, T.flats), m / 12 - 1);
      canvas.setFont(&fonts::Font2);
      canvas.setTextDatum(middle_center);
      canvas.setTextColor(active ? TFT_BLACK : TFT_WHITE, active ? centsColor(dispCents) : TFT_BLACK);
      canvas.drawString(buf, bx + bw / 2, by + bh / 2 + 1);
    }
  } else {
    canvas.setFont(&fonts::Font0);
    canvas.setTextSize(1);
    canvas.setTextColor(TFT_DARKGREY, TFT_BLACK);
    canvas.setTextDatum(top_center);
    canvas.drawString("</> tuning  [ ] gain  o rotate", cx, 104);
  }

  // ---- нижняя строка: уровень сигнала и статус ----
  float lvl = curRms / (rmsThresh * 6.0f);
  if (lvl > 1.0f) lvl = 1.0f;
  canvas.drawRect(4, Hd - 9, 60, 6, TFT_DARKGREY);
  canvas.fillRect(5, Hd - 8, (int)(58 * lvl), 4,
                  (curRms >= rmsThresh) ? TFT_CYAN : TFT_DARKGREY);
  int tx = 5 + (int)(58.0f / 6.0f);
  canvas.drawFastVLine(tx, Hd - 10, 8, TFT_ORANGE);

  canvas.setFont(&fonts::Font0);
  canvas.setTextSize(1);
  canvas.setTextColor(TFT_LIGHTGREY, TFT_BLACK);
  canvas.setTextDatum(top_right);
  if (!chroma && lockedString >= 0) {
    snprintf(buf, sizeof(buf), "G%.1f A4=%.0f LOCK %d", micGain, refA4, 6 - lockedString);
  } else if (!chroma) {
    snprintf(buf, sizeof(buf), "G%.1f A4=%.0f AUTO", micGain, refA4);
  } else {
    snprintf(buf, sizeof(buf), "G%.1f A4=%.0f", micGain, refA4);
  }
  canvas.drawString(buf, Wd - 4, Hd - 10);

  present();
}

// ---------------- Смена строя ----------------
void setTuning(int idx) {
  tuningIdx = (idx % NUM_TUNINGS + NUM_TUNINGS) % NUM_TUNINGS;
  lockedString = -1;
  for (int i = 0; i < 6; i++) tuned[i] = false;
  dispNote = -1;
  dispStr = -1;
}

// ---------------- Клавиатура ----------------
void handleKeys() {
  M5Cardputer.update();
  if (!M5Cardputer.Keyboard.isChange() || !M5Cardputer.Keyboard.isPressed()) return;

  Keyboard_Class::KeysState st = M5Cardputer.Keyboard.keysState();
  for (char c : st.word) {
    switch (c) {
      case ',': setTuning(tuningIdx - 1); break;
      case '/': setTuning(tuningIdx + 1); break;

      case '-': refA4 -= 1.0f; if (refA4 < 415.0f) refA4 = 415.0f; break;
      case '=': refA4 += 1.0f; if (refA4 > 466.0f) refA4 = 466.0f; break;
      case 'r': case 'R': refA4 = 440.0f; break;

      case '[': micGain /= 1.5f; if (micGain < 0.5f)  micGain = 0.5f;  break;
      case ']': micGain *= 1.5f; if (micGain > 40.0f) micGain = 40.0f; break;

      case ';': rmsThresh *= 1.25f; if (rmsThresh > 4000.0f) rmsThresh = 4000.0f; break;
      case '.': rmsThresh /= 1.25f; if (rmsThresh < 10.0f)   rmsThresh = 10.0f;   break;

      case 'o': case 'O':
        applyView(viewIdx + 1, true);
        break;

      case '0': case 'a': case 'A':
        lockedString = -1;
        break;

      case '1': case '2': case '3': case '4': case '5': case '6':
        if (tuningIdx != 0) {
          int idx = 6 - (c - '0');          // струна 6 -> индекс 0
          lockedString = (lockedString == idx) ? -1 : idx;
        }
        break;
    }
  }
}

// ---------------- setup / loop ----------------
void setup() {
  auto cfg = M5.config();
  M5Cardputer.begin(cfg, true);          // true — включить клавиатуру

  prefs.begin("tuner", false);

  canvas.setColorDepth(16);
  canvas.createSprite(UI_W, UI_H);

  buildViews();
  int saved = prefs.getUChar("view", 0);
  if (saved >= numViews) saved = 0;
  applyView(saved, false);

  // микрофон и динамик используют общую шину I2S — динамик выключаем
  M5Cardputer.Speaker.end();
  auto micCfg = M5Cardputer.Mic.config();
  micCfg.sample_rate   = SAMPLE_RATE;
  micCfg.magnification = 48;             // аппаратное усиление (по умолчанию 16)
  M5Cardputer.Mic.config(micCfg);
  if (!M5Cardputer.Mic.begin()) {
    canvas.fillSprite(TFT_BLACK);
    canvas.setTextColor(TFT_RED, TFT_BLACK);
    canvas.setTextDatum(middle_center);
    canvas.setFont(&fonts::Font2);
    canvas.drawString("Microphone init failed", UI_W / 2, UI_H / 2);
    present();
    while (true) delay(1000);
  }
}

void loop() {
  handleKeys();

  if (!captureAudio()) {
    delay(5);
    return;
  }

  bool hasNote = false;
  uint32_t now = millis();

  if (curRms >= rmsThresh) {
    float f = detectPitchYIN(recBuf);
    if (f >= 60.0f && f <= 1400.0f) {
      float midi = 69.0f + 12.0f * log2f(f / refA4);
      int   n;
      int   sIdx = -1;
      float cents;

      if (tuningIdx == 0) {
        // хроматический режим
        n = (int)lroundf(midi);
        cents = (midi - (float)n) * 100.0f;
      } else {
        // режим пресета: ищем ближайшую струну (или берём зафиксированную)
        const Tuning& T = TUNINGS[tuningIdx];
        if (lockedString >= 0) {
          sIdx = lockedString;
        } else {
          float best = 1e9f;
          for (int i = 0; i < 6; i++) {
            float dd = fabsf(midi - (float)T.midi[i]);
            if (dd < best) { best = dd; sIdx = i; }
          }
        }
        n = T.midi[sIdx];
        cents = (midi - (float)n) * 100.0f;
      }

      bool same = (n == dispNote && sIdx == dispStr && (now - lastSignalMs) < HOLD_MS);
      if (same) {
        // сглаживание внутри одной ноты
        dispCents = 0.55f * dispCents + 0.45f * cents;
        dispFreq  = 0.55f * dispFreq  + 0.45f * f;
      } else {
        dispNote  = n;
        dispStr   = sIdx;
        dispCents = cents;
        dispFreq  = f;
      }
      lastSignalMs = now;

      // отметка "струна настроена"
      if (sIdx >= 0) {
        float a = fabsf(dispCents);
        if (a <= 5.0f) tuned[sIdx] = true;
        else if (a > 12.0f) tuned[sIdx] = false;
      }
    }
  }

  if (dispNote >= 0 && (now - lastSignalMs) < HOLD_MS) hasNote = true;
  else { dispNote = -1; dispStr = -1; }

  draw(hasNote);
}
