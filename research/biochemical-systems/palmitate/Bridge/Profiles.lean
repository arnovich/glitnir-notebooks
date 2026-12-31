module

public import Bridge.Numerics

/-!
Comparison curves as functions of the combined amount T of PL and
its precursors. The derivatives below are with respect to T. The
coefficients are rational choices for inequalities, not rate constants.
-/
@[expose] public section
noncomputable section
namespace Bridge

def fastB (w : ℝ) := 4.4881 / (1 + w/1200)
def demand (w d : ℝ) := d * fastB w + (0.0006 - 0.0005999 * d) * w

def lowU (t : ℝ) :=
  -241 + 1000 * (0.469*(t/1000) + 0.07*(t/1000)^2 + 0.0265*(t/1000)^3)
def lowDu (t : ℝ) := 0.469 + 0.14*(t/1000) + 0.0795*(t/1000)^2
def lowA (t : ℝ) := -262 + 0.55*t
def lowB (t : ℝ) := -830 + 0.955*t

def scale (t : ℝ) := (t-2000)/1000
def highU (t : ℝ) := 1189 + 1000 * (1.18869 * scale t - 0.90259 * scale t ^ 2 +
  18.59664 * scale t ^ 3 - 97.59986 * scale t ^ 4 + 250.28652 * scale t ^ 5 -
  309.33377 * scale t ^ 6 + 147.3348 * scale t ^ 7)
def highS (t : ℝ) := 1080 + 1000 * (1.25348 * scale t + 3.62931 * scale t ^ 2 -
  23.68296 * scale t ^ 3 + 39.92412 * scale t ^ 4 + 31.98825 * scale t ^ 5 -
  137.05204 * scale t ^ 6 + 94.15339 * scale t ^ 7)
def highDu (t : ℝ) := 1.18869 - 2*0.90259 * scale t + 3*18.59664 * scale t ^ 2 -
  4*97.59986 * scale t ^ 3 + 5*250.28652 * scale t ^ 4 -
  6*309.33377 * scale t ^ 5 + 7*147.3348 * scale t ^ 6
def highDs (t : ℝ) := 1.25348 + 2*3.62931 * scale t - 3*23.68296 * scale t ^ 2 +
  4*39.92412 * scale t ^ 3 + 5*31.98825 * scale t ^ 4 -
  6*137.05204 * scale t ^ 5 + 7*94.15339 * scale t ^ 6
def remaining (t : ℝ) := 350 - 1000 * (0.05384 * scale t + 0.12984 * scale t ^ 2 -
  0.89284 * scale t ^ 3 + 10.79818 * scale t ^ 4 - 50.39991 * scale t ^ 5 +
  118.01413 * scale t ^ 6 - 135.74934 * scale t ^ 7 + 61.73006 * scale t ^ 8)
def recovery (t : ℝ) := 0.05384 + 2*0.12984 * scale t - 3*0.89284 * scale t ^ 2 +
  4*10.79818 * scale t ^ 3 - 5*50.39991 * scale t ^ 4 + 6*118.01413 * scale t ^ 5 -
  7*135.74934 * scale t ^ 6 + 8*61.73006 * scale t ^ 7
def fraction (t : ℝ) := 0.03768 + 0.14415 * scale t
def highW (t : ℝ) := (2 * highS t + 5 * highU t) / 7

def gapU (t s u mu : ℝ) := t-u-mu-0.667*(u-s)
def lateS (t : ℝ) := 2.251*((remaining t + 20*fraction t)/(1-fraction t)) + 20
def lateU (t : ℝ) := 1.191*remaining t + 33.4

/-- Scalar inequalities used at first contact. The two demand checks
are the endpoints of the possible interval of PL concentration. -/
structure Profile (t w s u ds du ms mu : ℝ) : Prop where
  order : s ≤ u
  lower : 0 ≤ w
  ds_pos : 0 ≤ ds
  du_pos : 0 ≤ du
  ys : 0 ≤ t-s-ms
  yu : 0 ≤ gapU t s u mu
  sw : demand w ds * (17.52 + (t-s-ms)) < 3.499 * (t-s-ms)
  st : demand t ds * (17.52 + (t-s-ms)) < 3.499 * (t-s-ms)
  uw : demand w du * (23.34 + gapU t s u mu) < 2.799 * gapU t s u mu
  ut : demand t du * (23.34 + gapU t s u mu) < 2.799 * gapU t s u mu

end Bridge
