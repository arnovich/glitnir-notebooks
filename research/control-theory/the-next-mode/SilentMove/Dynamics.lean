import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Motion relative to a translating support

The command is the support velocity. For a mode of angular frequency k,
x is support position minus mass position, and k y is mass velocity.
Time and speed are normalized. The closed interval is one fundamental period.
Pinning the command in the middle puts the idle time equally on the two ends.
-/
noncomputable section
namespace SilentMove

open MeasureTheory Real Set

abbrev turn := 2 * π
abbrev window := uIcc (0:ℝ) turn
abbrev AC (f : ℝ → ℝ) := AbsolutelyContinuousOnInterval f 0 turn
abbrev IntegrableSpeed (u : ℝ → ℝ) := IntervalIntegrable u volume 0 turn

/-- No impulse, velocity reversal or limit on switching frequency. Values of the
speed at the two end instants can always be set to zero. -/
structure Command (T : ℝ) (u : ℝ → ℝ) : Prop where
  integrable : IntegrableSpeed u
  bounded : ∀ t ∈ Icc 0 turn, u t ∈ Icc (0:ℝ) 1
  idle : ∀ t ∈ Icc 0 turn, t ∉ Ioo (π-T/2) (π+T/2) → u t = 0

def distance (u : ℝ → ℝ) := ∫ t in (0:ℝ)..turn, u t

/-- Physical equations of a single undamped mode, initially at rest. -/
structure Solution (u : ℝ → ℝ) (k : ℝ) (x y : ℝ → ℝ) : Prop where
  ax : AC x
  ay : AC y
  x0 : x 0 = 0
  y0 : y 0 = 0
  ode : ∀ᵐ t : ℝ, t ∈ window →
    HasDerivAt x (u t - k*y t) t ∧ HasDerivAt y (k*x t) t

/-- Every solution of each specified mode ends at rest relative to the support. -/
def Quiet (n : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n →
    ∀ x y, Solution u j x y → x turn = 0 ∧ y turn = 0

def cInt (u : ℝ → ℝ) (k t : ℝ) := ∫ s in (0:ℝ)..t, u s * cos (k*s)
def sInt (u : ℝ → ℝ) (k t : ℝ) := ∫ s in (0:ℝ)..t, u s * sin (k*s)
def position (u : ℝ → ℝ) (k t : ℝ) :=
  cInt u k t * cos (k*t) + sInt u k t * sin (k*t)
def velocity (u : ℝ → ℝ) (k t : ℝ) :=
  cInt u k t * sin (k*t) - sInt u k t * cos (k*t)

variable {u x y : ℝ → ℝ} {k : ℝ}

/-- The two rotating integrals generate a solution even for nonsmooth commands. -/
theorem solve (hu : IntegrableSpeed u) (k : ℝ) :
    Solution u k (position u k) (velocity u k) := by
  have hc := hu.mul_continuousOn (g := fun t => cos (k*t)) (by fun_prop)
  have hs := hu.mul_continuousOn (g := fun t => sin (k*t)) (by fun_prop)
  have ac : AC (cInt u k) := hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have asn : AC (sInt u k) := hs.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have cc : AC (fun t => cos (k*t)) := ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have cs : AC (fun t => sin (k*t)) := ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  refine ⟨(ac.fun_mul cc).add (asn.fun_mul cs), (ac.fun_mul cs).sub (asn.fun_mul cc),
    by simp [position,cInt,sInt], by simp [velocity,cInt,sInt], ?_⟩
  filter_upwards [hc.ae_hasDerivAt_integral, hs.ae_hasDerivAt_integral] with t h₁ h₂ ht
  have C : HasDerivAt (cInt u k) (u t * cos (k*t)) t := h₁ ht 0 left_mem_uIcc
  have S : HasDerivAt (sInt u k) (u t * sin (k*t)) t := h₂ ht 0 left_mem_uIcc
  have dt : HasDerivAt (fun t => k*t) k t := by simpa using (hasDerivAt_id' t).const_mul k
  constructor
  · apply ((C.mul dt.cos).add (S.mul dt.sin)).congr_deriv
    unfold velocity
    linear_combination u t * sin_sq_add_cos_sq (k*t)
  · apply ((C.mul dt.sin).sub (S.mul dt.cos)).congr_deriv
    unfold position
    ring

/-- Differences between two solutions rotate at constant squared radius. -/
theorem unique {v w : ℝ → ℝ} (h : Solution u k x y) (g : Solution u k v w) :
    EqOn x v window ∧ EqOn y w window := by
  let e (t : ℝ) := (x t - v t)*(x t - v t) + (y t - w t)*(y t - w t)
  have a := h.ax.sub g.ax
  have b := h.ay.sub g.ay
  have hE : AC e := (a.fun_mul a).add (b.fun_mul b)
  have hd : ∀ᵐ t : ℝ, t ∈ window → HasDerivAt e 0 t := by
    filter_upwards [h.ode,g.ode] with t ht gt hw
    have X := (ht hw).1.sub (gt hw).1
    have Y := (ht hw).2.sub (gt hw).2
    exact ((X.mul X).add (Y.mul Y)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  obtain ⟨c,hc⟩ := hE.const_of_ae_hasDerivAt_zero hd
  have h0 := hc 0 left_mem_uIcc
  simp [e,h.x0,g.x0,h.y0,g.y0] at h0
  have eq (t : ℝ) (ht : t ∈ window) : x t = v t ∧ y t = w t := by
    have hz := hc t ht
    unfold e at hz
    constructor <;> nlinarith [sq_nonneg (x t-v t), sq_nonneg (y t-w t)]
  exact ⟨fun t ht => (eq t ht).1,fun t ht => (eq t ht).2⟩

theorem well_posed (hu : IntegrableSpeed u) (k : ℝ) :
    ∃ x y, Solution u k x y ∧
      ∀ v w, Solution u k v w → EqOn v x window ∧ EqOn w y window :=
  ⟨_,_,solve hu k, fun _ _ h => unique h (solve hu k)⟩

end SilentMove
