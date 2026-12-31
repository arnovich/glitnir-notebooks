import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An initially circular orbit in a changing central field

Normalize the gravitational parameter, initial radius and specific angular
momentum to one. The remaining parameter is 1 − q. Write y = 1/r − 1 and
p = dr/dt, where t is physical time. In the inertial polar angle θ the
radial equations are dy/dθ = −p and dp/dθ = y + q. They continue to make
sense as linear equations even where a physical orbit would end at infinity.

Most of the argument applies also to a nonuniform clock with angular speed
v. Choosing θ(t) = t is the angle formulation. Choosing v = (1+y)² gives
physical time. The sweep never reverses. No derivative of q is required.
-/

noncomputable section
namespace OrbitLoss
open Set Real

/-- A nondecreasing swept angle, starting at zero. -/
structure Sweep (T : ℝ) (θ v : ℝ → ℝ) : Prop where
  start : θ 0 = 0
  cont : ContinuousOn θ (Icc 0 T)
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt θ (v t) t
  forward : ∀ t ∈ Ioo 0 T, 0 ≤ v t

/-- Loss measured in fractions of the initial gravitational parameter.
Its increment on any subinterval lies between zero and K times the angle. -/
structure Capped (T K : ℝ) (θ q : ℝ → ℝ) : Prop where
  start : q 0 = 0
  change : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T →
    0 ≤ q t - q s ∧ q t - q s ≤ K * (θ t - θ s)

/-- Radial equations in the selected clock, initialized at the circular state. -/
structure Motion (T : ℝ) (v q y p : ℝ → ℝ) : Prop where
  cy : ContinuousOn y (Icc 0 T)
  cp : ContinuousOn p (Icc 0 T)
  y0 : y 0 = 0
  p0 : p 0 = 0
  dy : ∀ t ∈ Ioo 0 T, HasDerivAt y (-(v t) * p t) t
  dp : ∀ t ∈ Ioo 0 T, HasDerivAt p (v t * (y t + q t)) t

/-- Twice the instantaneous specific orbital energy. -/
def twiceEnergy (Q Y P : ℝ) := (1 + Y)^2 + P^2 - 2 * (1 - Q) * (1 + Y)

/-- After multiplying eccentricity by the remaining mass parameter, its
square is a quadratic polynomial in y, p and q. -/
theorem energy_identity (Q Y P : ℝ) :
    twiceEnergy Q Y P = (Y + Q)^2 + P^2 - (1 - Q)^2 := by
  unfold twiceEnergy
  ring

/-- Only motions with strictly positive inverse radius on the whole
closed interval count as physical. Energy E is measured at angle W. -/
def Reachable (W K Q E : ℝ) : Prop :=
  ∃ q y p, Capped W K id q ∧ q W = Q ∧ Motion W (fun _ => 1) q y p ∧
    (∀ t ∈ Icc 0 W, 0 < 1 + y t) ∧ twiceEnergy Q (y W) (p W) = 2 * E

/-- Amplitude contributed by one contiguous pulse of loss at the cap. -/
def ceilingAmp (K Q : ℝ) := 2 * K * sin (Q / (2 * K))

/-- Amplitude contributed by two equal pulses at the ends. -/
def floorAmp (K W Q : ℝ) := 2 * K * sin (W / 2) - ceilingAmp K (K * W - Q)

variable {T K : ℝ} {θ v q y p : ℝ → ℝ}

/-- The one-dimensional comparison rule used throughout. -/
lemma rising {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (hs : ∀ t ∈ Ioo 0 T, 0 ≤ g t) : MonotoneOn f (Icc 0 T) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 T) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rwa [interior_Icc]

theorem Sweep.monotone (h : Sweep T θ v) : MonotoneOn θ (Icc 0 T) :=
  rising h.cont h.speed h.forward

lemma Sweep.range (h : Sweep T θ v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    θ t ∈ Icc 0 (θ T) := by
  have ht₀ := ht.1.trans ht.2
  exact ⟨h.start ▸ h.monotone (left_mem_Icc.mpr ht₀) ht ht.1,
    h.monotone ht (right_mem_Icc.mpr ht₀) ht.2⟩

lemma Sweep.restrict (h : Sweep T θ v) {t : ℝ} (ht : t ≤ T) : Sweep t θ v :=
  ⟨h.start, h.cont.mono (Icc_subset_Icc_right ht),
    fun _ hu => h.speed _ (Ioo_subset_Ioo_right ht hu),
    fun _ hu => h.forward _ (Ioo_subset_Ioo_right ht hu)⟩

lemma Capped.restrict (h : Capped T K θ q) {t : ℝ} (ht : t ≤ T) : Capped t K θ q :=
  ⟨h.start, fun _ _ hs hst hu => h.change hs hst (hu.trans ht)⟩

lemma Motion.restrict (h : Motion T v q y p) {t : ℝ} (ht : t ≤ T) : Motion t v q y p :=
  ⟨h.cy.mono (Icc_subset_Icc_right ht), h.cp.mono (Icc_subset_Icc_right ht), h.y0, h.p0,
    fun _ hu => h.dy _ (Ioo_subset_Ioo_right ht hu),
    fun _ hu => h.dp _ (Ioo_subset_Ioo_right ht hu)⟩

theorem unit_sweep (T : ℝ) : Sweep T id (fun _ => 1) :=
  ⟨rfl, continuousOn_id, fun t _ => hasDerivAt_id t, fun _ _ => zero_le_one⟩

lemma Capped.total (d : Capped T K θ q) (h : Sweep T θ v) (ht : 0 ≤ T) :
    0 ≤ q T ∧ q T ≤ K * θ T := by
  simpa [h.start, d.start] using d.change le_rfl ht le_rfl

/-- Linear superposition does not require either driver to be differentiable. -/
lemma Motion.linear {q' y' p' : ℝ → ℝ} (m : Motion T v q y p)
    (n : Motion T v q' y' p') (a b : ℝ) :
    Motion T v (fun t => a*q t + b*q' t) (fun t => a*y t + b*y' t)
      (fun t => a*p t + b*p' t) := by
  refine ⟨(m.cy.const_mul _).add (n.cy.const_mul _), (m.cp.const_mul _).add (n.cp.const_mul _),
    by simp [m.y0,n.y0], by simp [m.p0,n.p0], ?_, ?_⟩
  · intro t ht
    convert ((m.dy t ht).const_mul a).add ((n.dy t ht).const_mul b) using 1
    ring
  · intro t ht
    convert ((m.dp t ht).const_mul a).add ((n.dp t ht).const_mul b) using 1
    ring

end OrbitLoss
