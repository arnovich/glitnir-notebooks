import OrbitLoss.Outcomes
import Wind.Barrier

/-!
# A time cap and a total mass loss

The initial circular orbit has radius, gravitational parameter and specific
angular momentum all one. The initial period is 2π. All inputs in this
study are cumulative losses in units of the initial gravitational mass.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

/-- A feasible choice of duration, maximum rate in physical time and total loss. -/
structure Window (T F Q : ℝ) : Prop where
  duration : T ∈ Icc 0 (π/2)
  rate : 0 < F
  loss : Q ∈ Ico 0 1
  capacity : Q ≤ F*T

/-- A solution subject to a physical-time increment bound. -/
structure Track (T F : ℝ) (q r p : ℝ → ℝ) : Prop where
  cap : Capped T F id q
  below : q T < 1
  physical : ∃ θ, Newton T θ q r p

/-- The achieved pair contains the terminal radius and radial speed. -/
def Reaches (T F Q R P : ℝ) :=
  ∃ q r p, Track T F q r p ∧ q T = Q ∧ r T = R ∧ p T = P

/-- The energy E is the usual specific energy. -/
def Attains (T F Q E : ℝ) :=
  ∃ R P, Reaches T F Q R P ∧ energy₂ Q R P = 2*E

variable {T F Q : ℝ} {q r p θ : ℝ → ℝ}

lemma Track.restrict (a : Track T F q r p) {s : ℝ} (h : s ∈ Icc 0 T) : Track s F q r p := by
  obtain ⟨θ,n⟩ := a.physical
  exact ⟨a.cap.restrict h.2, (sub_nonneg.mp (a.cap.change h.1 h.2 le_rfl).1).trans_lt a.below,
    θ,n.restrict h.2⟩

lemma Track.mass (a : Track T F q r p) (h : 0 ≤ T) : q T ∈ Icc 0 1 :=
  ⟨(a.cap.total (unit_sweep T) h).1,a.below.le⟩

lemma Track.positive (a : Track T F q r p) {t : ℝ} (h : t ∈ Icc 0 T) : 0 < r t := by
  obtain ⟨θ,n⟩ := a.physical
  exact n.positive t h

lemma Track.outside (a : Track T F q r p) (ht : T ∈ Icc 0 (π/2)) :
    1 ≤ r T := by
  obtain ⟨θ,n⟩ := a.physical
  have he := (n.angle_le a.cap ht.1 (by linarith [ht.2,pi_pos])).trans
    (show T ≤ π by linarith [ht.2,pi_pos])
  exact (inv_le_one₀ (a.positive (right_mem_Icc.mpr ht.1))).mp
    (n.inverse_upper a.cap ht.1 he)

lemma Track.outward (a : Track T F q r p) (ht : T ∈ Icc 0 (π/2)) :
    0 ≤ p T := by
  obtain ⟨θ,n⟩ := a.physical
  have he := n.angle_le a.cap ht.1 (by linarith [ht.2,pi_pos])
  have hd (t : ℝ) (h : t ∈ Ioo 0 T) : 0 ≤ (r t)⁻¹ ^ 2 * ((r t)⁻¹ - 1 + q t) := by
    have hu := Ioo_subset_Icc_self h
    have hh := ((n.motion.restrict hu.2).radial_strip (n.turn.restrict hu.2)
      (a.cap.restrict hu.2) hu.1 ((n.turn.range hu).2.trans (he.trans ht.2))).1
    exact mul_nonneg (sq_nonneg _) (by linarith)
  simpa [n.p0] using rising n.cp n.motion.dp hd
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1

def force (q r : ℝ) : ℝ := 1 / r^3 - (1-q)/r^2

/-- The derivative of the force with respect to radius lies between −3 and 2. -/
lemma slope {q r : ℝ} (hq : q ∈ Icc 0 1) (hr : 1 ≤ r) :
    ∃ b ∈ Icc (-3:ℝ) 2, HasDerivAt (force q) b r := by
  have h : 0 < r := by linarith
  refine ⟨-3/r^4 + 2*(1-q)/r^3,?_,?_⟩
  · have h₃ : (1:ℝ) ≤ r^3 := one_le_pow₀ hr
    have h₄ : (1:ℝ) ≤ r^4 := one_le_pow₀ hr
    have h₁ : -3 ≤ -3/r^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h₂ : 2*(1-q)/r^3 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hq.1])
    have hn : 0 ≤ 2*(1-q)/r^3 := div_nonneg (by linarith [hq.2]) (by positivity)
    have hp : -3/r^4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    constructor <;> linarith
  · have hd := hasDerivAt_id' r
    convert ((hasDerivAt_const r (1:ℝ)).div (hd.pow 3) (pow_ne_zero 3 h.ne')).sub
      ((hasDerivAt_const r (1-q)).div (hd.pow 2) (pow_ne_zero 2 h.ne')) using 1
    · rfl
    norm_num
    field_simp
    ring

lemma force_spread {q r R : ℝ} (hq : q ∈ Icc 0 1) (hr : 1 ≤ r) (h : r ≤ R) :
    -3*(R-r) ≤ force q R - force q r ∧ force q R - force q r ≤ 2*(R-r) := by
  rcases h.eq_or_lt with he|he
  · simp [he]
  have hc : ContinuousOn (force q) (Icc r R) := by
    intro x hx
    obtain ⟨_,_,hd⟩ := slope hq (hr.trans hx.1)
    exact hd.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (force q) (Ioo r R) := by
    intro x hx
    obtain ⟨_,_,hd⟩ := slope hq (hr.trans hx.1.le)
    exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,hh⟩ := exists_deriv_eq_slope (force q) he hc hd
  obtain ⟨b,hb,db⟩ := slope hq (hr.trans hs.1.le)
  rw [db.deriv,eq_div_iff (sub_pos.mpr he).ne'] at hh
  exact ⟨by nlinarith [hb.1],by nlinarith [hb.2]⟩

/-- Ordered cumulative loss up to an additive error gives the weighted
force bound used by the comparison principle. -/
lemma controlled_force {q u r R c δ : ℝ} (hu : u ∈ Icc 0 1)
    (hr : 1 ≤ r) (hR : 1 ≤ R) (hc : 0 < c) (hc' : c ≤ 1) (hδ : 0 ≤ δ) (h : u ≤ q+δ) :
    -5 * bad ((r-R)/c) - δ ≤ c * (force q r - force u R) + 3*(r-R) := by
  have h₀ : 0 < r := by linarith
  have he : force q r - force u r = (q-u)/r^2 := by
    unfold force
    field_simp
    ring
  have h₁ : -δ ≤ (q-u)/r^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr (one_le_pow₀ (n := 2) hr))]
  have hh : -δ ≤ c * (force q r - force u r) := by
    rw [he]
    nlinarith
  rcases le_total R r with hs|hs
  · have hf := (force_spread hu hR hs).1
    have h₂ := mul_le_mul_of_nonneg_left hf hc.le
    have h₃ := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hs)
    linarith [bad_nonneg ((r-R)/c)]
  · have hf := (force_spread hu hr hs).2
    have h₂ := mul_le_mul_of_nonneg_left hf hc.le
    have h₃ := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hs)
    have h₄ : R-r ≤ bad ((r-R)/c) := by
      have hh' : R-r ≤ (R-r)/c := (le_div_iff₀ hc).mpr (by linarith)
      rw [show (R-r)/c = -((r-R)/c) by ring] at hh'
      exact hh'.trans (neg_le_bad _)
    linarith

end Wind
