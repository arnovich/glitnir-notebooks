import PeriodicFlow.RiccatiControl
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Compactify a half-open interval a second time. The vanishing
Jacobian makes bounded coefficients continuous at the added endpoint. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter Topology

private def stretch (s : ℝ) := 1-(1-s)^2
private def slowed (f : ℝ → ℝ) (s : ℝ) := 2*(1-s)*f (stretch s)

private theorem stretch_mem {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : stretch s ∈ Ico (0:ℝ) 1 := by
  have pos := sub_pos.mpr hs.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ pos.le (sub_le_self 1 hs.1)),sub_lt_self _ (by positivity)⟩

private theorem slow_bound {s A : ℝ} {f : ℝ → ℝ}
    (bound : ∀ q ∈ Ico (0:ℝ) 1, |f q| ≤ A) (hs : s ∈ Icc (0:ℝ) 1) :
    |slowed f s| ≤ 2*(1-s)*A := by
  rcases hs.2.eq_or_lt with he|hl
  · simp [slowed,he]
  have := sub_pos.mpr hl
  rw [slowed,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(1-s))]
  exact mul_le_mul_of_nonneg_left (bound _ (stretch_mem ⟨hs.1,hl⟩)) (by positivity)

private theorem slow_cont {A : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 1)) (bound : ∀ q ∈ Ico (0:ℝ) 1, |f q| ≤ A) :
    ContinuousOn (slowed f) (Icc 0 1) := by
  have cp : ContinuousOn (slowed f) (Ico 0 1) := by
    exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (hf.comp (by unfold stretch; fun_prop) (fun _ hx => stretch_mem hx))
  intro x hx
  rcases hx.2.eq_or_lt with he|hl
  · subst x
    rw [ContinuousWithinAt,show slowed f 1 = 0 by simp [slowed]]
    have c : Continuous (fun s : ℝ => 2*(1-s)*A) := by fun_prop
    have lim : Tendsto (fun s : ℝ => 2*(1-s)*A) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0) := by
      simpa using c.continuousWithinAt (s := Icc (0:ℝ) 1) (x := 1) |>.tendsto
    apply squeeze_zero_norm' _ lim
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_eq_abs]
    exact slow_bound bound hs
  · apply (cp x ⟨hx.1,hl⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with s hs h
    exact ⟨hs.1,h⟩

theorem riccati_open_small {g f : ℝ → ℝ} {G : ℝ} (hG : 0 < G)
    (hg : ContinuousOn g (Ico 0 1)) (hf : ContinuousOn f (Ico 0 1))
    (cap : ∀ q ∈ Ico (0:ℝ) 1, |g q| ≤ G)
    (small : ∀ q ∈ Ico (0:ℝ) 1, |f q| ≤ 1/(16*G)) : riccatiPath g f := by
  have sup {A : ℝ} {u : ℝ → ℝ} (ha : 0 ≤ A) (bound : ∀ q ∈ Ico (0:ℝ) 1, |u q| ≤ A)
      (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |slowed u s| ≤ 2*A := by
    refine (slow_bound bound hs).trans ?_
    linarith only [mul_nonneg hs.1 ha]
  have sol := riccati_path_small (G := 2*G) (R := 1/(4*G)) (slow_cont hg cap)
    (slow_cont hf small) (by positivity) (by positivity) (sup hG.le cap)
    (fun s hs => (add_le_add_right (sup (by positivity) small s hs) _).trans_eq (by field_simp; ring))
  obtain ⟨x,hx,dx⟩ := sol
  let S := fun q : ℝ => 1-√(1-q)
  have maps : MapsTo S (Ico 0 1) (Ico 0 1) := by
    intro q hq
    have h := sub_pos.mpr hq.2
    exact ⟨sub_nonneg.mpr (by simpa using sqrt_le_sqrt (sub_le_self 1 hq.1)),
      sub_lt_self _ (sqrt_pos.mpr h)⟩
  refine ⟨fun q => x (S q),by simp [S,hx],?_⟩
  intro q hq
  have h := sub_pos.mpr hq.2
  have d : HasDerivAt S (1/(2*√(1-q))) q :=
    ((((hasDerivAt_id' q).const_sub 1).sqrt h.ne').const_sub 1).congr_deriv (by ring)
  refine ((dx _ (maps hq)).comp q d.hasDerivWithinAt maps).congr_deriv ?_
  have eq : stretch (S q) = q := by simp [stretch,S,sq_sqrt h.le]
  simp only [slowed,eq,show 1-S q = √(1-q) by simp [S]]
  have nn := sqrt_pos.mpr h
  field_simp

end PeriodicFlow
