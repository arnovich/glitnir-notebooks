module

public import Budget.Reduction

/-! A terminal addition cannot pay for earlier products. This gives
a counterexample to any sufficiency claim based on total supply alone. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory Filter

variable {B C : ℝ → ℝ} {D T q : ℝ} {x : X} {y : ℝ → Y}

/-- Altering cumulative additions on a null set preserves the
corrected path. The free donor still changes at the altered times. -/
theorem Run.congr_ae (h : Budget.Run B D x T y) (hc : InputPlan C T)
    (he : B =ᵐ[volume.restrict (Icc 0 T)] C)
    (hp : ∀ t ∈ Icc 0 T, B t ≤ C t) : Budget.Run C D x T y := by
  have ha : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) T → B t = C t :=
    (ae_restrict_iff' measurableSet_Icc).mp he
  refine ⟨hc,⟨h.eqn.continuous,h.eqn.integrable.congr_ae ?_,?_⟩,?_⟩
  · apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [ha] with s hs h₁
    rw [uIoc_of_le hc.horizon] at h₁
    simp only [drift,hs (Ioc_subset_Icc_self h₁)]
  · intro t ht
    apply (h.eqn.integral t ht).trans
    apply congrArg (together D x + ·)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with s hs h₁
    rw [uIoc_of_le ht.1] at h₁
    simp only [drift,hs ⟨h₁.1.le,h₁.2.trans ht.2⟩]
  intro t ht
  apply (h.positive t ht).trans
  apply add_le_add_right
  intro i
  cases i
  · exact hp t ht
  exact le_rfl

theorem Run.terminal_addition (h : Budget.Run B D x T y) (ht : 0 < T) (hq : 0 ≤ q) :
    Budget.Run (fun t => B t + stepAt T q t) D x T y := by
  apply h.congr_ae (h.plan.add (jump ht.le ht hq))
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    have hu : ∀ᵐ s ∂volume, s ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hu] with s hs h₁
    simp [stepAt, (lt_of_le_of_ne h₁.2 hs).not_ge]
  intro t _
  apply le_add_of_nonneg_right
  unfold stepAt
  split <;> first | exact hq | exact le_rfl

/-- With D=5 a terminal addition of any size leaves output below
65.51% of the shared fixed-donor reference. -/
theorem too_late {κ : ℝ} {pre z : ℝ → X} (h : Change κ pre z) (ht : 0 < T)
    (hq : 0 ≤ q) :
    ∃ B y, Budget.Run B 5 (pre 8000) T y ∧ B T = q ∧
      produced (pools y) T < 0.6551 * produced z 600 := by
  obtain ⟨u,k⟩ := (zero_plan ht.le).exists_run (by norm_num : (0:ℝ) ≤ 5)
    (h.before 8000 (by norm_num)).1
  refine ⟨_,u,k.terminal_addition ht hq,by simp [stepAt],?_⟩
  have hd : u 0 none = 5 := by rw [k.eqn.start ht.le]; rfl
  have hr := SupplyReader.share h k.reserve hd k.initial ht.le
  exact (div_lt_iff₀ (by linarith only [h.production.1] : 0 < produced z 600)).mp hr.2

end Budget
