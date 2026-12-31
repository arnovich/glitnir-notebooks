import FullOrbit.BudgetCore
import FullOrbit.Lambda

/-! The scalar pointwise inequalities for the double zero. Weights are functions
of the angular lag and may vanish where the positive part is zero. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

namespace Lambda

variable {L t s u M : ℝ} {X Y : Arc L} {f C N : ℝ → ℝ}

/-- An admissible angular lag weight. -/
structure Weight (X Y : Arc L) (t : ℝ) (N : ℝ → ℝ) : Prop where
  nn : ∀ l ∈ Ioo 0 t, 0 ≤ N l
  integrable : IntervalIntegrable (fun s => N (t-s) * deriv (m X Y) s) volume 0 t
  budget : (∫ s in (0:ℝ)..t, N (t-s) * deriv (m X Y) s) ≤ 1

/-- An abstract lower bound on mean inverse radius on active lags. -/
def Floor (X Y : Arc L) (t u : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ l ∈ Ioo 0 t, 0 < wave u l → 0 < C l ∧ C l ≤ rho X Y (t-l)

lemma radial (X Y : Arc L) (hs : s ∈ Icc 0 L) :
    R X Y s * rho X Y s ≤ 2 := by
  unfold R rho
  have hp := sum_pos X Y s hs
  field_simp
  nlinarith [sq_nonneg (X.x s - Y.x s)]

private lemma active (ht : t ∈ Ioc 0 L)
    (floor : Floor X Y t u C) (hM : 0 < M) (nw : Weight X Y t N)
    (ineq : ∀ l ∈ Ioo 0 t, 0 < wave u l →
      2 * wave u l * f (t-l) < M * C l * N l)
    (hs : s ∈ Ioo 0 t) (ha : 0 < wave u (t-s)) :
    plus u (t-s)*R X Y s*f s < M*N (t-s) := by
  have hi : s ∈ Icc 0 L := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have he : t-s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  obtain ⟨_,le⟩ := floor _ he ha
  have val := ineq _ he ha
  rw [sub_sub_cancel] at le val
  have hr : 0 < R X Y s := by
    have := X.pos s hi
    have := Y.pos s hi
    unfold R
    positivity
  have hh := mul_le_mul_of_nonneg_left le hr.le
  have hh' := mul_le_mul_of_nonneg_left (hh.trans (radial X Y hi))
    (mul_nonneg hM.le (nw.nn _ he))
  rw [plus,max_eq_left ha.le]
  linarith only [mul_lt_mul_of_pos_left val hr,hh']

private lemma strict_integral {g : ℝ → ℝ} (ht : 0 < t)
    (fi : IntervalIntegrable f volume 0 t) (gi : IntervalIntegrable g volume 0 t)
    (le : ∀ s ∈ Ioo 0 t, f s < g s ∨ f s = 0 ∧ g s = 0)
    (mp : 0 < M) (budget : (∫ s in (0:ℝ)..t, g s) ≤ M) :
    (∫ s in (0:ℝ)..t, f s) < M := by
  have ha : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Ioo 0 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (volume.restrict (Ioc 0 t)).ae_ne t]
      with s hs hne
    exact ⟨hs.1,lt_of_le_of_ne hs.2 hne⟩
  have hfg : f ≤ᵐ[volume.restrict (Ioc 0 t)] g := by
    filter_upwards [ha] with s hs
    rcases le s hs with h|⟨a,b⟩
    · exact h.le
    rw [a,b]
  rw [intervalIntegral.integral_of_le ht.le] at budget ⊢
  rcases (integral_mono_ae fi.1 gi.1 hfg).lt_or_eq with h|h
  · exact h.trans_le budget
  have hz : f =ᵐ[volume.restrict (Ioc 0 t)] (fun _ => 0) := by
    filter_upwards [ha,(integral_eq_iff_of_ae_le fi.1 gi.1 hfg).mp h] with s hs he
    exact ((le s hs).resolve_left (not_lt.mpr he.ge)).1
  rwa [integral_congr_ae hz,integral_zero]

theorem weighted (ht : t ∈ Ioc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (floor : Floor X Y t u C) (hM : 0 < M) (nw : Weight X Y t N)
    (cf : Continuous f)
    (ineq : ∀ l ∈ Ioo 0 t, 0 < wave u l →
      2 * wave u l * f (t-l) < M * C l * N l) :
    (∫ s in (0:ℝ)..t, integrand X Y t u f s) < M := by
  apply strict_integral ht.1 (integrable hm ht u cf) (nw.integrable.const_mul M) _ hM
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left nw.budget hM.le).trans_eq (mul_one _)
  intro s hs
  have hn := Budget.nonneg X Y s ⟨hs.1,hs.2.trans_le ht.2⟩
  have na := nw.nn (t-s) ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  rcases hn.eq_or_lt with he|hp
  · right
    simp [integrand,gain,← he]
  rcases le_or_gt (wave u (t-s)) 0 with he|ha
  · simp only [integrand,plus,max_eq_right he,zero_mul]
    rcases na.eq_or_lt with hz|hz
    · simp [← hz]
    exact Or.inl (mul_pos hM (mul_pos hz hp))
  left
  unfold integrand gain
  linarith only [mul_lt_mul_of_pos_right (active ht floor hM nw ineq hs ha) hp]

end Lambda
open Lambda

/-- Two pointwise inequalities and the available clock budgets suffice
to exclude clamped returns on this prefix. -/
theorem lambda_of_weights {L t u w : ℝ} {X Y : Arc L} {C N₁ N₂ : ℝ → ℝ}
    (ht : t ∈ Ioc 0 L) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hw : (∫ s in (0:ℝ)..t, D X Y s-2) ≤ 2*w)
    (floor : Floor X Y t u C) (h₁ : 0 < wave u t) (h₂ : 0 < margin u w t)
    (n₁ : Weight X Y t N₁) (n₂ : Weight X Y t N₂)
    (p : ∀ l ∈ Ioo 0 t, 0 < wave u l →
      2*wave u l*ker (t-l) < wave u t*C l*N₁ l)
    (q : ∀ l ∈ Ioo 0 t, 0 < wave u l →
      2*wave u l*lag (t-l) < margin u w t*C l*N₂ l) :
    LambdaTest X Y t u w :=
  ⟨hw,h₁,weighted ht hm floor h₁ n₁ cker p,(weighted ht hm floor h₂ n₂ carea q).le⟩

end FullOrbit
