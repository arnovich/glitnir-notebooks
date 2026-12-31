import LongWind.NearBands

/-! The projected gap is also a lower bound on terminal radial state
error, measured by absolute radius error plus absolute radial velocity error. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

variable {T F h β : ℝ} {θ φ q u r p R P : ℝ → ℝ}

lemma projected_gap (n : Newton T θ q r p) (m : Newton T φ u R P) (d : Law T q)
    (k : Law T u) (ht : 0 ≤ T) (e : q T = u T) :
    score β u R P T - score β q r p T ≤ |r T-R T| + |p T-P T| := by
  have ha := (exterior d n ht).1
  have hb := (exterior k m ht).1
  have h₁ : 0 < r T := by linarith
  have h₂ : 0 < R T := by linarith
  have h₃ : |(R T)⁻¹-(r T)⁻¹| ≤ |r T-R T| := by
    rw [show (R T)⁻¹-(r T)⁻¹ = (r T-R T)/(r T*R T) by field_simp,
      abs_div,abs_of_pos (mul_pos h₁ h₂)]
    exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)
  have hc : ((R T)⁻¹-(r T)⁻¹)*cos (T-β) ≤ |r T-R T| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h₃
  have hs : (P T-p T)*sin (T-β) ≤ |p T-P T| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [score,score,e]
  linarith

namespace Near

theorem separation (w : Window h F) (z : Newton (deadline h) θ (target h F) r p)
    (k : Pulses (deadline h) F q) (e : q (deadline h) = budget F) (m : Newton (deadline h) φ q R P) :
    F*h^3/10 < |r (deadline h)-R (deadline h)| + |p (deadline h)-P (deadline h)| := by
  have hl := of_cap w.rate.le w.cap (w.spends.trans_le w.feasible)
  have hr := of_cap w.rate.le (k.bound w.duration w.rate.le) (e.trans_le w.feasible)
  have hg := projected_gap (β := 2*h) z m hl hr w.duration (w.spends.trans e.symm)
  linarith [target_band w z,two_band w k e m,mul_le_mul_of_nonneg_left (cubic w.width) w.rate.le]

theorem no_two (w : Window h F) :
    Capped (deadline h) F id (target h F) ∧ target h F (deadline h) = budget F ∧
    ∃ θ r p, Newton (deadline h) θ (target h F) r p ∧
    ∀ q φ R P, Pulses (deadline h) F q → q (deadline h) = budget F →
      Newton (deadline h) φ q R P →
      F*h^3/10 < |r (deadline h)-R (deadline h)| + |p (deadline h)-P (deadline h)| := by
  obtain ⟨_,_,_,n⟩ := exists_motion w.duration (of_cap w.rate.le w.cap (w.spends.trans_le w.feasible))
  exact ⟨w.cap,w.spends,_,_,_,n,fun _ _ _ _ k e m => separation w n k e m⟩

end Near
end LongWind
