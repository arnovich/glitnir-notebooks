import LongWind.Bands
import LongWind.Unique

/-! A gap between reciprocal radii also separates the actual radii.
The original radius is one and no history can decrease it below one. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

variable {T : ℝ} {θ q r p φ R P : ℝ → ℝ}

/-- The radius never falls below its initial value, and the magnitude of
the radial velocity cannot exceed the cumulative loss. -/
theorem exterior (h : Law T q) (n : Newton T θ q r p) (ht : 0 ≤ T) :
    1 ≤ r T ∧ |p T| ≤ q T := by
  obtain ⟨_,hu,hp⟩ := strip n.motion n.turn h ht
  exact ⟨(inv_le_one₀ (n.positive T (right_mem_Icc.mpr ht))).mp (by linarith),hp⟩

lemma radius_gap {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : y⁻¹ + 3/50000 < x⁻¹) : x + 3/50000 < y := by
  have x₀ : 0 < x := by linarith
  have y₀ : 0 < y := by linarith
  have hb : 1 ≤ x*y := one_le_mul_of_one_le_of_one_le hx hy
  field_simp at h
  linarith

theorem separation (n : Newton duration θ target r p) (k : Two q)
    (e : q duration = loss) (m : Newton duration φ q R P) :
    (R duration)⁻¹ + 3/50000 < (r duration)⁻¹ ∧
    r duration + 3/50000 < R duration := by
  have hl : loss ≤ 1 := by linarith [loss_small]
  have hr := (exterior (of_cap cap_pos.le target_cap (target_total.trans_le hl)) n duration_pos.le).1
  have hR := (exterior (of_cap cap_pos.le k.cap_bound (e.trans_le hl)) m duration_pos.le).1
  have h : (R duration)⁻¹ + 3/50000 < (r duration)⁻¹ := by
    linarith [target_band n,two_band k e m]
  exact ⟨h,radius_gap hr hR h⟩

/-- At time 4π, spending 2π/10000 in the three prescribed intervals
achieves a radius that no two saturated intervals can reach at equal
loss, even if the terminal angle and speed are left free. -/
theorem no_two :
    Capped duration cap id target ∧ target duration = loss ∧
    ∃ θ r p, Newton duration θ target r p ∧
      ∀ q φ R P, Two q → q duration = loss → Newton duration φ q R P →
        r duration + 3/50000 < R duration := by
  obtain ⟨_,_,_,n,_⟩ := well_posed duration_pos.le cap_pos.le target_cap
    (target_total.trans_le (by linarith [loss_small]))
  exact ⟨target_cap,target_total,_,_,_,n,fun _ _ _ _ k e m => (separation n k e m).2⟩

theorem competitor (h : Two q) (e : q duration = loss) :
    Capped duration cap id q ∧ ∃ φ R P, Newton duration φ q R P := by
  obtain ⟨_,_,_,n,_⟩ := well_posed duration_pos.le cap_pos.le h.cap_bound
    (e.trans_le (by linarith [loss_small]))
  exact ⟨h.cap_bound,_,_,_,n⟩

end LongWind
