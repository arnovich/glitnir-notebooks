import LongWind.Horizon
import Wind.Delay

/-! No deadline strictly past one period works for every wind.
The earlier obstruction uses the same delayed cumulative pulse. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

def Universal (T : ℝ) : Prop :=
  ∀ (F Q : ℝ) (q θ r p : ℝ → ℝ), 0 < F → Q ∈ Ico 0 1 → Q ≤ F*T →
    Capped T F id q → q T = Q → Newton T θ q r p →
      ∃ z ∈ parameters T F Q, ∃ φ R P, Newton T φ (pulse F Q z) R P ∧
        R T = r T ∧ P T = p T ∧ φ T = θ T

theorem beyond {T : ℝ} (ht : 2*π < T) : ¬Universal T := by
  intro h
  have ha := LongWind.allowance_pos ht
  let F := LongWind.allowance T / 2
  have hf : F ∈ Ioc 0 (LongWind.allowance T) := ⟨half_pos ha,(half_lt_self ha).le⟩
  have hu := LongWind.budget_le ht (right_mem_Ioc.mpr ha)
  have hq : LongWind.budget F ∈ Ico 0 1 := by
    unfold F LongWind.budget
    unfold LongWind.budget at hu
    exact ⟨by positivity,by linarith⟩
  have hc : LongWind.budget F ≤ F*T := by
    rw [LongWind.budget,mul_comm]
    exact mul_le_mul_of_nonneg_left ht.le hf.1.le
  obtain ⟨cap,tot,θ,r,p,n,_⟩ := LongWind.obstruction ht hf
  obtain ⟨z,hz,φ,R,P,m,hr,hp,_⟩ := h F _ _ _ _ _ hf.1 hq hc cap tot n
  have miss := LongWind.excludes_delayed ht hf n hz.1 hz.2.1 hz.2.2 m
  rw [hr,hp,sub_self,sub_self,abs_zero,zero_add] at miss
  exact (LongWind.margin_pos ht hf.1).not_ge miss.le

end FullOrbit
