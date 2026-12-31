import FullOrbit.Criterion
import FullOrbit.LambdaTable
import FullOrbit.Limit
import FullOrbit.Rectangles
import FullOrbit.Slabs
import FullOrbit.Taylor
import FullOrbit.Triple

/-! The exact deadline for universal two-burst compression.
All time and rate bounds are in physical time. -/
noncomputable section
namespace FullOrbit
open Set Real Wind OrbitLoss

/-- The angular separation criterion holds at every physical rate cap. -/
theorem criterion {F : ℝ} (hf : 0 < F) : Criterion F := by
  intro L X Y h hx hy dx dy
  have hm := ac_m X Y dx dy hf
  have p := Triple.bound taylor Pack.triples h hx hy (ac_q X dx hf) (ac_q Y dy hf) hm
  exact separated_of_table taylor Pack.rows h hm hx hy p

/-- At most two full-rate intervals reproduce all four readings. Their
cumulative history on the observation interval is unique. -/
theorem compress {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) :=
  of_criterion ht hf hq hc d e n (criterion hf)

/-- The endpoint is included. Each strictly later deadline fails for
some cap and history, even if uniqueness is dropped. -/
theorem sharp {T : ℝ} (ht : 0 ≤ T) : Universal T ↔ T ≤ 2*π := by
  constructor
  · exact fun h => le_of_not_gt fun h' => beyond h' h
  intro h F Q q θ r p hf hq hc d e n
  obtain ⟨z,hz,_,_,m,_⟩ := compress ⟨ht,h⟩ hf hq hc d e n
  exact ⟨z,hz,m⟩

end FullOrbit
