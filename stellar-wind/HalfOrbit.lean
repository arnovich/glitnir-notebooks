import HalfOrbit.Orders
import HalfOrbit.Select

/-! Every admissible wind up to and including half the original period
has exactly one representative as a cumulative two-burst history. -/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

theorem compress {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 π) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) := by
  have h : Frame T F Q := ⟨ht,hf,hq,hc⟩
  have i : Reading T F Q q (-θ T) (r T) (-p T) := ⟨d,e,θ,r,p,n,rfl,rfl,rfl⟩
  obtain ⟨z,hz,⟨dz,ez,φ,R,P,m,ha,hr,hp⟩,unique⟩ := select h (orders h) i
  refine ⟨z,hz,dz,ez,⟨φ,R,P,m,hr,neg_injective hp,neg_injective ha⟩,?_⟩
  intro w hw other S U l eqr eqp eqa
  exact unique w hw ⟨h.cap hw,finish hw,other,S,U,l,congrArg Neg.neg eqa,eqr,congrArg Neg.neg eqp⟩

end HalfOrbit
