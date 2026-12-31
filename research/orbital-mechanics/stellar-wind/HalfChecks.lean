import HalfOrbit

open Set Real Wind OrbitLoss

example {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 π) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) :=
  HalfOrbit.compress ht hf hq hc d e n

#print axioms HalfOrbit.compress
