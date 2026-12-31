import HalfOrbit.Select

/-! A selection from the three comparison principles, with uniqueness
of the cumulative loss function even for degenerate parameters. -/
open Set Wind HalfOrbit

example {T F Q a b c : ℝ} {q : ℝ → ℝ} (h : Frame T F Q) (o : Orders T F Q)
    (d : Reading T F Q q a b c) :
    ∃ z ∈ parameters T F Q, Reading T F Q (pulse F Q z) a b c ∧
      ∀ w ∈ parameters T F Q, Reading T F Q (pulse F Q w) a b c →
        EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) :=
  HalfOrbit.select h o d

#print axioms HalfOrbit.select
