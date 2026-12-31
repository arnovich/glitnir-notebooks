import SAIF.EndpointData

/-! # Two checkpoints at capacity 0.345

To bracket the last admissible switch at a particular capacity,
propagate the unloaded equations to times 15.6 and 15.8. Start the
same loaded equation from those two distinct states.
-/

namespace SAIF.Tube.Strip
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def longer (n : ℕ) : Box :=
  ⟨advance (load false) (milli (100*n)) (4*n) Sharp.entry.center, Sharp.entry.radius⟩

def extra (n : ℕ) : Bool :=
  (Block.mk false (load false) (milli 100) 4 (milli 1920) (milli 1930)
    (trimmed false (longer n)) (longer n) .either).check n Sharp.entry

theorem wait₁ : extra 16 = true := by decide +kernel

theorem wait₂ : extra 18 = true := by decide +kernel

private theorem from_wait {upper : Bool} {n : ℕ}
    (a : passes (endpoint 3450 upper) 480 (midBox (longer n) false 3450)
      (firstPart false) 0 (Pair.same (longer n)) = true)
    (b : finishes (endpoint 3450 upper) (lastPart false) 480
      (midBox (longer n) false 3450) = true) :
    (endpoint 3450 upper).claim (longer n) :=
  Family.prove (advance_group a (finish_group b))

theorem above_target : (endpoint 3450 false).claim (longer 16) := by
  apply from_wait
  · decide +kernel
  · decide +kernel

theorem below_target : (endpoint 3450 true).claim (longer 18) := by
  apply from_wait
  · decide +kernel
  · decide +kernel

end SAIF.Tube.Strip
