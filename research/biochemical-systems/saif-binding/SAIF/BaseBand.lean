import SAIF.Ranges

/-! # Verified bounds for all parameters in the three closed intervals

Each short calculation includes the handoff into the next region. Splitting
the check here keeps intermediate arithmetic local to one proof.
-/

namespace SAIF.Tube.Strip

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem broad₁ :
    passes broad 900 broad09 broadFront 0 (Pair.same waiting) = true := by decide +kernel
private theorem broad₂ :
    passes broad 4500 broad45 broadMiddle 900 broad09 = true := by decide +kernel
private theorem broad₃ :
    passes broad 7500 broad75 broadBack 4500 broad45 = true := by decide +kernel
private theorem broad₄ :
    passes broad 11500 broadTail broadLast 7500 broad75 = true := by decide +kernel
private theorem broad₅ :
    broad.check 11500 101000 false broadTail broadTail = true := by decide +kernel

theorem broad_checked : broad.claim waiting :=
  Family.prove (advance_group broad₁ (advance_group broad₂ (advance_group broad₃
    (advance_group broad₄ (hold_group broad₅)))))

end SAIF.Tube.Strip
