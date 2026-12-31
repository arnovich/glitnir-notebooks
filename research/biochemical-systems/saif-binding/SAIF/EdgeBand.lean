import SAIF.Ranges

/-! # Verified bounds for all parameters in the three closed intervals

Each short calculation includes the handoff into the next region. Splitting
the check here keeps intermediate arithmetic local to one proof.
-/

namespace SAIF.Tube.Strip

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem narrow₁ :
    passes narrow 300 narrow03 narrowFront 0 (Pair.same waiting) = true := by decide +kernel
private theorem narrow₂ :
    passes narrow 900 narrow09 narrowDip 300 narrow03 = true := by decide +kernel
private theorem narrow₃ :
    passes narrow 4500 narrow45 narrowMiddle 900 narrow09 = true := by decide +kernel
private theorem narrow₄ :
    passes narrow 7500 narrow75 narrowBack 4500 narrow45 = true := by decide +kernel
private theorem narrow₅ :
    passes narrow 11500 narrowTail narrowLast 7500 narrow75 = true := by decide +kernel
private theorem narrow₆ :
    narrow.check 11500 101000 false narrowTail narrowTail = true := by decide +kernel

theorem narrow_checked : narrow.claim waiting :=
  Family.prove (advance_group narrow₁ (advance_group narrow₂ (advance_group narrow₃
    (advance_group narrow₄ (advance_group narrow₅ (hold_group narrow₆))))))

end SAIF.Tube.Strip
