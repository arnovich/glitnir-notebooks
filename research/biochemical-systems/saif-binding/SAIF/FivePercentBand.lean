import SAIF.Ranges

/-! # Verified bounds for all parameters in the three closed intervals

Each short calculation includes the handoff into the next region. Splitting
the check here keeps intermediate arithmetic local to one proof.
-/

namespace SAIF.Tube.Strip

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem large_entry :
    joins false true waiting.center waiting.radius largeEntry.center largeEntry.radius = true := by
  decide +kernel

private theorem large₁ :
    passes large 300 large03 largeFront 0 (Pair.same largeEntry) = true := by decide +kernel
private theorem large₂ :
    passes large 1000 large10 largeDip 300 large03 = true := by decide +kernel
private theorem large₃ :
    passes large 2000 large20 largeRise 1000 large10 = true := by decide +kernel
private theorem large₄ :
    passes large 3000 large30 largeReturn 2000 large20 = true := by decide +kernel
private theorem large₅ :
    passes large 5000 large50 largeMiddle 3000 large30 = true := by decide +kernel
private theorem large₆ :
    passes large 8000 large80 largeBack 5000 large50 = true := by decide +kernel
private theorem large₇ :
    passes large 13000 largeTail largeLast 8000 large80 = true := by decide +kernel
private theorem large₈ :
    large.check 13000 101000 false largeTail largeTail = true := by decide +kernel

theorem large_checked : large.claim largeEntry :=
  Family.prove (advance_group large₁ (advance_group large₂ (advance_group large₃
    (advance_group large₄ (advance_group large₅ (advance_group large₆
      (advance_group large₇ (hold_group large₈))))))))

end SAIF.Tube.Strip
