import SAIF.LateStart
import SAIF.Ranges
import SAIF.SharpPath

/-! # A closer look at two particular waiting times

The four endpoint calculations use narrower radii. Capacity is in
ten-thousandths and the widths below are in billionths. The two lower
capacities must keep the entire dip window above 1.8. For the upper
capacities one violation at elapsed time 0.565 is enough.
-/

namespace SAIF.Tube.Strip

def endpoint (n : ℕ) (upper : Bool) : Family :=
  let test := if upper then ⟨565,565,.output,1700,1800⟩
              else ⟨500,600,.output,1800,1900⟩
  ⟨false,n,n,[test]⟩

private def width (d v u w s : ℕ) : Row Ball :=
  let r (n : ℕ) : Ball := ⟨Nat.mul n 1000000000,0,0⟩
  ![r d,r v,r u,r w,r s]

def initial (late : Bool) := if late then lateBox 14 else Sharp.entry

def widths48 (late : Bool) : Row Ball :=
  if late then width 905 1366 2024 55 371 else width 14116 3887 3020 96 1034

def firstPart (late : Bool) : List Step :=
  stage 12 5 2 (if late then width 335 105 249 725 27 else width 14803 2989 1304 734 218) ++
  stage 20 7 2 (if late then width 430 384 1380 229 114 else width 14451 3142 2401 258 612) ++
  stage 40 7 4 (widths48 late)

/-- The reference point at 0.48 is defined by the same recurrence. -/
def midBox (x : Box) (late : Bool) (n : ℕ) : Pair :=
  let q := advance (dose n) (milli 60) 10 x.center
  let p := advance (dose n) (milli 420) 42 q
  ⟨p,p,fun i => widths48 late i + ⟨100000000,0,0⟩⟩

def at48 (late : Bool) (n : ℕ) := midBox (initial late) late n

def lastPart (late : Bool) : List Step :=
  stage 10 6 1 (if late then width 1005 1461 1973 38 346 else width 14042 3940 2969 80 976) ++
  stage 4 9 1 (if late then width 1064 1507 1941 32 331 else width 13998 3963 2936 74 942) ++
  stage 6 5 1 (if late then width 1114 1544 1915 29 320 else width 13961 3981 2910 72 916)

theorem endpoint_bound {late upper : Bool} {n : ℕ}
    (a : passes (endpoint n upper) 480 (at48 late n)
      (firstPart late) 0 (Pair.same (initial late)) = true)
    (b : finishes (endpoint n upper) (lastPart late) 480 (at48 late n) = true) :
    (endpoint n upper).claim (initial late) :=
  Family.prove (advance_group a (finish_group b))

end SAIF.Tube.Strip
