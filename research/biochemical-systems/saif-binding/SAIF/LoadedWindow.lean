import SAIF.Assemble
import SAIF.Profiles

/-! # The first three time units at capacity two

The waiting box already covers the unloaded trajectory at every allowed
switch time. Change coordinates at that box, then enclose the first
three units of the loaded phase. Only the windows containing the minimum
and the return through 1.8 require the sharper bounds below.
-/

namespace SAIF.Tube

private def micro (n : ℕ) : Ball := ⟨Nat.mul n 1000000000000, 0, 0⟩

private def post (d v u w s : ℕ) : Row Ball :=
  ![micro d, micro v, micro u, micro w, micro s]

private def blend (a b : Row Ball) (n m : ℕ) : Row Ball :=
  let t : Ball := ⟨Nat.div (Nat.mul n scale) m,0,0⟩
  fun i => (a i + t * (b i - a i)).cut

/-- The reference knot for a block boundary is defined by the same elementary
recurrence as its internal knots. Transfers are always checked independently. -/
private def fromBox (f : Bool) (x : Box) (m n : ℕ) (r : Row Ball) : Box :=
  ⟨advance (load f) (milli m) n x.center, r⟩

def arrival : Box := ⟨waiting.center, post 7500 2330 1370 195 1300⟩
private def r1 := post 9360 3740 3310 73 1040
private def r3 := post 14380 6580 3270 54 690
def l01 : Box := fromBox true arrival 100 40 (blend arrival.radius r1 1 10)
def l05 : Box := fromBox true l01 400 40 (blend arrival.radius r1 5 10)
def l06 : Box := fromBox true l05 100 10 (blend arrival.radius r1 6 10)
def l1 : Box := fromBox true l06 400 32 r1
def l2 : Box := fromBox true l1 1000 50 (blend r1 r3 10 20)
def l27 : Box := fromBox true l2 700 35 (blend r1 r3 17 20)
def l29 : Box := fromBox true l27 200 10 (blend r1 r3 19 20)
def l3 : Box := fromBox true l29 100 5 r3

theorem joinAtSwitch :
    joins false true waiting.center waiting.radius arrival.center arrival.radius = true := by
  decide +kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem arrival_to_l01 : Route true arrival l01 (1/10) (13/10) 2 .falling := by
  refine route (m := 10) (n := 10) (k := 4) (target := trimmed true l01)
    (low := milli 1300) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l01_to_l05 : Route true l01 l05 (2/5) (13/10) (9/5) .falling := by
  refine route (m := 20) (n := 20) (k := 2) (target := trimmed true l05)
    (low := milli 1300) (high := milli 1800)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l05_to_l06 : Route true l05 l06 (1/10) (13/10) (33/25) .turning := by
  refine route (m := 20) (n := 5) (k := 2) (target := trimmed true l06)
    (low := milli 1300) (high := milli 1320)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l06_to_l1 : Route true l06 l1 (2/5) (13/10) (9/5) .rising := by
  refine route (m := 50) (n := 8) (k := 4) (target := trimmed true l1)
    (low := milli 1300) (high := milli 1800)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l1_to_l2 : Route true l1 l2 1 (13/10) (9/5) .rising := by
  refine route (m := 100) (n := 10) (k := 5) (target := trimmed true l2)
    (low := milli 1300) (high := milli 1800)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l2_to_l27 : Route true l2 l27 (7/10) (13/10) (9/5) .rising := by
  refine route (m := 100) (n := 7) (k := 5) (target := trimmed true l27)
    (low := milli 1300) (high := milli 1800)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l27_to_l29 : Route true l27 l29 (1/5) (13/10) 2 .rising := by
  refine route (m := 100) (n := 2) (k := 5) (target := trimmed true l29)
    (low := milli 1300) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem l29_to_l3 : Route true l29 l3 (1/10) (9/5) 2 .either := by
  refine route (m := 100) (n := 1) (k := 5) (target := trimmed true l3)
    (low := milli 1800) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli]) ?_
  decide +kernel

theorem rising_back : Route true l06 l27 (21/10) (13/10) (9/5) .rising := by
  have two : Route true l06 l2 (7/5) (13/10) (9/5) .rising := l06_to_l1.append l1_to_l2 (r := 7/5)
    (by norm_num) (by norm_num) (by norm_num)
  intro a b l X hs beg stop start
  exact two.append l2_to_l27 (r := 21/10) (by norm_num) (by norm_num) (by norm_num)
    hs beg stop start

end SAIF.Tube
