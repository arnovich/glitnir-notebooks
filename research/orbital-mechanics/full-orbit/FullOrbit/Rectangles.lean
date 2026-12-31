import FullOrbit.Circular
import FullOrbit.FilterGoals
import FullOrbit.Partition

/-! Twenty-one rectangles suffice for both inequalities of the clamped
test. Each proof computes the packed sign test in the Lean kernel. -/
namespace FullOrbit.Pack
open E Set
local infixl:70 " /ₙ " => E.div

private theorem rectangle (p : E × E) (B : Box) (tree : Tree) (h : tree.ok p B = true)
    {x y : ℝ} (hx : x ∈ Icc ((B.a:ℝ)/1000) ((B.b:ℝ)/1000))
    (hy : y ∈ Icc ((B.c:ℝ)/1000) ((B.d:ℝ)/1000))
    (hz : (0:ℝ) ∈ Icc ((B.e:ℝ)/1000) ((B.f:ℝ)/1000))
    (u : y ≤ x) (v : 0 ≤ x) :
    0 < E.eval x y 0 p.1 ∧ 0 < E.eval x y 0 p.2 :=
  certify p B tree h hx hy hz u v (.inl rfl)

set_option maxHeartbeats 3000000 in
theorem rows : FilterGoals.Rows := by
  constructor
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (early X Y 10 1 (gap X + 2)) ⟨1400,2000,0,590,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (early X Y 10 (floorNum Y) Y) ⟨1400,2000,590,2000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (early X Y 5 1 (gap X + 2)) ⟨2000,2700,0,590,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (early X Y 5 (floorNum Y) Y) ⟨2000,2700,590,2700,0,0⟩
        (.splitY 1645 .leaf (.splitY 2172 .leaf (.splitX 2350 (.splitY 2436 .leaf .skip) .leaf))) (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (early X Y (14 /ₙ 5) 1 (gap X + 2)) ⟨2700,3000,0,590,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (early X Y (14 /ₙ 5) (floorNum Y) Y) ⟨2700,3000,590,3000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) (X - 11 /ₙ 4) 0 0) ⟨3000,3100,700,1000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) (X - 11 /ₙ 4) 0 (tail Y)) ⟨3000,3100,1000,3100,0,0⟩
        (.splitY 2050 .leaf .leaf) (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) (X - 11 /ₙ 4) (X - 31 /ₙ 10) 0) ⟨3100,3750,700,1000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) (X - 11 /ₙ 4) (X - 31 /ₙ 10) (tail Y)) ⟨3100,3750,1000,3750,0,0⟩
        (.splitY 2375 .leaf .leaf) (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) 1 (X - 31 /ₙ 10) 0) ⟨3750,4000,700,1000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (middle X Y (7*gap X /ₙ 10) 1 (X - 31 /ₙ 10) (tail Y)) ⟨3750,4000,1000,4000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    constructor
    · intro l hl
      refine rectangle (middle X Y (3*gap X /ₙ 5) 1 1 0) ⟨4000,5250,700,1000,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
    · intro l hl
      refine rectangle (middle X Y (3*gap X /ₙ 5) 1 1 (tail Y)) ⟨4000,5250,1000,5250,0,0⟩
        (.splitY 3125 .leaf .leaf) (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith
  · intro d hd
    · intro l hl
      refine rectangle (late X Y) ⟨5250,6284,1800,6284,0,0⟩
        .leaf (by decide +kernel) (x := d) (y := l) ?_ ?_ ?_ ?_ ?_
      all_goals
        norm_num [mem_Icc] at *
      all_goals first | linarith | constructor <;> linarith

end FullOrbit.Pack
