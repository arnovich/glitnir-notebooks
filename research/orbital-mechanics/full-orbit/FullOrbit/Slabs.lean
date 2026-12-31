import FullOrbit.PairBox
import FullOrbit.TripleGoals

/-! The two-lag inequalities on ten deadline ranges. The split trees
cover the entire ordered domain, including the boundaries of each box. -/
namespace FullOrbit.Pack
open E Set
local infixl:70 " /ₙ " => E.div

set_option maxHeartbeats 3000000 in
private theorem slab1 (d : ℝ) (hd : d ∈ Icc (1400/1000 : ℝ) (3000/1000)) :
    TripleGoals.Row d (200/100) (600/1000) 60 (580/1000) 100 (94/100) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 580/1000 <;> by_cases hw : u ≤ 600/1000 <;> by_cases ht : v ≤ 600/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (200 /ₙ 100) (600 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 0) ⟨1400,3000,0,580,0,600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (200 /ₙ 100) (600 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 (tailCost (200 /ₙ 100) (600 /ₙ 1000) Z)) ⟨1400,3000,0,580,600,3000⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (200 /ₙ 100) (600 /ₙ 1000) 60 100 (Y - (94 /ₙ 100)*cut Y) Y
      0 0) ⟨1400,3000,580,600,580,600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (200 /ₙ 100) (600 /ₙ 1000) 60 100 (Y - (94 /ₙ 100)*cut Y) Y
      0 (tailCost (200 /ₙ 100) (600 /ₙ 1000) Z)) ⟨1400,3000,580,600,600,3000⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (200 /ₙ 100) (600 /ₙ 1000) 60 100 (Y - (94 /ₙ 100)*cut Y) Y
      (tailCost (200 /ₙ 100) (600 /ₙ 1000) Y) (tailCost (200 /ₙ 100) (600 /ₙ 1000) Z)) ⟨1400,3000,600,3000,600,3000⟩
      (.splitY 1800 .leaf (.splitZ 1800 (.splitX 2200 (.splitY 2400 (.splitZ 1200 .skip (.splitX 1800 (.splitY 2100 .leaf .skip) .leaf)) .skip) (.splitY 2400 .leaf .skip)) (.splitX 2200 (.splitY 2400 (.splitZ 2400 (.splitX 1800 (.splitY 2100 .leaf .skip) .leaf) .skip) .skip) .leaf))) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab2 (d : ℝ) (hd : d ∈ Icc (3000/1000 : ℝ) (3600/1000)) :
    TripleGoals.Row d (220/100) (550/1000) 60 (610/1000) 100 (94/100) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 610/1000 <;> by_cases hw : u ≤ 550/1000 <;> by_cases ht : v ≤ 550/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 0) ⟨3000,3600,0,550,0,550⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3000,3600,0,550,550,3600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      (tailCost (220 /ₙ 100) (550 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3000,3600,550,610,550,3600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 (Y - (94 /ₙ 100)*cut Y) Y
      (tailCost (220 /ₙ 100) (550 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3000,3600,610,3600,610,3600⟩
      (.splitY 2105 .leaf (.splitZ 2105 (.splitY 2852 .leaf .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab3 (d : ℝ) (hd : d ∈ Icc (3600/1000 : ℝ) (3800/1000)) :
    TripleGoals.Row d (220/100) (550/1000) 60 (610/1000) 100 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 610/1000 <;> by_cases hw : u ≤ 550/1000 <;> by_cases ht : v ≤ 550/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 0) ⟨3600,3800,0,550,0,550⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      0 (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3600,3800,0,550,550,3800⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 1 (gap X + 158 /ₙ 100)
      (tailCost (220 /ₙ 100) (550 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3600,3800,550,610,550,3800⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (550 /ₙ 1000) 60 100 (Y - (lateBound X)*cut Y) Y
      (tailCost (220 /ₙ 100) (550 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (550 /ₙ 1000) Z)) ⟨3600,3800,610,3800,610,3800⟩
      (.splitY 2205 .leaf (.splitZ 2205 (.splitY 3002 .leaf .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab4 (d : ℝ) (hd : d ∈ Icc (3800/1000 : ℝ) (4400/1000)) :
    TripleGoals.Row d (220/100) (500/1000) 65 (590/1000) 100 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 590/1000 <;> by_cases hw : u ≤ 500/1000 <;> by_cases ht : v ≤ 500/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (220 /ₙ 100) (500 /ₙ 1000) 65 100 1 (gap X + 158 /ₙ 100)
      0 0) ⟨3800,4400,0,500,0,500⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (500 /ₙ 1000) 65 100 1 (gap X + 158 /ₙ 100)
      0 (tailCost (220 /ₙ 100) (500 /ₙ 1000) Z)) ⟨3800,4400,0,500,500,4400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (500 /ₙ 1000) 65 100 1 (gap X + 158 /ₙ 100)
      (tailCost (220 /ₙ 100) (500 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (500 /ₙ 1000) Z)) ⟨3800,4400,500,590,500,4400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (220 /ₙ 100) (500 /ₙ 1000) 65 100 (Y - (lateBound X)*cut Y) Y
      (tailCost (220 /ₙ 100) (500 /ₙ 1000) Y) (tailCost (220 /ₙ 100) (500 /ₙ 1000) Z)) ⟨3800,4400,590,4400,590,4400⟩
      (.splitY 2495 (.splitZ 2495 (.splitY 1542 .leaf (.splitZ 1542 (.splitY 2018 (.splitZ 1066 .skip .leaf) .skip) .leaf)) .leaf) (.splitZ 2495 (.splitY 3447 (.splitZ 1542 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab5 (d : ℝ) (hd : d ∈ Icc (4400/1000 : ℝ) (4800/1000)) :
    TripleGoals.Row d (210/100) (400/1000) 55 (510/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 510/1000 <;> by_cases hw : u ≤ 400/1000 <;> by_cases ht : v ≤ 400/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (210 /ₙ 100) (400 /ₙ 1000) 55 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨4400,4800,0,400,0,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (210 /ₙ 100) (400 /ₙ 1000) 55 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (210 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4400,4800,0,400,400,4800⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (210 /ₙ 100) (400 /ₙ 1000) 55 70 1 (gap X + 158 /ₙ 100)
      (tailCost (210 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (210 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4400,4800,400,510,400,4800⟩
      (.splitZ 2600 .leaf .leaf) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (210 /ₙ 100) (400 /ₙ 1000) 55 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (210 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (210 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4400,4800,510,4800,510,4800⟩
      (.splitY 2655 (.splitZ 2655 (.splitY 1582 (.splitZ 1582 (.splitY 1046 .leaf (.splitZ 1046 (.splitY 1314 .leaf .skip) .leaf)) .leaf) (.splitZ 1582 (.splitY 2118 (.splitZ 1046 .skip .leaf) .skip) .leaf)) .leaf) (.splitZ 2655 (.splitY 3727 (.splitZ 1582 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab6 (d : ℝ) (hd : d ∈ Icc (4800/1000 : ℝ) (5000/1000)) :
    TripleGoals.Row d (190/100) (400/1000) 45 (450/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 450/1000 <;> by_cases hw : u ≤ 400/1000 <;> by_cases ht : v ≤ 400/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (190 /ₙ 100) (400 /ₙ 1000) 45 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨4800,5000,0,400,0,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (190 /ₙ 100) (400 /ₙ 1000) 45 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (190 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4800,5000,0,400,400,5000⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (190 /ₙ 100) (400 /ₙ 1000) 45 70 1 (gap X + 158 /ₙ 100)
      (tailCost (190 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (190 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4800,5000,400,450,400,5000⟩
      (.splitZ 2700 .leaf .leaf) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (190 /ₙ 100) (400 /ₙ 1000) 45 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (190 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (190 /ₙ 100) (400 /ₙ 1000) Z)) ⟨4800,5000,450,5000,450,5000⟩
      (.splitY 2725 (.splitZ 2725 (.splitY 1587 (.splitZ 1587 (.splitY 1018 .leaf (.splitZ 1018 (.splitY 1302 (.splitZ 734 .skip (.splitY 1160 .leaf .skip)) .skip) (.splitY 1302 .leaf (.splitZ 1302 (.splitY 1444 .leaf .skip) .leaf)))) .leaf) (.splitZ 1587 (.splitY 2156 (.splitZ 1018 .skip (.splitY 1871 (.splitZ 1302 .skip .leaf) .skip)) .skip) .leaf)) .leaf) (.splitZ 2725 (.splitY 3862 (.splitZ 1587 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab7 (d : ℝ) (hd : d ∈ Icc (5000/1000 : ℝ) (5500/1000)) :
    TripleGoals.Row d (180/100) (400/1000) 40 (350/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 350/1000 <;> by_cases hw : u ≤ 400/1000 <;> by_cases ht : v ≤ 400/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (180 /ₙ 100) (400 /ₙ 1000) 40 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨5000,5500,0,350,0,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (180 /ₙ 100) (400 /ₙ 1000) 40 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (180 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5000,5500,0,350,400,5500⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (180 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      0 0) ⟨5000,5500,350,400,350,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (180 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      0 (tailCost (180 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5000,5500,350,400,400,5500⟩
      (.splitZ 2950 .leaf .leaf) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (180 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (180 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (180 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5000,5500,400,5500,400,5500⟩
      (.splitY 2950 (.splitZ 2950 (.splitY 1675 (.splitZ 1675 (.splitY 1037 .leaf (.splitZ 1037 (.splitY 1356 (.splitZ 718 .skip (.splitX 5250 (.splitY 1196 .leaf .skip) (.splitY 1196 .leaf .skip))) .skip) (.splitY 1356 .leaf (.splitZ 1356 (.splitX 5250 (.splitY 1515 .leaf .skip) (.splitY 1515 .leaf .skip)) .leaf)))) .leaf) (.splitZ 1675 (.splitY 2312 (.splitZ 1037 .skip (.splitZ 1356 .skip .leaf)) .skip) .leaf)) .leaf) (.splitZ 2950 (.splitY 4225 (.splitZ 1675 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab8 (d : ℝ) (hd : d ∈ Icc (5500/1000 : ℝ) (5600/1000)) :
    TripleGoals.Row d (165/100) (400/1000) 40 (320/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 320/1000 <;> by_cases hw : u ≤ 400/1000 <;> by_cases ht : v ≤ 400/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (165 /ₙ 100) (400 /ₙ 1000) 40 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨5500,5600,0,320,0,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (165 /ₙ 100) (400 /ₙ 1000) 40 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (165 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5500,5600,0,320,400,5600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (165 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      0 0) ⟨5500,5600,320,400,320,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (165 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      0 (tailCost (165 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5500,5600,320,400,400,5600⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (165 /ₙ 100) (400 /ₙ 1000) 40 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (165 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (165 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5500,5600,400,5600,400,5600⟩
      (.splitY 3000 (.splitZ 3000 (.splitY 1700 (.splitZ 1700 (.splitY 1050 .leaf (.splitZ 1050 (.splitY 1375 (.splitZ 725 .skip (.splitY 1212 .leaf .skip)) .skip) .leaf)) .leaf) (.splitZ 1700 (.splitY 2350 (.splitZ 1050 .skip .leaf) .skip) .leaf)) .leaf) (.splitZ 3000 (.splitY 4300 (.splitZ 1700 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab9 (d : ℝ) (hd : d ∈ Icc (5600/1000 : ℝ) (5900/1000)) :
    TripleGoals.Row d (150/100) (400/1000) 35 (280/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 280/1000 <;> by_cases hw : u ≤ 400/1000 <;> by_cases ht : v ≤ 400/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (150 /ₙ 100) (400 /ₙ 1000) 35 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨5600,5900,0,280,0,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (150 /ₙ 100) (400 /ₙ 1000) 35 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (150 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5600,5900,0,280,400,5900⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (150 /ₙ 100) (400 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      0 0) ⟨5600,5900,280,400,280,400⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (150 /ₙ 100) (400 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      0 (tailCost (150 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5600,5900,280,400,400,5900⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (150 /ₙ 100) (400 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (150 /ₙ 100) (400 /ₙ 1000) Y) (tailCost (150 /ₙ 100) (400 /ₙ 1000) Z)) ⟨5600,5900,400,5900,400,5900⟩
      (.splitY 3150 (.splitZ 3150 (.splitY 1775 (.splitZ 1775 (.splitY 1087 .leaf (.splitZ 1087 (.splitY 1431 (.splitZ 743 .skip (.splitY 1259 .leaf .skip)) .skip) .leaf)) .leaf) (.splitZ 1775 (.splitY 2462 (.splitZ 1087 .skip .leaf) .skip) .leaf)) .leaf) (.splitZ 3150 (.splitY 4525 (.splitZ 1775 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

set_option maxHeartbeats 3000000 in
private theorem slab10 (d : ℝ) (hd : d ∈ Icc (5900/1000 : ℝ) (6284/1000)) :
    TripleGoals.Row d (135/100) (300/1000) 35 (230/1000) 70 (TripleGoals.lateBound d) := by
  intro u hu v hv
  obtain ⟨hl,hh⟩ := hd
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  by_cases hr : u ≤ 230/1000 <;> by_cases hw : u ≤ 300/1000 <;> by_cases ht : v ≤ 300/1000
  · simp only [hr,hw,ht,ite_true]
    refine certify (triple X Y Z (135 /ₙ 100) (300 /ₙ 1000) 35 70 1 (gap X + 158 /ₙ 100)
      0 0) ⟨5900,6284,0,230,0,300⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (135 /ₙ 100) (300 /ₙ 1000) 35 70 1 (gap X + 158 /ₙ 100)
      0 (tailCost (135 /ₙ 100) (300 /ₙ 1000) Z)) ⟨5900,6284,0,230,300,6284⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (135 /ₙ 100) (300 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      0 0) ⟨5900,6284,230,300,230,300⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · simp only [hr,hw,ht,ite_true,ite_false]
    refine certify (triple X Y Z (135 /ₙ 100) (300 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      0 (tailCost (135 /ₙ 100) (300 /ₙ 1000) Z)) ⟨5900,6284,230,300,300,6284⟩
      .leaf (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith
  · linarith
  · simp only [hr,hw,ht,ite_false]
    refine certify (triple X Y Z (135 /ₙ 100) (300 /ₙ 1000) 35 70 (Y - (lateBound X)*cut Y) Y
      (tailCost (135 /ₙ 100) (300 /ₙ 1000) Y) (tailCost (135 /ₙ 100) (300 /ₙ 1000) Z)) ⟨5900,6284,300,6284,300,6284⟩
      (.splitY 3292 (.splitZ 3292 (.splitY 1796 (.splitZ 1796 (.splitY 1048 .leaf (.splitZ 1048 (.splitY 1422 .leaf .skip) .leaf)) .leaf) (.splitZ 1796 (.splitY 2544 (.splitZ 1048 .skip .leaf) .skip) .leaf)) .leaf) (.splitZ 3292 (.splitY 4788 (.splitZ 1796 .skip .leaf) .skip) .leaf)) (by decide +kernel) (x := d) (y := u) (z := v)
      ?_ ?_ ?_ h₂ h₄ (.inr h₃)
    all_goals
      constructor <;> norm_num <;> linarith

theorem triples : TripleGoals.Rows :=
  ⟨slab1,slab2,slab3,slab4,slab5,slab6,slab7,slab8,slab9,slab10⟩

end FullOrbit.Pack
