import SAIF.Contact

/-! # Varying capacity by five percent around two

The entire interval of capacities shares a single dip window, a single
interval below the lower edge and a guaranteed return by time three
after the switch. No ordering in capacity is assumed here.
-/

namespace SAIF
open Set Tube Tube.Strip

def DeepDip (τ L : ℝ) (X : ℝ → State) : Prop :=
  (∀ t ∈ Icc τ 100, X t 1 ∈ Ioo (127/100:ℝ) (195/100)) ∧
  (∀ t ∈ Icc τ (τ+3/5), X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5)) ∧
  (∀ t ∈ Icc (τ+3) 100, X t 1 ∈ Ioo (9/5:ℝ) (195/100)) ∧
  (∀ t ∈ Icc (τ+13) 100, X t 1 ∈ Ioo (188/100:ℝ) (192/100)) ∧
  (∃ m ∈ Ioo (τ+1/2) (τ+3/5), field L (X m) 1 = 0 ∧
      (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
      X m 1 ∈ Ioo (127/100:ℝ) (136/100) ∧ X m 1 + X m 4 ∈ Ioo (205/100:ℝ) (11/5)) ∧
  ∃ a ∈ Ioo τ (τ+1/10), ∃ b ∈ Ioo (τ+26/10) (τ+3), X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
    ∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo a b

theorem five_percent {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Icc (19/10:ℝ) (21/10)) (hx : LoadBounds τ L X) : DeepDip τ L X := by
  have H : Record large.goals τ L X := by
    apply large_checked (by linarith [hτ.1] : 0 ≤ τ) _ hx.run.right
      (joins_sound large_entry (waiting_at hτ hx).1)
    norm_num [large, capacityUnit]
    exact hL
  have ht : τ+3 ≤ 100 := by linarith [hτ.2]
  have range (t : ℝ) (h : t ∈ Icc τ 100) : X t 1 ∈ Ioo (127/100:ℝ) (195/100) := by
    have r := H.output (a := 0) (b := 100000) (lo := 1270) (hi := 1950) (by decide)
      h (by constructor <;> norm_num [tick] <;> linarith [h.1,h.2,hτ.1])
    norm_num [tick] at r ⊢
    exact r
  have tail (t : ℝ) (h : t ∈ Icc (τ+3) 100) : X t 1 ∈ Ioo (9/5:ℝ) (195/100) := by
    have r := H.output (a := 3000) (b := 100000) (lo := 1800) (hi := 1950) (by decide)
      (t := t) ⟨by linarith [h.1],h.2⟩
      (by constructor <;> norm_num [tick] <;> linarith [h.1,h.2,hτ.1])
    norm_num [tick] at r ⊢
    exact r
  have shape := H.valley (n := 3000) hτ hx (by norm_num [tick]) (by norm_num [tick])
    (by decide) (by decide) (by decide)
  rw [show tick 3000 = 3 by norm_num [tick]] at shape
  obtain ⟨m,hm,eq,down,up⟩ := shape
  have left : τ < m := by linarith [hm.1]
  have right : m < τ+3 := by linarith [hm.2]
  have inRun : m ∈ Icc τ 100 := ⟨left.le,right.le.trans ht⟩
  have delay : m-τ ∈ Icc (tick 500) (tick 600) := by
    constructor <;> norm_num [tick] <;> linarith [hm.1,hm.2]
  have out := H.output (a := 500) (b := 600) (lo := 1270) (hi := 1360) (by decide)
    inRun delay
  have total := H.total (a := 500) (b := 600) (lo := 2050) (hi := 2200) (by decide)
    inRun delay
  rw [show tick 1270 = 127/100 by norm_num [tick],
    show tick 1360 = 136/100 by norm_num [tick]] at out
  rw [show tick 2050 = 205/100 by norm_num [tick],
    show tick 2200 = 11/5 by norm_num [tick]] at total
  have low : X m 1 < 9/5 := by linarith [out.2]
  refine ⟨range,?_,tail,?_,⟨m,hm,eq,?_,out,total⟩,?_⟩
  · intro t h
    have r := H.total (a := 0) (b := 600) (lo := 1900) (hi := 2200) (by decide)
      (t := t) ⟨h.1,by linarith [h.2]⟩
      (by constructor <;> norm_num [tick] <;> linarith [h.1,h.2])
    norm_num [tick] at r
    exact r
  · intro t h
    have r := H.output (a := 13000) (b := 100000) (lo := 1880) (hi := 1920) (by decide)
      (t := t) ⟨by linarith [h.1],h.2⟩
      (by constructor <;> norm_num [tick] <;> linarith [h.1,h.2,hτ.1])
    norm_num [tick] at r ⊢
    exact r
  · intro t h ne
    rcases lt_or_gt_of_ne ne with a | b
    · exact down ⟨h.1,a.le⟩ ⟨left.le,le_rfl⟩ a
    rcases le_total t (τ+3) with near | far
    · exact up ⟨le_rfl,right.le⟩ ⟨b.le,near⟩ b
    · exact low.trans (tail t ⟨far,h.2⟩).1

  · have first : 9/5 < X τ 1 := by
      have empty := (waiting_at hτ hx).2
      have r := H.total (a := 0) (b := 600) (lo := 1900) (hi := 2200) (by decide)
        (t := τ) ⟨le_rfl,by linarith⟩ (by constructor <;> norm_num [tick])
      norm_num [tick,empty] at r
      linarith [r.1]
    have top (s : ℝ) (hs : s ∈ Icc τ 100) : X s 1 < 11/5 := by linarith [(range s hs).2]
    obtain ⟨a,ha,b,hb,A,B,gap⟩ := one_dip hx.run.right left right ht down up first low
      (fun s hs => (tail s hs).1) top
    have inside (s : ℝ) (hs : s ∈ Icc (τ+1/10) (τ+26/10)) : s ∈ Ioo a b := by
      have u : s ∈ Icc τ 100 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      have r := H.output (a := 100) (b := 2600) (lo := 1270) (hi := 1800) (by decide)
        u (by constructor <;> norm_num [tick] <;> linarith [hs.1,hs.2])
      norm_num [tick] at r
      exact (gap s u).mp (fun h => r.2.not_ge h.1)
    have order : τ+1/10 ≤ τ+26/10 := by linarith
    exact ⟨a,⟨ha.1,(inside _ (left_mem_Icc.mpr order)).1⟩,
      b,⟨(inside _ (right_mem_Icc.mpr order)).2,hb.2⟩,A,B,gap⟩

end SAIF
