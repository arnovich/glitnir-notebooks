import SAIF.Contact

/-! # A deficit that remains hidden in the total

For loads just above the critical value, locate the two crossings of
the lower edge in the first 0.9 units. The total stays in the band
throughout the loaded phase.
-/

namespace SAIF
open Set Tube Tube.Strip

def Deficit (τ u : ℝ) (X : ℝ → State) : Prop :=
  ∃ a ∈ Ioo (τ+1/4) u, ∃ b ∈ Ioo u (τ+9/10), X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
    ∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo a b

theorem hidden_deficit {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc τ 100, X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5)) ∧
    ∃ m ∈ Ioo (τ+1/2) (τ+3/5), field L (X m) 1 = 0 ∧
      (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
      X m 1 ∈ Ioo (178/100:ℝ) (9/5) ∧
      X m 1 + X m 4 ∈ Ioo (194/100:ℝ) 2 ∧ Deficit τ m X := by
  have n : L ∈ Icc (33/100:ℝ) (36/100) :=
    ⟨(boundary_range hτ).1.trans hL.1.le, hL.2⟩
  have small : L ∈ Icc (0:ℝ) (36/100) := ⟨by linarith [n.1],n.2⟩
  have reading := (near_record hτ n hx).right
  obtain ⟨top,initial,tail⟩ := small_window hτ L small X hx
  obtain ⟨m,hm,eq,down,up⟩ := near_valley hτ n hx
  have p : τ < m := by linarith [hm.1]
  have q : m < τ+9/10 := by linarith [hm.2]
  have endtime : τ+9/10 ≤ 100 := by linarith [hτ.2]
  have loc : m ∈ Icc τ 100 := ⟨p.le,q.le.trans endtime⟩
  have delay : m-τ ∈ Icc (tick 500) (tick 600) := by
    constructor <;> norm_num [tick] <;> linarith [hm.1,hm.2]
  have out := reading.output (a := 500) (b := 600) (lo := 1780) (hi := 1820) (by decide)
    loc delay
  have total := reading.total (a := 500) (b := 600) (lo := 1940) (hi := 2000) (by decide)
    loc delay
  norm_num [tick] at out total
  have least (t : ℝ) (ht : t ∈ Icc τ (τ+9/10)) (ne : t ≠ m) : X m 1 < X t 1 := by
    rcases lt_or_gt_of_ne ne with a | b
    · exact down ⟨ht.1,a.le⟩ ⟨p.le,le_rfl⟩ a
    · exact up ⟨le_rfl,q.le⟩ ⟨b.le,ht.2⟩ b
  obtain ⟨t,ht,below⟩ := ((boundary_spec hτ).2 L small.1 X hx).2.2 hL.1
  have low : X m 1 < 9/5 := by
    by_cases same : t = m
    · exact same ▸ below
    · exact (least t ht same).trans below
  have upper (s : ℝ) (hs : s ∈ Icc τ 100) : X s 1 < 11/5 := by
    rcases le_total s (τ+9/10) with a | b
    · simpa only [add_sub_cancel] using top (s-τ) ⟨by linarith [hs.1],by linarith⟩
    · exact (tail s ⟨b,hs.2⟩).2
  have first : 9/5 < X τ 1 := by
    simpa only [add_zero] using initial 0 ⟨le_rfl,by norm_num⟩
  obtain ⟨a,ha,b,hb,A,B,gap⟩ := one_dip hx.run.right p q endtime down up first low
    (fun s hs => (tail s hs).1) upper
  refine ⟨total_small hτ small hx,m,hm,eq,?_,⟨by linarith [out.1],low⟩,⟨by linarith [total.1],total.2⟩,a,⟨?_,ha.2⟩,b,hb,A,B,gap⟩
  · intro s hs ne
    rcases le_total s (τ+9/10) with left | right
    · exact least s ⟨hs.1,left⟩ ne
    · exact low.trans (tail s ⟨right,hs.2⟩).1
  · by_contra! h
    have H := initial (a-τ) ⟨by linarith [ha.1],by linarith⟩
    rw [add_sub_cancel,A] at H
    exact (lt_irrefl _ H)

end SAIF
