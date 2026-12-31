import SAIF.LoadedWindow
import SAIF.Signals

/-! # A closer look at capacity two

The capacity interval from 1.9 to 2.1 gives one excursion and a
unique minimum. We apply the sharper bounds at capacity two to
that same trajectory. This links recovery, free loss and total
output without having to identify solutions from separate models.
-/

namespace SAIF
open Set Tube

variable {τ : ℝ} {X : ℝ → State}

/-- Three short windows suffice to sharpen the minimum and return time. -/
theorem fixed_windows (hτ : τ ∈ Icc (14:ℝ) 87) (hx : LoadBounds τ 2 X) :
    (∀ t ∈ Icc (τ+1/2) (τ+3/5), X t 1 ∈ Ioo (13/10:ℝ) (33/25)) ∧
    (∀ t ∈ Icc (τ+3/5) (τ+27/10), X t 1 < 9/5) ∧
    ∀ t ∈ Icc (τ+29/10) (τ+3), 9/5 < X t 1 := by
  have right := hτ.2
  have arrive := joins_sound joinAtSwitch (waiting_at hτ hx).1
  obtain ⟨_, b01⟩ := arrival_to_l01.times (l := τ) (r := τ + 1/10) hx.run.right
    le_rfl (by linarith) rfl arrive
  obtain ⟨_, b05⟩ := l01_to_l05.times (l := τ + 1/10) (r := τ + 1/2) hx.run.right
    (by linarith) (by linarith) (by ring) b01
  obtain ⟨dip, b06⟩ := l05_to_l06.times (l := τ + 1/2) (r := τ + 3/5) hx.run.right
    (by linarith) (by linarith) (by ring) b05
  obtain ⟨back, b27⟩ := rising_back.times (l := τ + 3/5) (r := τ + 27/10) hx.run.right
    (by linarith) (by linarith) (by ring) b06
  obtain ⟨_, b29⟩ := l27_to_l29.times (l := τ + 27/10) (r := τ + 29/10) hx.run.right
    (by linarith) (by linarith) (by ring) b27
  obtain ⟨track, _⟩ := l29_to_l3.times (l := τ + 29/10) (r := τ + 3) hx.run.right
    (by linarith) (by linarith) (by ring) b29
  exact ⟨fun t ht => (dip t ht).1,fun t ht => (back t ht).1.2,fun t ht => (track t ht).1.1⟩

/-- Times from which the free output remains in band through time 100. -/
def stays (τ : ℝ) (X : ℝ → State) : Set ℝ :=
  {t | t ∈ Icc τ 100 ∧ ∀ s ∈ Icc t 100, X s 1 ∈ Icc (9/5:ℝ) (11/5)}

/-- Both fractional changes refer to the same switch value and
the same time of minimum free output. -/
theorem trough_at_two (hτ : τ ∈ Icc (14:ℝ) 87) (hx : LoadBounds τ 2 X) :
    ∃ m ∈ Ioo (τ+1/2) (τ+3/5), (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
      X m 1 ∈ Ioo (13/10:ℝ) (33/25) ∧
      X m 1 + X m 4 ∈ Ioo (205/100:ℝ) (11/5) ∧
      (X τ 1 - X m 1) / X τ 1 ∈ Ioo (5/16:ℝ) (1/3) ∧
      6/100 * (X τ 1 + X τ 4) < X m 1 + X m 4 - (X τ 1 + X τ 4) := by
  obtain ⟨⟨lo,hi⟩,empty⟩ := before_loading hτ hx
  obtain ⟨_,_,_,_,⟨m,hm,_,least,_,total⟩,_⟩ := five_percent hτ (by norm_num) hx
  have value := (fixed_windows hτ hx).1 m (Ioo_subset_Icc_self hm)
  have pos : 0 < X τ 1 := by linarith only [lo]
  refine ⟨m,hm,least,value,total,⟨(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩,?_⟩
  · linarith only [lo,value.2]
  · linarith only [hi,value.1]
  · linarith only [hi,total.1,empty]

/-- At the lasting return the output is exactly 1.8. The open interval
before that return is the only time out of band in the loaded phase. -/
theorem return_at_two (hτ : τ ∈ Icc (14:ℝ) 87) (hx : LoadBounds τ 2 X) :
    ∃ d ∈ Ioo τ (τ+1/10), ∃ r ∈ Ioo (τ+27/10) (τ+29/10),
      r-d ∈ Ioo (13/5:ℝ) (29/10) ∧ X d 1 = 9/5 ∧ X r 1 = 9/5 ∧
      IsLeast (stays τ X) r ∧
      ∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo d r := by
  obtain ⟨_,back,track⟩ := fixed_windows hτ hx
  obtain ⟨_,_,_,_,_,d,hd,r,hr,A,B,gap⟩ := five_percent hτ (by norm_num) hx
  have low : τ + 27/10 < r := by
    by_contra! h
    exact (back r ⟨by linarith [hr.1],h⟩).ne B
  have high : r < τ + 29/10 := by
    by_contra! h
    exact (track r ⟨h,hr.2.le⟩).ne B.symm
  have limits : r ∈ Icc τ 100 := ⟨by linarith, by linarith [hτ.2]⟩
  refine ⟨d,hd,r,⟨low,high⟩,⟨by linarith [hd.2],by linarith [hd.1]⟩,
    A,B,⟨⟨limits,?_⟩,?_⟩,gap⟩
  · intro s hs
    by_contra outside
    exact hs.1.not_gt ((gap s ⟨limits.1.trans hs.1,hs.2⟩).mp outside).2
  · intro t ht
    by_contra! before
    let s := (max d t + r) / 2
    have lt : max d t < r := max_lt (by linarith [hd.2]) before
    have left : max d t < s := by unfold s; linarith
    have right : s < r := by unfold s; linarith
    have ds := lt_of_le_of_lt (le_max_left d t) left
    have ts := lt_of_le_of_lt (le_max_right d t) left
    have top := right.le.trans limits.2
    exact (gap s ⟨hd.1.le.trans ds.le,top⟩).mpr ⟨ds,right⟩ (ht.2 s ⟨ts.le,top⟩)

end SAIF
