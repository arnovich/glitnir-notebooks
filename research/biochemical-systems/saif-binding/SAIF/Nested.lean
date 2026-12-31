import SAIF.Onset

/-! # How the out-of-band interval changes

For a fixed switch time a larger capacity moves both crossings
outwards. A later switch at equal capacity does the same if we use
elapsed times. Both changes may happen together. This order concerns
the excursions, not the entire trajectories.
-/

namespace SAIF
open Set

variable {τ σ L M : ℝ} {X Y : ℝ → State}

def Crossings (τ a b : ℝ) (X : ℝ → State) : Prop :=
  τ+3/10 < a ∧ a < b ∧ b < τ+9/10 ∧ X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
  ∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo a b

private theorem crossings (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) (hx : LoadBounds τ L X) :
    ∃ a b, Crossings τ a b X := by
  obtain ⟨_,_,_,_,a,ha,b,hb,A,B,gap,_⟩ := onset hτ hL hx
  exact ⟨a,b,ha.1,ha.2.trans hb.1,hb.2,A,B,gap⟩

private theorem capacity_order (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L)
    (hM : M ≤ 36/100) (lt : L < M) (hx : LoadBounds τ L X) (hy : LoadBounds τ M Y)
    {s : ℝ} (hs : s ∈ Icc (3/10:ℝ) (9/10)) : Y (τ+s) 1 < X (τ+s) 1 := by
  have cmp := (early_order hτ L M hL lt hM X Y hx hy s ⟨by linarith [hs.1],hs.2⟩).1
  have pos := mul_pos (show 0 < 36/100 - 38/100*s by linarith [hs.2])
    (show 0 < s by linarith [hs.1])
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by linarith only [pos]) (sub_pos.mpr lt)) cmp)

theorem combined_order (hτ : τ ∈ Icc (14:ℝ) 87) (hσ : σ ∈ Icc (14:ℝ) 87)
    (time : τ ≤ σ) (hL : 0 ≤ L) (size : L ≤ M) (hM : M ≤ 36/100)
    (strict : τ < σ ∨ L < M) (hx : LoadBounds τ L X) (hy : LoadBounds σ M Y)
    {s : ℝ} (hs : s ∈ Icc (3/10:ℝ) (9/10)) : Y (σ+s) 1 < X (τ+s) 1 := by
  have t : s ∈ Icc (0:ℝ) (9/10) := ⟨by linarith [hs.1],hs.2⟩
  rcases time.lt_or_eq with later | same
  · rcases size.lt_or_eq with larger | equal
    · obtain ⟨Z,hz⟩ := load_exists σ L hσ hL
      exact (capacity_order hσ hL hM larger hz hy hs).trans
        (earlier_higher hτ hσ later ⟨hL,size.trans hM⟩ hx hz s t)
    · subst M
      exact earlier_higher hτ hσ later ⟨hL,hM⟩ hx hy s t
  · subst σ
    exact capacity_order hτ hL hM (strict.resolve_left (lt_irrefl τ)) hx hy hs

theorem nested_deficits (hτ : τ ∈ Icc (14:ℝ) 87) (hσ : σ ∈ Icc (14:ℝ) 87)
    (time : τ ≤ σ) (hL : boundary τ < L) (size : L ≤ M) (hM : M ≤ 36/100)
    (strict : τ < σ ∨ L < M) (hx : LoadBounds τ L X) (hy : LoadBounds σ M Y) :
    ∃ a b u v, Crossings τ a b X ∧ Crossings σ u v Y ∧
      u-σ < a-τ ∧ b-τ < v-σ ∧ b-a < v-u := by
  have high := (boundary_decreases.antitoneOn hτ hσ time).trans_lt (hL.trans_le size)
  obtain ⟨a,b,first⟩ := crossings hτ ⟨hL,size.trans hM⟩ hx
  obtain ⟨u,v,second⟩ := crossings hσ ⟨high,hM⟩ hy
  obtain ⟨left,ab,right,A,B,gap⟩ := first
  have pos : 0 ≤ L := by linarith [(boundary_range hτ).1]
  have inside (t : ℝ) (ht : t ∈ Icc a b) (eq : X t 1 = 9/5) : σ+(t-τ) ∈ Ioo u v := by
    have H := combined_order hτ hσ time pos size hM strict hx hy (s := t-τ)
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [add_sub_cancel,eq] at H
    exact (second.2.2.2.2.2 _ ⟨by linarith [ht.1],by linarith [hσ.2,ht.2]⟩).mp
      (fun h => H.not_ge h.1)
  have x := (inside a ⟨le_rfl,ab.le⟩ A).1
  have y := (inside b ⟨ab.le,le_rfl⟩ B).2
  exact ⟨a,b,u,v,⟨left,ab,right,A,B,gap⟩,second,
    by linarith,by linarith,by linarith⟩

end SAIF
