import SAIF.Onset
import SAIF.Signals

/-! # The entire deficit can coincide with a rising total

When the capacity is just above the threshold, the free signal falls
below the band for one interval even as the sum of free and bound
keeps rising above its value at the switch. The sum is not required
to be monotone on the whole horizon.
-/

namespace SAIF
open Set Tube Tube.Strip

variable {τ L : ℝ} {X : ℝ → State}

theorem rising_total (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (33/100:ℝ) (36/100))
    (hx : LoadBounds τ L X) :
    StrictMonoOn (fun t => X t 1 + X t 4) (Icc (τ+3/10) (τ+9/10)) ∧
    ∀ t ∈ Icc (τ+3/10) (τ+9/10),
      X τ 1 + X τ 4 < X t 1 + X t 4 ∧
      1/100 < field L (X t) 1 + field L (X t) 4 := by
  let I := Icc (τ+3/10) (τ+9/10)
  have incl : I ⊆ Icc τ 100 := Icc_subset_Icc (by linarith) (by linarith [hτ.2])
  have H := (near_record hτ hL hx).right
  obtain ⟨before,empty⟩ := before_loading hτ hx
  have good (t : ℝ) (ht : t ∈ I) :
      X τ 1 + X τ 4 < X t 1 + X t 4 ∧
      1/100 < field L (X t) 1 + field L (X t) 4 := by
    have row : t-τ ∈ Icc (tick 300) (tick 900) := by
      constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2]
    have x : X t 0 ∈ Ioo (tick 1920) (tick 2000) :=
      H t (incl ht) ⟨300,900,.precursor,1920,2000⟩ (by decide) row
    have y := H.output (a := 300) (b := 900) (lo := 1760) (hi := 1850)
      (by decide) (incl ht) row
    have total := H.total (a := 300) (b := 900) (lo := 1930) (hi := 2100)
      (by decide) (incl ht) row
    norm_num [tick] at x y total
    rw [(binding_balance (X t) L).2]
    constructor <;> linarith only [x.1,y.2,total.1,total.2,before.2,empty]
  refine ⟨?_,good⟩
  have der (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => X s 1 + X s 4) (field L (X t) 1 + field L (X t) 4) I t := by
    have d := hasDerivWithinAt_pi.mp (hx.run.right t (incl ht))
    exact ((d 1).add (d 4)).mono incl
  exact strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun t => field L (X t) 1 + field L (X t) 4) (convex_Icc _ _)
    (fun t ht => (der t ht).continuousWithinAt)
    (fun t ht => (der t (interior_subset ht)).mono interior_subset)
    (fun t ht => lt_trans (by norm_num) (good t (interior_subset ht)).2)

/-- Both crossings are included when checking the total. -/
theorem hidden_interval (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc τ 100, X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5)) ∧
    ∃ a b, τ+3/10 < a ∧ a < b ∧ b < τ+9/10 ∧
      (∀ t ∈ Icc τ 100, X t 1 < 9/5 ↔ t ∈ Ioo a b) ∧
      StrictMonoOn (fun t => X t 1 + X t 4) (Icc a b) ∧
      ∀ t ∈ Icc a b, X τ 1 + X τ 4 < X t 1 + X t 4 := by
  obtain ⟨_,_,_,_,a,ha,b,hb,_,_,gap,_⟩ := onset hτ hL hx
  have n : L ∈ Icc (33/100:ℝ) (36/100) :=
    ⟨(boundary_range hτ).1.trans hL.1.le,hL.2⟩
  have range := rising_total hτ n hx
  have incl := Icc_subset_Icc ha.1.le hb.2.le
  refine ⟨(hidden_deficit hτ hL hx).1,a,b,ha.1,ha.2.trans hb.1,hb.2,?_,
    range.1.mono incl,fun t ht => (range.2 t (incl ht)).1⟩
  intro t ht
  rw [← gap t ht]
  constructor
  · exact fun lt h => lt.not_ge h.1
  · intro outside
    by_contra! lower
    have time : t ∈ Ioo a b := (gap t ht).mp outside
    have row := (near_record hτ n hx).right.output (a := 300) (b := 900)
      (lo := 1760) (hi := 1850) (by decide) ht
      (by constructor <;> norm_num [tick] <;> linarith [ha.1,hb.2,time.1,time.2])
    norm_num [tick] at row
    exact outside ⟨lower,by linarith [row.2]⟩

end SAIF
