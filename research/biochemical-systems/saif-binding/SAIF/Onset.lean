import SAIF.Chronology
import SAIF.Flanks
import SAIF.Risk

/-! # The onset of a transient deficit

The depth is comparable to the capacity increment. The time outside the
band is comparable to its square root. These are two-sided bounds for
finite increments, with no limiting or differentiability assumption on
the critical capacity itself.
-/

namespace SAIF
open Set Tube Tube.Strip

variable {τ L m : ℝ} {X : ℝ → State}

private theorem depth (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) (hx : LoadBounds τ L X)
    (hm : m ∈ Ioo (τ+1/2) (τ+3/5)) (least : ∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) :
    28/100*(L-boundary τ) ≤ 9/5-X m 1 ∧ 9/5-X m 1 ≤ 42/100*(L-boundary τ) := by
  have pos : 0 ≤ boundary τ := by linarith [(boundary_range hτ).1]
  obtain ⟨Y,hy⟩ := load_exists τ (boundary τ) hτ pos
  obtain ⟨n,hn,_,touch,_⟩ := boundary_touch hτ hy
  have cmp := short_order hτ pos hL.1 hL.2 hy hx
  constructor
  · have loss := (cmp (n-τ) ⟨by linarith [hn.1],by linarith [hn.2]⟩).1
    have low : X m 1 ≤ X n 1 := by
      by_cases e : n = m
      · rw [e]
      exact (least n ⟨by linarith [hn.1],by linarith [hτ.2,hn.2]⟩ e).le
    rw [add_sub_cancel, touch] at loss
    linarith only [loss,low]
  · have at_m := ((safe_iff hτ pos hy).mpr le_rfl m
      ⟨by linarith [hm.1],by linarith [hτ.2,hm.2]⟩).1
    have loss := (cmp (m-τ) ⟨by linarith [hm.1],by linarith [hm.2]⟩).2
    rw [add_sub_cancel] at loss
    linarith only [at_m,loss]

/-- The depth is measured from the lower band edge of 1.8. The open
interval (a,b) accounts for all time out of band after loading. -/
def Onset (τ L : ℝ) (X : ℝ → State) : Prop :=
  ∃ m ∈ Ioo (τ+52/100) (τ+595/1000), (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
    (28/100*(L-boundary τ) ≤ 9/5-X m 1 ∧ 9/5-X m 1 ≤ 42/100*(L-boundary τ)) ∧
    ∃ a ∈ Ioo (τ+3/10) m, ∃ b ∈ Ioo m (τ+9/10), X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
      (∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo a b) ∧
      (43/4*(9/5-X m 1) ≤ (b-a)^2 ∧ (b-a)^2 ≤ 56*(9/5-X m 1)) ∧
      (3*(L-boundary τ) ≤ (b-a)^2 ∧ (b-a)^2 ≤ 24*(L-boundary τ))

theorem onset (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Ioc (boundary τ) (36/100)) (hx : LoadBounds τ L X) : Onset τ L X := by
  obtain ⟨_,m,hm,eq,least,_,_,a,ha,b,hb,A,B,gap⟩ := hidden_deficit hτ hL hx
  have dep := depth hτ hL hx hm least
  have near : L ∈ Icc (33/100:ℝ) (36/100) :=
    ⟨(boundary_range hτ).1.trans hL.1.le,hL.2⟩
  obtain ⟨where_m,left_side,right_side⟩ := around_turn hx.run.right (by linarith [hτ.2]) hm eq
    (shape_bands hτ near hx)
  have after : τ+3/10 < a := by
    by_contra! h
    have H := away_from_edge hτ near hx
    rcases h.lt_or_eq with lt | same
    · exact (gap (τ+3/10) ⟨by linarith,by linarith [hτ.2]⟩).mpr ⟨lt,by linarith [hm.1,hb.1]⟩
        ⟨H.le,by linarith [(small_early hτ ⟨by linarith [near.1],near.2⟩ hx (3/10)
          (by norm_num)).1.2]⟩
    rw [same] at A
    exact (H.ne A.symm)
  have left := left_side a ⟨after.le,ha.2.le⟩
  have right := right_side b ⟨hb.1.le,hb.2.le⟩
  rw [A] at left
  rw [B] at right
  have width := crossing_duration ha.2 hb.1 left right
  refine ⟨m,where_m,least,dep,a,⟨after,ha.2⟩,b,hb,A,B,gap,width,?_⟩
  constructor <;> linarith only [dep.1,dep.2,width.1,width.2,hL.1]

end SAIF
