import SAIF.Ranges
import SAIF.Waiting

/-! # Reading the bounds in the original coordinates and units -/

namespace SAIF.Tube.Strip
open Set

def Record (Q : List Window) (τ L : ℝ) (X : ℝ → State) : Prop :=
  ∀ t ∈ Icc τ 100, Meets Q (t-τ) (snapshot L (coord (X t)))

variable {τ L : ℝ} {X : ℝ → State}

theorem Record.left {P Q : List Window} (h : Record (P ++ Q) τ L X) : Record P τ L X :=
  fun t ht W hW => h t ht W (List.mem_append_left _ hW)

theorem Record.right {P Q : List Window} (h : Record (P ++ Q) τ L X) : Record Q τ L X :=
  fun t ht W hW => h t ht W (List.mem_append_right _ hW)

theorem Record.output {Q : List Window} {a b lo hi : ℕ} (h : Record Q τ L X)
    (present : (⟨a,b,.output,lo,hi⟩ : Window) ∈ Q) {t : ℝ} (ht : t ∈ Icc τ 100)
    (hs : t-τ ∈ Icc (tick a) (tick b)) : X t 1 ∈ Ioo (tick lo) (tick hi) :=
  by
    have H := h t ht ⟨a,b,.output,lo,hi⟩ present hs
    norm_num [read, snapshot, coord] at H
    exact H

theorem Record.total {Q : List Window} {a b lo hi : ℕ} (h : Record Q τ L X)
    (present : (⟨a,b,.total,lo,hi⟩ : Window) ∈ Q) {t : ℝ} (ht : t ∈ Icc τ 100)
    (hs : t-τ ∈ Icc (tick a) (tick b)) : X t 1 + X t 4 ∈ Ioo (tick lo) (tick hi) :=
  by
    have H := h t ht ⟨a,b,.total,lo,hi⟩ present hs
    norm_num [read, snapshot, coord] at H
    exact H

theorem as_field (p : State) (L : ℝ) :
    (snapshot L (coord p)).velocity = field L p 1 ∧
    (snapshot L (coord p)).curvature = acceleration L p := by
  constructor
  · rw [snapshot, ← rate_coord]
    rfl
  · simp only [snapshot, ← rate_coord, acceleration]
    rw [show 1+(L-coord p 4) = 1+L-coord p 4 by ring]
    rfl

theorem Record.rise {Q : List Window} {a b lo hi : ℕ} (h : Record Q τ L X)
    (present : (⟨a,b,.rising,lo,hi⟩ : Window) ∈ Q) {t : ℝ} (ht : t ∈ Icc τ 100)
    (hs : t-τ ∈ Icc (tick a) (tick b)) : field L (X t) 1 ∈ Ioo (tick lo) (tick hi) := by
  rw [← (as_field _ _).1]
  exact h t ht ⟨a,b,.rising,lo,hi⟩ present hs

theorem Record.bend {Q : List Window} {a b lo hi : ℕ} (h : Record Q τ L X)
    (present : (⟨a,b,.turning,lo,hi⟩ : Window) ∈ Q) {t : ℝ} (ht : t ∈ Icc τ 100)
    (hs : t-τ ∈ Icc (tick a) (tick b)) : acceleration L (X t) ∈ Ioo (tick lo) (tick hi) := by
  rw [← (as_field _ _).2]
  exact h t ht ⟨a,b,.turning,lo,hi⟩ present hs

/-- A common shape argument applies to two distinct capacity intervals. -/
theorem Record.valley {Q : List Window} {n : ℕ} (h : Record Q τ L X)
    (hτ : τ ∈ Icc (14:ℝ) 87) (hX : LoadBounds τ L X)
    (le : 3/5 < tick n) (top : tick n ≤ 13)
    (fall : (⟨0,500,.falling,0,10000⟩ : Window) ∈ Q)
    (bend : (⟨500,600,.turning,0,10000⟩ : Window) ∈ Q)
    (rise : (⟨600,n,.rising,0,10000⟩ : Window) ∈ Q) :
    ∃ c ∈ Ioo (τ+1/2) (τ+3/5), field L (X c) 1 = 0 ∧
      StrictAntiOn (fun t => X t 1) (Icc τ c) ∧
      StrictMonoOn (fun t => X t 1) (Icc c (τ+tick n)) := by
  have within : Icc τ (τ+tick n) ⊆ Icc τ 100 :=
    Icc_subset_Icc le_rfl (by linarith [hτ.2])
  apply turn hX.run.right le_rfl (by linarith [hτ.2]) (by linarith)
    (by linarith) (by linarith)
  · intro t ht
    have result : tick 0 < -(snapshot L (coord (X t))).velocity :=
      (h t (within ⟨ht.1, by linarith [ht.2]⟩) _ fall (by
        change t-τ ∈ Icc (tick 0) (tick 500)
        constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])).1
    rw [(as_field _ _).1] at result
    simpa [tick] using result
  · intro t ht
    have result : tick 0 < (snapshot L (coord (X t))).curvature :=
      (h t (within ⟨by linarith [ht.1], by linarith [ht.2]⟩) _ bend (by
        change t-τ ∈ Icc (tick 500) (tick 600)
        constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2])).1
    rw [(as_field _ _).2] at result
    simpa [tick] using result
  · intro t ht
    have result : tick 0 < (snapshot L (coord (X t))).velocity :=
      (h t (within ⟨by linarith [ht.1], ht.2⟩) _ rise (by
        change t-τ ∈ Icc (tick 600) (tick n)
        constructor
        · norm_num [tick]
          linarith [ht.1]
        · linarith [ht.2])).1
    rw [(as_field _ _).1] at result
    simpa [tick] using result

end SAIF.Tube.Strip
