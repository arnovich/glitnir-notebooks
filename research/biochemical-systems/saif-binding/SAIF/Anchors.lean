import SAIF.Delay
import SAIF.EndpointTests

/-! # From four checks to bounds for every switch time -/

namespace SAIF
open Set Tube Tube.Strip

def Above (τ L : ℝ) : Prop := ∀ X, LoadBounds τ L X →
  ∀ s ∈ Icc (0:ℝ) (9/10), 9/5 < X (τ+s) 1

def Below (τ L : ℝ) : Prop := ∀ X, LoadBounds τ L X →
  ∃ s ∈ Icc (0:ℝ) (9/10), X (τ+s) 1 < 9/5

theorem near_valley {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : L ∈ Icc (33/100:ℝ) (36/100)) (hX : LoadBounds τ L X) :
    ∃ c ∈ Ioo (τ+1/2) (τ+3/5), field L (X c) 1 = 0 ∧
      StrictAntiOn (fun t => X t 1) (Icc τ c) ∧
      StrictMonoOn (fun t => X t 1) (Icc c (τ+9/10)) := by
  have H := (near_record hτ hL hX).right.valley (n := 900) hτ hX
    (by norm_num [tick]) (by norm_num [tick]) (by decide) (by decide) (by decide)
  norm_num [tick] at H
  exact H

theorem floor_case {τ : ℝ} {q : Box} {n : ℕ} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : capacityUnit n ∈ Icc (33/100:ℝ) (36/100))
    (ok : (endpoint n false).claim q)
    (entry : ∀ X, LoadBounds τ (capacityUnit n) X → q.holds false (coord (X τ))) :
    Above τ (capacityUnit n) := by
  intro X hx s hs
  obtain ⟨c,hc,_,down,up⟩ := near_valley hτ hL hx
  have hit : c ∈ Icc τ (τ+9/10) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have row : Record [⟨500,600,.output,1800,1900⟩] τ (capacityUnit n) X :=
    ok (by linarith [hτ.1]) ⟨le_rfl, le_rfl⟩ hx.run.right (entry X hx)
  have mid := row.output (a := 500) (b := 600) (lo := 1800) (hi := 1900) (by decide)
    (t := c) ⟨hit.1,by linarith [hit.2,hτ.2]⟩
    (by constructor <;> norm_num [tick] <;> linarith [hc.1,hc.2])
  norm_num [tick] at mid
  apply mid.1.trans_le
  rcases le_total (τ+s) c with left | right
  · exact down.antitoneOn ⟨by linarith [hs.1],left⟩ ⟨hit.1,le_rfl⟩ left
  · exact up.monotoneOn ⟨le_rfl,hit.2⟩ ⟨right,by linarith [hs.2]⟩ right

theorem dip_case {τ : ℝ} {q : Box} {n : ℕ} (hτ : τ ∈ Icc (14:ℝ) 87)
    (ok : (endpoint n true).claim q)
    (entry : ∀ X, LoadBounds τ (capacityUnit n) X → q.holds false (coord (X τ))) :
    Below τ (capacityUnit n) := by
  intro X hx
  have row : Record [⟨565,565,.output,1700,1800⟩] τ (capacityUnit n) X :=
    ok (by linarith [hτ.1]) ⟨le_rfl, le_rfl⟩ hx.run.right (entry X hx)
  refine ⟨tick 565, by constructor <;> norm_num [tick], ?_⟩
  have H := row.output (a := 565) (b := 565) (lo := 1700) (hi := 1800) (by decide)
    (t := τ+tick 565) (by constructor <;> norm_num [tick]; linarith [hτ.2])
    (by simp)
  have above := H.2
  rw [show tick 1800 = 9/5 by norm_num [tick]] at above
  exact above


theorem early_safe : Above 14 (3467/10000) := by
  change Above 14 (capacityUnit 3467)
  exact floor_case (by constructor <;> norm_num) (by constructor <;> norm_num [capacityUnit])
    early_lower (fun _ hx => Sharp.at_fourteen (by constructor <;> norm_num) hx)

theorem early_failure : Below 14 (3468/10000) := by
  change Below 14 (capacityUnit 3468)
  exact dip_case (by constructor <;> norm_num) early_upper
    (fun _ hx => Sharp.at_fourteen (by constructor <;> norm_num) hx)

theorem late_safe : Above 87 (3435/10000) := by
  change Above 87 (capacityUnit 3435)
  exact floor_case (by constructor <;> norm_num) (by constructor <;> norm_num [capacityUnit])
    late_lower (fun _ hx => at_eighty_seven hx)

theorem late_failure : Below 87 (3436/10000) := by
  change Below 87 (capacityUnit 3436)
  exact dip_case (by constructor <;> norm_num) late_upper (fun _ hx => at_eighty_seven hx)

theorem safe_all {τ : ℝ} (hτ : τ ∈ Icc (14:ℝ) 87) : Above τ (3435/10000) := by
  rcases hτ.2.lt_or_eq with lt | eq
  · intro X hX s hs
    obtain ⟨Y,hY⟩ := load_exists 87 (3435/10000) (by constructor <;> norm_num) (by norm_num)
    exact (late_safe Y hY s hs).trans (earlier_higher hτ (by constructor <;> norm_num) lt
      (by constructor <;> norm_num) hX hY s hs)
  · rw [eq]
    exact late_safe

theorem failure_all {τ : ℝ} (hτ : τ ∈ Icc (14:ℝ) 87) : Below τ (3468/10000) := by
  rcases hτ.1.lt_or_eq with lt | eq
  · intro X hX
    obtain ⟨Y,hY⟩ := load_exists 14 (3468/10000) (by constructor <;> norm_num) (by norm_num)
    obtain ⟨s,hs,low⟩ := early_failure Y hY
    exact ⟨s,hs,(earlier_higher (by constructor <;> norm_num) hτ lt
      (by constructor <;> norm_num) hY hX s hs).trans low⟩
  · rw [← eq]
    exact early_failure

end SAIF
