import SAIF.DecayStart
import SAIF.SharpPath

/-! # Entering the cone of decreasing rates

To estimate the rates at time 14, subtract the rate at a nearby centre and
use the exact secant of the vector field. Multiply by the frame and its
inverse before taking absolute values. This retains the cancellation in
the rapidly varying fourth coordinate. A separate stationary box bounds
the concentrations for the entire rest of the unloaded phase.
-/

namespace SAIF
open Set Tube Tube.Sharp

namespace Tube.Sharp

private def point (q : Box) : Row Jet := fun i => Jet.const (q.center i).cut
private def region (q : Box) : Row Ball := extent false (point q) q.radius q.radius

private theorem covers {q : Box} {v : State} (h : q.holds false v) (i : Fin 5) :
    (region q i).Has (v i) := by
  refine has_extent (p := mids q.center) (s := 0) ?_ ?_ ?_ i
  · exact ⟨le_rfl, zero_le_one⟩
  · exact fun j => Jet.fits_const _ (q.center j).cut_has
  · simpa only [affine, zero_mul, add_zero, Box.holds, inside, mids] using h

/-- The velocity of the centre itself, with no error from varying states. -/
private def centerRate (q : Box) : Row Ball :=
  defect (milli 0) (milli 1000) (point q) (fun _ => Jet.const (milli 0))

private theorem centerRate_has {q : Box} (ok : (denom (point q)).pos = true)
    (j : Fin 5) : (centerRate q j).Has (rate 0 (mids q.center) j) := by
  have hp (i : Fin 5) : Jet.Fits 0 (point q i) (mids q.center i) :=
    Jet.fits_const _ (q.center i).cut_has
  have hz (i : Fin 5) : Jet.Fits 0 (Jet.const (milli 0)) ((0 : State) i) :=
    Jet.fits_const _ (by norm_num [milli, Ball.Has, Ball.mid, Ball.rad])
  have hr := has_defect (L := milli 0) (h := milli 1000)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hp hz ok j
  simpa only [centerRate, show (milli 0).mid = 0 by norm_num [mid_milli],
    show (milli 1000).mid = 1 by norm_num [mid_milli], one_mul, Pi.zero_apply, sub_zero] using hr

private def reversedRate (q : Box) (i : Fin 5) : Ball :=
  let u := frame false i
  let row := secRange (milli 0) (point q) (region q) u
  Ball.neg (dot (along row (back false)) (fun j => symmetric (q.radius j)) + dot u (centerRate q))

private theorem reversedRate_has {q : Box} {v : State} (h : q.holds false v)
    (a : (denom (point q)).pos = true) (b : (totalZ (region q)).pos = true)
    (i : Fin 5) : (reversedRate q i).Has (-dot (realFrame false i) (rate 0 v)) := by
  have hp (j : Fin 5) : (point q j).range.Has (mids q.center j) :=
    (Jet.fits_const 0 (q.center j).cut_has).range ⟨le_rfl, zero_le_one⟩
  have hv := covers h
  have hj := has_secRange (L := milli 0) hp hv (has_frame false i) a b
  rw [show (milli 0).mid = 0 by norm_num [mid_milli]] at hj
  have spread := has_dot (has_along hj (has_back false)) (fun j => has_symmetric (h j))
  rw [dot_along, unmix, ← secant 0 v (mids q.center) (realFrame false i)
    ((has_totalZ hv).pos b) ((has_denom hp).pos a), dot_sub] at spread
  have sum := spread.add (has_dot (has_frame false i) (centerRate_has a))
  rw [sub_add_cancel] at sum
  exact sum.neg

private def part (n : ℕ) : Ball := ⟨Nat.mul n 10000000000, 0, 0⟩

private theorem part_mid (n : ℕ) : (part n).mid = (n : ℝ) / 100000000 := by
  change (((n * 10000000000 : ℕ) : ℝ) - (0 : ℕ)) / scale = _
  norm_num [scale]
  ring

private theorem named_rates {p : State} (empty : p 4 = 0) :
    (fun i => -dot (realFrame false i) (rate 0 (coord p))) =
      ![decayD p, decayV p, decayU p, decayW p, 0] := by
  have rows : frame false =
      ![![part 0, part 0, part 100000000, part 0, part 0],
        ![part 0, part 100000000, -part 43000000, part 0, part 100000000],
        ![part 100000000, part 21920000, -part 33240000, -part 40000000, part 20000000],
        ![part 0, -part 4800000, part 3600000, part 100000000, part 0],
        ![part 0, part 0, part 0, part 0, part 100000000]] := rfl
  funext i
  fin_cases i <;>
    norm_num [dot, realFrame, rows, mid_minus, part_mid, rate, coord, empty, control,
      decayU, decayW, decayV, decayD] <;> ring

private theorem entry_rates {p : State} (h : entry.holds false (coord p)) (empty : p 4 = 0) :
    0.00164 < decayD p ∧ |decayV p| < 0.00002 ∧ |decayU p| < 0.000004 ∧
      |decayW p| < 0.000002 := by
  have rates := reversedRate_has h (by decide +kernel) (by decide +kernel)
  change ∀ i, (reversedRate entry i).Has
    ((fun j => -dot (realFrame false j) (rate 0 (coord p))) i) at rates
  rw [named_rates empty] at rates
  have d : (⟨1640000000000000,0,0⟩ : Ball).Has 0.00164 := by
    norm_num [Ball.scaled_has, scale]
  have v : (⟨20000000000000,0,0⟩ : Ball).Has 0.00002 := by
    norm_num [Ball.scaled_has, scale]
  have u : (⟨4000000000000,0,0⟩ : Ball).Has 0.000004 := by
    norm_num [Ball.scaled_has, scale]
  have w : (⟨2000000000000,0,0⟩ : Ball).Has 0.000002 := by
    norm_num [Ball.scaled_has, scale]
  exact ⟨sub_pos.mp (((rates 0).sub d).pos (by decide +kernel)),
    (rates 1).mag.trans_lt (sub_pos.mp ((v.sub (has_mid (reversedRate entry 1).mag)).pos
      (by decide +kernel))),
    (rates 2).mag.trans_lt (sub_pos.mp ((u.sub (has_mid (reversedRate entry 2).mag)).pos
      (by decide +kernel))),
    (rates 3).mag.trans_lt (sub_pos.mp ((w.sub (has_mid (reversedRate entry 3).mag)).pos
      (by decide +kernel)))⟩

private def resting : Box :=
  ⟨![part 192683390, part 192719030, part 245459110, part 9436980, part 0],
    ![part 230000, part 15000, part 7000, part 400, ⟨1000000000, 0, 0⟩]⟩

private theorem invariant :
    test false (load false) (milli 100000) (milli 1920) (milli 1930)
      (arcs (load false) (milli 100000) false resting.center resting.center)
      resting.radius resting.radius = true := by
  decide +kernel

private theorem reaches :
    joins false false entry.center entry.radius resting.center resting.radius = true := by
  decide +kernel

private theorem resting_bounds {p : State} (h : resting.holds false (coord p)) :
    p 2 - p 3 ∈ Icc (2.452 : ℝ) 2.458 ∧ p 3 ∈ Icc (0.0943 : ℝ) 0.0945 := by
  have lo : (part 245200000).Has 2.452 := by norm_num [Ball.scaled_has, part, scale]
  have hi : (part 245800000).Has 2.458 := by norm_num [Ball.scaled_has, part, scale]
  have a : (part 9430000).Has 0.0943 := by norm_num [Ball.scaled_has, part, scale]
  have b : (part 9450000).Has 0.0945 := by norm_num [Ball.scaled_has, part, scale]
  exact ⟨⟨(sub_pos.mp (((covers h 2).sub lo).pos (by decide +kernel))).le,
     (sub_pos.mp ((hi.sub (covers h 2)).pos (by decide +kernel))).le⟩,
    (sub_pos.mp (((covers h 3).sub a).pos (by decide +kernel))).le,
    (sub_pos.mp ((b.sub (covers h 3)).pos (by decide +kernel))).le⟩

end Tube.Sharp

private theorem occupancy_zero {τ L : ℝ} {X : ℝ → State} (hX : LoadBounds τ L X)
    {t : ℝ} (ht : t ∈ Icc 14 τ) : X t 4 = 0 := by
  have bound := hX.before t ⟨by linarith [ht.1], ht.2⟩ 4
  exact le_antisymm bound.2 bound.1

/-- Strict rate estimates at the starting time of the cone argument. -/
theorem decay_start_rates {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) :
    0.00164 < decayD (X 14) ∧ |decayV (X 14)| < 0.00002 ∧
    |decayU (X 14)| < 0.000004 ∧ |decayW (X 14)| < 0.000002 :=
  entry_rates (at_fourteen hτ hX) (occupancy_zero hX ⟨le_rfl, hτ.1⟩)

theorem decay_start {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) : DecayCone (X 14) := by
  obtain ⟨d,v,u,w⟩ := decay_start_rates hτ hX
  have v₂ := pow_le_pow_left₀ (abs_nonneg _) v.le 2
  have u₂ := pow_le_pow_left₀ (abs_nonneg _) u.le 2
  have d₂ := pow_le_pow_left₀ (by norm_num) d.le 2
  rw [sq_abs] at v₂ u₂
  exact ⟨by linarith, by linarith [d₂, v₂, u₂], by linarith⟩

/-- A fixed box valid for every real time from 14 up to the load. -/
theorem sharp_waiting {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) :
    ∀ t ∈ Icc 14 τ, X t 4 = 0 ∧ X t 2 - X t 3 ∈ Icc (2.452 : ℝ) 2.458 ∧
      X t 3 ∈ Icc (0.0943 : ℝ) 0.0945 := by
  have start := joins_sound reaches (at_fourteen hτ hX)
  have stay := hold (q := resting) invariant hX.run.left (by norm_num : (0 : ℝ) ≤ 14)
    (by linarith [hτ.2]) start
  exact fun t ht => ⟨occupancy_zero hX ht, resting_bounds (stay t ht).2⟩

theorem decay_region {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) :
    ∀ t ∈ Icc 14 τ, X t 4 = 0 ∧ X t 2 - X t 3 ∈ Icc (2.447 : ℝ) 2.458 ∧
      X t 3 ∈ Icc (0.0942 : ℝ) 0.0946 := by
  intro t ht
  obtain ⟨empty, d, z⟩ := sharp_waiting hτ hX t ht
  exact ⟨empty, Icc_subset_Icc (by norm_num) le_rfl d,
    Icc_subset_Icc (by norm_num) (by norm_num) z⟩

end SAIF
