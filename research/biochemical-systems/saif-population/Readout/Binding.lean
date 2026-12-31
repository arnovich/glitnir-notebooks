import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SAIF.Invariant

/-! # What total trajectories imply about free material

For either history, c is occupied material, q = y+c is the total, and L
is total site capacity. The on-rate is k and combined loss rate is μ.
Only a scalar binding equation is needed here. The other rates can be
different in the two histories.
-/

namespace Readout
open Set Real

/-- A common upper bound for both signs of the occupancy error. -/
private theorem relax {a b B D r : ℝ} {f d p u : ℝ → ℝ}
    (hD : 0 ≤ D) (hr : 0 ≤ r) (start : f a ≤ B + D)
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, d t = u t - p t * f t)
    (decay : ∀ t ∈ Icc a b, r ≤ p t)
    (forcing : ∀ t ∈ Icc a b, u t ≤ p t * B) :
    ∀ t ∈ Icc a b, f t ≤ B + D * exp (-r * (t-a)) := by
  let g (t : ℝ) := D * exp (-r * (t-a))
  have dg (t : ℝ) : HasDerivWithinAt g (-r * g t) (Icc a b) t := by
    have H := ((((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul (-r)).exp).const_mul D
    rw [show -r * g t = D * (exp (-r * (t-a)) * (-r * 1)) by unfold g; ring]
    exact H
  have cmp : ∀ t ∈ Icc a b, f t - g t ≤ B := by
    refine SAIF.ceiling (f := fun t => f t - g t) (d := fun t => d t - -r * g t)
      (by simp [g]; linarith) (fun t ht => (diff t ht).sub (dg t)) ?_
    intro t ht ex
    have pos : 0 ≤ g t := mul_nonneg hD (exp_pos _).le
    have hp := decay t ht
    have h₁ := mul_le_mul_of_nonneg_left ex.le (hr.trans hp)
    have h₂ := mul_le_mul_of_nonneg_right hp pos
    linarith [rate t ht, forcing t ht]
  intro t ht
  exact sub_le_iff_le_add.mp (cmp t ht)

/-- One deterministic binding history on a closed interval. Occupied
material cannot exceed available sites or total material. -/
structure Binding (k μ a b : ℝ) (q c L : ℝ → ℝ) : Prop where
  free : ∀ t ∈ Icc a b, c t ≤ q t
  vacant : ∀ t ∈ Icc a b, c t ≤ L t
  nonneg : ∀ t ∈ Icc a b, 0 ≤ c t
  diff : ∀ t ∈ Icc a b,
    HasDerivWithinAt c (k * ((q t - c t) * (L t - c t)) - μ * c t) (Icc a b) t

/-- The factor on the error also controls the sensitivity to totals.
The weight v is the vacant capacity in the first history and y is free
material in the second. B can be any uniform bound on the weighted
forcing divided by the decay rate, with the comparison written without
division to include zero rates. -/
theorem occupancy_error {k μ a b B D r : ℝ} {q c L Q C M : ℝ → ℝ}
    (h : Binding k μ a b q c L) (ref : Binding k μ a b Q C M)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (initial : |c a - C a| ≤ B + D)
    (decay : ∀ t ∈ Icc a b, r ≤ μ + k * ((L t - c t) + (Q t - C t)))
    (forcing : ∀ t ∈ Icc a b,
      |k * ((L t - c t) * (q t - Q t) + (Q t - C t) * (L t - M t))| ≤
        (μ + k * ((L t - c t) + (Q t - C t))) * B) :
    ∀ t ∈ Icc a b, |c t - C t| ≤ B + D * exp (-r * (t-a)) := by
  let p (t : ℝ) := μ + k * ((L t - c t) + (Q t - C t))
  let u (t : ℝ) := k * ((L t - c t) * (q t - Q t) + (Q t - C t) * (L t - M t))
  have diff (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => c s - C s) (u t - p t * (c t - C t)) (Icc a b) t := by
    rw [show u t - p t * (c t - C t) = (k * ((q t - c t) * (L t - c t)) - μ * c t) -
      (k * ((Q t - C t) * (M t - C t)) - μ * C t) by unfold u p; ring]
    exact (h.diff t ht).sub (ref.diff t ht)
  have plus := relax (f := fun s => c s - C s) (p := p) (u := u) hD hr
    (abs_le.mp initial).2 diff (fun _ _ => rfl) decay
    (fun s hs => (abs_le.mp (forcing s hs)).2)
  have minus := relax (f := fun s => -(c s - C s)) (p := p) (u := fun s => -u s)
    (d := fun t => -(u t - p t * (c t - C t))) (B := B) hD hr
    (by linarith [(abs_le.mp initial).1]) (fun t ht => (diff t ht).neg)
    (fun _ _ => by ring) decay (fun s hs => neg_le.mp (abs_le.mp (forcing s hs)).1)
  exact fun t ht => abs_le.mpr ⟨neg_le.mp (minus t ht), plus t ht⟩

/-- For nonnegative rates, one tolerance E covering both the total and
capacity discrepancies is enough. An excess D in the initial occupancy
mismatch decays at least at the combined loss rate. -/
theorem free_error {k μ a b E D : ℝ} {q c L Q C M : ℝ → ℝ}
    (h : Binding k μ a b q c L) (ref : Binding k μ a b Q C M)
    (hk : 0 ≤ k) (hm : 0 ≤ μ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (initial : |c a - C a| ≤ E + D)
    (totals : ∀ t ∈ Icc a b, |q t - Q t| ≤ E)
    (sites : ∀ t ∈ Icc a b, |L t - M t| ≤ E) :
    ∀ t ∈ Icc a b, |(q t - c t) - (Q t - C t)| ≤ |q t - Q t| + E + D * exp (-μ * (t-a)) := by
  have cmp := occupancy_error h ref hD hm initial
    (fun t ht => le_add_of_nonneg_right (mul_nonneg hk
      (add_nonneg (sub_nonneg.mpr (h.vacant t ht)) (sub_nonneg.mpr (ref.free t ht))))) (by
        intro t ht
        have v := sub_nonneg.mpr (h.vacant t ht)
        have y := sub_nonneg.mpr (ref.free t ht)
        rw [abs_mul, abs_of_nonneg hk]
        refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hk) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg v, abs_of_nonneg y]
        have hv := mul_le_mul_of_nonneg_left (totals t ht) v
        have hy := mul_le_mul_of_nonneg_left (sites t ht) y
        linarith only [mul_nonneg hm hE, mul_le_mul_of_nonneg_left (add_le_add hv hy) hk])
  intro t ht
  rw [show (q t - c t) - (Q t - C t) = q t - Q t - (c t - C t) by ring, add_assoc]
  exact (abs_sub _ _).trans (add_le_add le_rfl (cmp t ht))

/-- The equilibrium reference is for binding alone, with free level 2
and capacity 2. It need not be an equilibrium of any feedback circuit. -/
theorem target_binding (a b : ℝ) :
    Binding 1 (6/5) a b (fun _ => 13/4) (fun _ => 5/4) (fun _ => 2) := by
  refine ⟨fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, ?_⟩
  intro t _
  norm_num
  exact hasDerivWithinAt_const t _ _

/-- A load-aware test around free level 2. The two scalar inequalities
check the ends of the interval [0,V] of possible vacant capacities. -/
theorem target_error {a b ε ℓ V B D r : ℝ} {q c L : ℝ → ℝ}
    (h : Binding 1 (6/5) a b q c L)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (initial : |c a - 5/4| ≤ B + D)
    (totals : ∀ t ∈ Icc a b, |q t - 13/4| ≤ ε)
    (sites : ∀ t ∈ Icc a b, |L t - 2| ≤ ℓ)
    (vacancy : ∀ t ∈ Icc a b, r ≤ 16/5 + (L t - c t) ∧ L t - c t ≤ V)
    (left : 2*ℓ ≤ 16/5*B) (right : V*ε + 2*ℓ ≤ (16/5 + V)*B) :
    ∀ t ∈ Icc a b, |(q t - c t) - 2| ≤ ε + B + D * exp (-r * (t-a)) := by
  have cmp := occupancy_error h (target_binding a b) hD hr initial
    (fun t ht => by linarith [(vacancy t ht).1]) (by
      intro t ht
      have vac := sub_nonneg.mpr (h.vacant t ht)
      have bound : (L t - c t)*ε + 2*ℓ ≤ (16/5 + (L t - c t))*B := by
        rcases le_total ε B with smaller | larger
        · linarith only [left, mul_le_mul_of_nonneg_left smaller vac]
        · linarith only [right, mul_nonneg (sub_nonneg.mpr (vacancy t ht).2)
            (sub_nonneg.mpr larger)]
      rw [one_mul, one_mul, show (13/4 : ℝ) - 5/4 = 2 by norm_num]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg vac, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [bound, mul_le_mul_of_nonneg_left (totals t ht) vac, sites t ht])
  intro t ht
  obtain ⟨l₁, u₁⟩ := abs_le.mp (cmp t ht)
  obtain ⟨l₂, u₂⟩ := abs_le.mp (totals t ht)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Readout
