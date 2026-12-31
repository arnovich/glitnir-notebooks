import SAIF.DecayStart
import SAIF.LoadOrder

/-! # The early response at two different arrival times

The newly available capacity is the same in both runs. Align their
origins at their respective switch times and divide the differences by
the initial gap between the two controller imbalances. A pair of
quadratic lower bounds lets us retain a strictly positive free-output
gap even as the difference in precursor concentration decays.
-/

namespace SAIF
open Set
noncomputable section

/-- Order of the entries is precursor, free output, controller imbalance,
second controller pool and occupancy, always the first run minus the second. -/
private def shift (d : ℝ) (p q : State) : State :=
  ![(p 0 - q 0) / d, (p 1 - q 1) / d, (p 2 - p 3 - (q 2 - q 3)) / d,
    (p 3 - q 3) / d, (p 4 - q 4) / d]

private def gain (p q : State) : ℝ :=
  alpha * kappa / ((kappa + p 3) * (kappa + q 3))

private def drag (p q : State) : ℝ := 8 * (p 2 + q 3) + 3/100

private def changeRate (g h z y b : ℝ) (v : State) : State :=
  ![-g * v 3 - v 0,
    v 0 - (1 + b) * v 1 + (1 + y) * v 4,
    -v 1 - 3/100 * v 2,
    v 1 - 8 * z * v 2 - h * v 3,
    b * v 1 - (6/5 + y) * v 4]

private theorem shift_rate (L d : ℝ) {p q : State}
    (hp : 0 < kappa + p 3) (hq : 0 < kappa + q 3) :
    shift d (field L p) (field L q) =
      changeRate (gain p q) (drag p q) (q 3) (q 1) (L - p 4) (shift d p q) := by
  have supply : control q - control p = gain p q * (p 3 - q 3) := by
    unfold control gain
    field_simp
    ring
  funext i
  fin_cases i <;> norm_num [shift, changeRate, field, flux, drag, sub_eq_iff_eq_add.mp supply] <;> ring

private theorem local_rate {τ s L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) (hs : s ∈ Icc (0 : ℝ) (9/10)) (i : Fin 5) :
    HasDerivWithinAt (fun t => X (τ+t) i) (field L (X (τ+s)) i) (Icc 0 (9/10)) s := by
  have clock : MapsTo (fun t => τ+t) (Icc (0 : ℝ) (9/10)) (Icc τ 100) :=
    fun t ht => ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2, hτ.2]⟩
  have rate := hasDerivWithinAt_pi.mp (hX.run.right _ (clock hs)) i
  exact (rate.comp s ((hasDerivAt_id' s).const_add τ).hasDerivWithinAt clock).congr_deriv
    (mul_one _)

private theorem shift_deriv {L τ σ s : ℝ} {X Y : ℝ → State} (d : ℝ)
    (hτ : τ ∈ Icc (14 : ℝ) 87) (hσ : σ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) (hY : LoadBounds σ L Y)
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (i : Fin 5) :
    HasDerivWithinAt (fun t => shift d (X (τ+t)) (Y (σ+t)) i)
      (changeRate (gain (X (τ+s)) (Y (σ+s))) (drag (X (τ+s)) (Y (σ+s)))
        (Y (σ+s) 3) (Y (σ+s) 1) (L - X (τ+s) 4)
        (shift d (X (τ+s)) (Y (σ+s))) i) (Icc 0 (9/10)) s := by
  have hp := add_pos_of_pos_of_nonneg kappa_pos
    (hX.after (τ+s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2, hτ.2]⟩ 3).1
  have hq := add_pos_of_pos_of_nonneg kappa_pos
    (hY.after (σ+s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2, hσ.2]⟩ 3).1
  rw [← shift_rate L d hp hq]
  have x := local_rate hτ hX hs
  have y := local_rate hσ hY hs
  fin_cases i
  · exact ((x 0).sub (y 0)).div_const d
  · exact ((x 1).sub (y 1)).div_const d
  · exact (((x 2).sub (x 3)).sub ((y 2).sub (y 3))).div_const d
  · exact ((x 3).sub (y 3)).div_const d
  · exact ((x 4).sub (y 4)).div_const d

private def enclosure (s : ℝ) (v : State) : Fin 10 → ℝ :=
  ![18/100 - 32/100*s + 11/100*s^2 - v 0, v 0 - 34/100,
    34/100 - 29/100*s + 3/100*s^2 - v 1, v 1 - 55/100,
    1 - 59/100*s - v 2, v 2 - 1,
    -35/1000 - v 3, v 3 - 14/1000,
    -1/1000 - v 4, v 4 - 68/1000]

private def motion (s : ℝ) (u : State) : Fin 10 → ℝ :=
  ![-32/100 + 22/100*s - u 0, u 0,
    -29/100 + 6/100*s - u 1, u 1,
    -59/100 - u 2, u 2,
    -u 3, u 3,
    -u 4, u 4]

private theorem enclosure_deriv {v : ℝ → State} {u : State} {s : ℝ} {S : Set ℝ}
    (hd : ∀ i, HasDerivWithinAt (fun t => v t i) (u i) S s) (j : Fin 10) :
    HasDerivWithinAt (fun t => enclosure t (v t) j) (motion s u j) S s := by
  have id' := (hasDerivAt_id' s).hasDerivWithinAt (s := S)
  have curve (a b c : ℝ) : HasDerivWithinAt (fun t => a - b*t + c*t^2)
      (-b + 2*c*s) S s := by
    refine (((id'.const_mul b).const_sub a).add ((id'.pow 2).const_mul c)).congr_deriv ?_
    norm_num
    ring
  fin_cases j
  · refine ((curve (18/100) (32/100) (11/100)).sub (hd 0)).congr_deriv ?_
    change -(32/100) + 2*(11/100)*s - u 0 = -32/100 + 22/100*s - u 0
    ring
  · exact (hd 0).sub_const (34/100)
  · refine ((curve (34/100) (29/100) (3/100)).sub (hd 1)).congr_deriv ?_
    change -(29/100) + 2*(3/100)*s - u 1 = -29/100 + 6/100*s - u 1
    ring
  · exact (hd 1).sub_const (55/100)
  · refine (((id'.const_mul (59/100)).const_sub 1).sub (hd 2)).congr_deriv ?_
    change -(59/100*1) - u 2 = -59/100 - u 2
    ring
  · exact (hd 2).sub_const 1
  · exact (hd 3).const_sub (-35/1000)
  · exact (hd 3).sub_const (14/1000)
  · exact (hd 4).const_sub (-1/1000)
  · exact (hd 4).sub_const (68/1000)

private theorem gap_floor {s : ℝ} {v : State}
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (box : ∀ i, enclosure s v i ≤ 0) :
    1/10 ≤ v 1 := by
  have y₀ : 34/100 - 29/100*s + 3/100*s^2 - v 1 ≤ 0 := box 2
  linarith only [y₀, hs.2, sq_nonneg (s - 9/10)]

/-- Check each moving face with all ten inequalities available. In particular
the lower output face stays above 0.1, so a change of sign in the precursor
difference does not spoil the comparison over this interval. -/
private theorem moving_in {s g h z y b : ℝ} {v : State}
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (hg : g ∈ Icc (0 : ℝ) (95/10))
    (hh : 2043/100 ≤ h) (hz : z ∈ Icc (75/1000 : ℝ) (1/10))
    (hy : y ∈ Icc (176/100 : ℝ) (195/100)) (hb : b ∈ Icc (0 : ℝ) (36/100))
    (box : ∀ i, enclosure s v i ≤ 0) (i : Fin 10) (hit : enclosure s v i = 0) :
    motion s (changeRate g h z y b v) i < 0 := by
  have x₀ : 18/100 - 32/100*s + 11/100*s^2 - v 0 ≤ 0 := box 0
  have x₁ : v 0 - 34/100 ≤ 0 := box 1
  have y₀ := gap_floor hs box
  have y₁ : v 1 - 55/100 ≤ 0 := box 3
  have d₀ : 1 - 59/100*s - v 2 ≤ 0 := box 4
  have d₁ : v 2 - 1 ≤ 0 := box 5
  have z₀ : -35/1000 - v 3 ≤ 0 := box 6
  have z₁ : v 3 - 14/1000 ≤ 0 := box 7
  have c₀ : -1/1000 - v 4 ≤ 0 := box 8
  have c₁ : v 4 - 68/1000 ≤ 0 := box 9
  have p := mul_nonneg hb.1 (show 0 ≤ v 1 by linarith only [y₀])
  have q := mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ v 1 by linarith only [y₀])
  have ny : 0 ≤ 1+y := by linarith only [hy.1]
  fin_cases i
  · change 18/100 - 32/100*s + 11/100*s^2 - v 0 = 0 at hit
    change -32/100 + 22/100*s - (-g * v 3 - v 0) < 0
    linarith only [hit, hg.2, hs.1, mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (sub_nonpos.mp z₁) hg.1]
  · change v 0 - 34/100 = 0 at hit
    change -g * v 3 - v 0 < 0
    linarith only [hit, hg.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp z₀) hg.1]
  · change 34/100 - 29/100*s + 3/100*s^2 - v 1 = 0 at hit
    change -29/100 + 6/100*s - (v 0 - (1+b)*v 1 + (1+y)*v 4) < 0
    linarith only [hit, x₀, q, hy.2, hs.1, sq_nonneg s,
      mul_le_mul_of_nonneg_left (sub_nonpos.mp c₀) ny]
  · change v 1 - 55/100 = 0 at hit
    change v 0 - (1+b)*v 1 + (1+y)*v 4 < 0
    linarith only [hit, x₁, p, hy.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp c₁) ny]
  · change -59/100 - (-v 1 - 3/100*v 2) < 0
    linarith only [y₁, d₁]
  · change -v 1 - 3/100*v 2 < 0
    linarith only [y₀, d₀, hs.2]
  · change -35/1000 - v 3 = 0 at hit
    change -(v 1 - 8*z*v 2 - h*v 3) < 0
    rw [show v 3 = -35/1000 by linarith only [hit]]
    have nz : 0 ≤ z := by linarith only [hz.1]
    linarith only [y₀, hh, hz.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp d₁) nz]
  · change v 3 - 14/1000 = 0 at hit
    change v 1 - 8*z*v 2 - h*v 3 < 0
    rw [sub_eq_zero.mp hit]
    have nd : 0 ≤ v 2 := by linarith only [d₀, hs.2]
    linarith only [y₁, d₀, hs.2, hh, mul_le_mul_of_nonneg_right hz.1 nd]
  · change -1/1000 - v 4 = 0 at hit
    change -(b*v 1 - (6/5+y)*v 4) < 0
    rw [show v 4 = -1/1000 by linarith only [hit]]
    linarith only [hy.1, p]
  · change v 4 - 68/1000 = 0 at hit
    change b*v 1 - (6/5+y)*v 4 < 0
    rw [sub_eq_zero.mp hit]
    linarith only [hy.1, y₁, q]

private theorem gain_bound {p q : State} (hp : 75/1000 ≤ p 3)
    (hq : 75/1000 ≤ q 3) : gain p q ∈ Icc (0 : ℝ) (95/10) := by
  have a : 0 < kappa + 75/1000 := by norm_num [kappa]
  have x := add_le_add_right hp kappa
  have y := add_le_add_right hq kappa
  have pos := mul_pos (a.trans_le x) (a.trans_le y)
  refine ⟨div_nonneg (mul_nonneg alpha_pos.le kappa_pos.le) pos.le,
    (div_le_iff₀ pos).mpr ?_⟩
  have prod := mul_le_mul x y a.le (a.trans_le x).le
  unfold kappa at prod ⊢
  unfold alpha
  linarith only [prod]

private theorem initial {p q : State} (hp : p 4 = 0) (hq : q 4 = 0)
    (start : WaitingOrder p q) :
    ∀ i, enclosure 0 (shift (p 2 - p 3 - (q 2 - q 3)) p q) i ≤ 0 := by
  obtain ⟨pos, ⟨y₀, y₁⟩, ⟨x₀, x₁⟩, ⟨z₀, z₁⟩⟩ := start
  norm_num at y₀ y₁ x₀ x₁ z₀ z₁
  intro i
  fin_cases i <;> norm_num [enclosure, shift, hp, hq, div_self pos.ne'] <;> linarith

/-- Align the two post-switch paths by elapsed time. The sign of the initial
controller gap persists in the difference of the two free concentrations
throughout this window, with explicit lower and upper factors. -/
theorem delay_order {τ σ L : ℝ} {X Y : ℝ → State}
    (hτ : τ ∈ Icc (14 : ℝ) 87) (hσ : σ ∈ Icc (14 : ℝ) 87) (hL : L ≤ 36/100)
    (hX : LoadBounds τ L X) (hY : LoadBounds σ L Y) (hx : Early τ X) (hy : Early σ Y)
    (start : WaitingOrder (X τ) (Y σ)) :
    let d := X τ 2 - X τ 3 - (Y σ 2 - Y σ 3)
    ∀ s ∈ Icc (0 : ℝ) (9/10),
      1/10*d ≤ X (τ+s) 1 - Y (σ+s) 1 ∧ X (τ+s) 1 - Y (σ+s) 1 ≤ 55/100*d := by
  intro d
  have pos : 0 < d := start.1
  let v (s : ℝ) := shift d (X (τ+s)) (Y (σ+s))
  let u (s : ℝ) := changeRate (gain (X (τ+s)) (Y (σ+s))) (drag (X (τ+s)) (Y (σ+s)))
    (Y (σ+s) 3) (Y (σ+s) 1) (L - X (τ+s) 4) (v s)
  have diff : ∀ s ∈ Icc (0 : ℝ) (9/10), ∀ i,
      HasDerivWithinAt (fun t => enclosure t (v t) i) (motion s (u s) i) (Icc 0 (9/10)) s :=
    fun s hs => enclosure_deriv (v := v) (shift_deriv d hτ hσ hX hY hs)
  have init : ∀ i, enclosure 0 (v 0) i ≤ 0 := by
    have occX := hX.before τ ⟨by linarith [hτ.1], le_rfl⟩ 4
    have occY := hY.before σ ⟨by linarith [hσ.1], le_rfl⟩ 4
    simp only [v, add_zero]
    exact initial (le_antisymm occX.2 occX.1) (le_antisymm occY.2 occY.1) start
  have valid : ∀ s ∈ Icc (0 : ℝ) (9/10), ∀ i, enclosure s (v s) i ≤ 0 := by
    apply faces (f := fun s => enclosure s (v s)) (d := fun s => motion s (u s)) diff init
    intro s hs box i hit
    have st := Ico_subset_Icc_self hs
    have x := hx s st
    have y := hy s st
    have sites : X (τ+s) 4 ∈ Icc 0 L :=
      hX.after _ ⟨le_add_of_nonneg_right hs.1, by linarith [hτ.2, hs.2]⟩ 4
    have bh : L - X (τ+s) 4 ∈ Icc (0 : ℝ) (36/100) :=
      ⟨sub_nonneg.mpr sites.2, (sub_le_self L sites.1).trans hL⟩
    have hh : 2043/100 ≤ drag (X (τ+s)) (Y (σ+s)) := by
      unfold drag
      linarith only [x.2.2, x.2.1.1, y.2.1.1]
    exact moving_in st (gain_bound x.2.1.1 y.2.1.1) hh y.2.1 y.1 bh box i hit
  intro s hs
  have lower : 1/10 ≤ (X (τ+s) 1 - Y (σ+s) 1) / d := gap_floor hs (valid s hs)
  have upper : (X (τ+s) 1 - Y (σ+s) 1) / d - 55/100 ≤ 0 := valid s hs 3
  exact ⟨(le_div_iff₀ pos).mp lower, (div_le_iff₀ pos).mp (sub_nonpos.mp upper)⟩

end
end SAIF
