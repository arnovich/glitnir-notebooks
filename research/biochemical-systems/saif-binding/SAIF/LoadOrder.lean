import SAIF.Capacity
import SAIF.Faces

/-! # How the early free concentration changes with binding capacity

Compare two solutions at the same elapsed time. The comparison uses the
change in total output, in which the binding terms cancel, alongside the
change in occupancy. Their difference gives the loss of free output.
Everything is divided by the positive capacity increment. The equations
for these differences are exact, even for a finite increment.
-/

namespace SAIF
open Set
noncomputable section

/-- Only three state coordinates need local bounds for this comparison. -/
def Early (τ : ℝ) (X : ℝ → State) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) (9 / 10),
    X (τ+s) 1 ∈ Icc (176/100 : ℝ) (195/100) ∧
    X (τ+s) 3 ∈ Icc (75/1000 : ℝ) (1/10) ∧
    24/10 ≤ X (τ+s) 2 - X (τ+s) 3

/-- Precursor, difference of controller pools, second pool (reversed),
total output and occupied sites. -/
private def delta (β : ℝ) (p q : State) : State :=
  ![(q 0 - p 0) / β, (q 2 - q 3 - (p 2 - p 3)) / β, (p 3 - q 3) / β,
    (q 1 + q 4 - (p 1 + p 4)) / β, (q 4 - p 4) / β]

private def slope (p q : State) : ℝ :=
  alpha * kappa / ((kappa + p 3) * (kappa + q 3))

private def damping (p q : State) : ℝ := 8 * (p 2 + q 3) + 3/100

private def rates (g h z y b : ℝ) (v : State) : State :=
  ![g * v 2 - v 0,
    (v 4 - v 3) - 3/100 * v 1,
    (v 4 - v 3) + 8 * z * v 1 - h * v 2,
    v 0 + 4/5 * v 4 - v 3,
    y * (1 - v 4) - b * (v 4 - v 3) - 6/5 * v 4]

private theorem delta_rate {L M : ℝ} (hlm : L < M) {p q : State}
    (hp : 0 < kappa + p 3) (hq : 0 < kappa + q 3) :
    delta (M-L) (field L p) (field M q) =
      rates (slope p q) (damping p q) (q 3) (q 1) (L - p 4) (delta (M-L) p q) := by
  have supply : control q - control p = slope p q * (p 3 - q 3) := by
    unfold control slope
    field_simp
    ring
  have hβ : 0 < M-L := sub_pos.mpr hlm
  funext i
  fin_cases i <;> norm_num [delta, rates, field, flux, damping, sub_eq_iff_eq_add.mp supply]
  · ring
  · ring
  · ring
  · ring
  · field_simp
    ring

private theorem delta_deriv {L M τ s : ℝ} {X Y : ℝ → State} (hlm : L < M)
    (hτ : τ ∈ Icc (14 : ℝ) 87) (hX : LoadBounds τ L X) (hY : LoadBounds τ M Y)
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (i : Fin 5) :
    HasDerivWithinAt (fun t => delta (M-L) (X (τ+t)) (Y (τ+t)) i)
      (rates (slope (X (τ+s)) (Y (τ+s))) (damping (X (τ+s)) (Y (τ+s)))
        (Y (τ+s) 3) (Y (τ+s) 1) (L - X (τ+s) 4)
        (delta (M-L) (X (τ+s)) (Y (τ+s))) i) (Icc 0 (9/10)) s := by
  have clock : MapsTo (fun t => τ+t) (Icc (0 : ℝ) (9/10)) (Icc τ 100) :=
    fun t ht => ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2, hτ.2]⟩
  have hp := add_pos_of_pos_of_nonneg kappa_pos (hX.after _ (clock hs) 3).1
  have hq := add_pos_of_pos_of_nonneg kappa_pos (hY.after _ (clock hs) 3).1
  rw [← delta_rate hlm hp hq]
  have deriv {A : ℝ → State} {N : ℝ} (sol : solves N τ 100 A) (j : Fin 5) :
      HasDerivWithinAt (fun t => A (τ+t) j) (field N (A (τ+s)) j) (Icc 0 (9/10)) s := by
    have d := hasDerivWithinAt_pi.mp (sol _ (clock hs)) j
    exact (d.comp s ((hasDerivAt_id' s).const_add τ).hasDerivWithinAt clock).congr_deriv
      (mul_one _)
  have dx := deriv hX.run.right
  have dy := deriv hY.run.right
  fin_cases i
  · exact ((dy 0).sub (dx 0)).div_const (M-L)
  · exact (((dy 2).sub (dy 3)).sub ((dx 2).sub (dx 3))).div_const (M-L)
  · exact ((dx 3).sub (dy 3)).div_const (M-L)
  · exact (((dy 1).add (dy 4)).sub ((dx 1).add (dx 4))).div_const (M-L)
  · exact ((dy 4).sub (dx 4)).div_const (M-L)

/-- Lower and upper faces in pairs. Only the lower occupancy face is curved. -/
private def walls (s : ℝ) (v : State) : Fin 10 → ℝ :=
  ![-1/1000 - v 0, v 0 - 504/1000 * s,
    -1/1000 - v 1, v 1 - 63/100 * s,
    -1/10000 - v 2, v 2 - 53/1000,
    -2/1000 - v 3, v 3 - 1/2 * s,
    86/100 * s - 38/100 * s^2 - v 4, v 4 - 62/100]

private def drift (s : ℝ) (u : State) : Fin 10 → ℝ :=
  ![-u 0, u 0 - 504/1000,
    -u 1, u 1 - 63/100,
    -u 2, u 2,
    -u 3, u 3 - 1/2,
    86/100 - 76/100 * s - u 4, u 4]

private theorem walls_deriv {v : ℝ → State} {u : State} {s : ℝ} {S : Set ℝ}
    (hd : ∀ i, HasDerivWithinAt (fun t => v t i) (u i) S s) (j : Fin 10) :
    HasDerivWithinAt (fun t => walls t (v t) j) (drift s u j) S s := by
  have id' := (hasDerivAt_id' s).hasDerivWithinAt (s := S)
  have line (m : ℝ) : HasDerivWithinAt (fun t => m * t) m S s :=
    (id'.const_mul m).congr_deriv (mul_one _)
  have curve : HasDerivWithinAt (fun t => 86/100*t - 38/100*t^2)
      (86/100 - 76/100*s) S s := by
    refine ((line (86/100)).sub ((id'.pow 2).const_mul (38/100))).congr_deriv ?_
    norm_num
    ring
  fin_cases j
  · exact (hd 0).const_sub (-1/1000)
  · exact (hd 0).sub (line (504/1000))
  · exact (hd 1).const_sub (-1/1000)
  · exact (hd 1).sub (line (63/100))
  · exact (hd 2).const_sub (-1/10000)
  · exact (hd 2).sub_const (53/1000)
  · exact (hd 3).const_sub (-2/1000)
  · exact (hd 3).sub (line (1/2))
  · exact curve.sub (hd 4)
  · exact (hd 4).sub_const (62/100)

private theorem gap_bound {s : ℝ} {v : State}
    (box : ∀ i, walls s v i ≤ 0) :
    36/100 * s - 38/100 * s^2 ≤ v 4 - v 3 ∧ v 4 - v 3 ≤ 622/1000 := by
  have r₀ : -2/1000 - v 3 ≤ 0 := box 6
  have r₁ : v 3 - 1/2 * s ≤ 0 := box 7
  have c₀ : 86/100 * s - 38/100 * s^2 - v 4 ≤ 0 := box 8
  have c₁ : v 4 - 62/100 ≤ 0 := box 9
  constructor <;> linarith

/-- At the curved face, first bound the free-output difference by the
occupancy difference plus 0.002. A square controls the entire time interval. -/
private theorem lower_occupancy {s r c y b : ℝ} (hs : 0 ≤ s)
    (hy : 176/100 ≤ y) (hb : b ∈ Icc (0 : ℝ) (36/100))
    (hr : -2/1000 ≤ r) (hc : c ∈ Icc (0 : ℝ) (62/100))
    (hit : 86/100 * s - 38/100 * s^2 - c = 0) :
    86/100 - 76/100 * s - (y * (1-c) - b * (c-r) - 6/5 * c) < 0 := by
  have a := mul_le_mul_of_nonneg_right hy (show 0 ≤ 1 - c by linarith [hc.2])
  have d := mul_le_mul_of_nonneg_left (show c-r ≤ c+2/1000 by linarith) hb.1
  have e := mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ c+2/1000 by linarith [hc.1])
  linarith only [a, d, e, hit, sq_nonneg (s - 84/100), hs]

private theorem inward {s g h z y b : ℝ} {v : State}
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (hg : g ∈ Icc (0 : ℝ) (95/10))
    (hh : 2043/100 ≤ h) (hz : z ∈ Icc (0 : ℝ) (1/10))
    (hy : y ∈ Icc (176/100 : ℝ) (195/100)) (hb : b ∈ Icc (0 : ℝ) (36/100))
    (box : ∀ i, walls s v i ≤ 0) (i : Fin 10) (hit : walls s v i = 0) :
    drift s (rates g h z y b v) i < 0 := by
  have a₀ : -1/1000 - v 0 ≤ 0 := box 0
  have a₁ : v 0 - 504/1000 * s ≤ 0 := box 1
  have j₀ : -1/1000 - v 1 ≤ 0 := box 2
  have j₁ : v 1 - 63/100 * s ≤ 0 := box 3
  have z₀ : -1/10000 - v 2 ≤ 0 := box 4
  have z₁ : v 2 - 53/1000 ≤ 0 := box 5
  have r₀ : -2/1000 - v 3 ≤ 0 := box 6
  have c₀ : 86/100 * s - 38/100 * s^2 - v 4 ≤ 0 := box 8
  have c₁ : v 4 - 62/100 ≤ 0 := box 9
  have nn := mul_nonneg hs.1 (show 0 ≤ 36/100 - 38/100 * s by linarith [hs.2])
  have out := gap_bound box
  have low : 0 ≤ v 4 - v 3 := by linarith only [nn, out.1]
  have occ : v 4 ∈ Icc (0 : ℝ) (62/100) :=
    ⟨by linarith only [nn, c₀, hs.1], sub_nonpos.mp c₁⟩
  fin_cases i
  · change -1/1000 - v 0 = 0 at hit
    change -(g * v 2 - v 0) < 0
    linarith only [hit, hg.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp z₀) hg.1]
  · change v 0 - 504/1000 * s = 0 at hit
    change g * v 2 - v 0 - 504/1000 < 0
    linarith only [hit, hs.1, hg.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp z₁) hg.1]
  · change -1/1000 - v 1 = 0 at hit
    change -((v 4 - v 3) - 3/100 * v 1) < 0
    linarith only [hit, low]
  · change v 1 - 63/100 * s = 0 at hit
    change (v 4 - v 3) - 3/100 * v 1 - 63/100 < 0
    linarith only [hit, out.2, hs.1]
  · change -1/10000 - v 2 = 0 at hit
    change -((v 4 - v 3) + 8 * z * v 1 - h * v 2) < 0
    rw [show v 2 = -1/10000 by linarith only [hit]]
    linarith only [hh, low, hz.2, mul_le_mul_of_nonneg_left (sub_nonpos.mp j₀) hz.1]
  · change v 2 - 53/1000 = 0 at hit
    change (v 4 - v 3) + 8 * z * v 1 - h * v 2 < 0
    rw [sub_eq_zero.mp hit]
    have j : v 1 ≤ 567/1000 := by linarith only [j₁, hs.2]
    linarith only [hh, out.2, hz.2, mul_le_mul_of_nonneg_left j hz.1]
  · change -2/1000 - v 3 = 0 at hit
    change -(v 0 + 4/5 * v 4 - v 3) < 0
    linarith only [hit, a₀, occ.1]
  · change v 3 - 1/2 * s = 0 at hit
    change v 0 + 4/5 * v 4 - v 3 - 1/2 < 0
    linarith only [hit, a₁, c₁, hs.2]
  · exact lower_occupancy hs.1 hy.1 hb (sub_nonpos.mp r₀) occ hit
  · change v 4 - 62/100 = 0 at hit
    change y * (1 - v 4) - b * (v 4 - v 3) - 6/5 * v 4 < 0
    have d := mul_nonneg hb.1 low
    rw [sub_eq_zero.mp hit] at d ⊢
    linarith only [d, hy.2]

private theorem slope_bound {p q : State} (hp : 75/1000 ≤ p 3)
    (hq : 75/1000 ≤ q 3) : slope p q ∈ Icc (0 : ℝ) (95/10) := by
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

private theorem order_walls {τ L M : ℝ} {X Y : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hL : 0 ≤ L) (hlm : L < M) (hM : M ≤ 36/100) (hX : LoadBounds τ L X)
    (hY : LoadBounds τ M Y) (hx : Early τ X) (hy : Early τ Y) :
    ∀ s ∈ Icc (0 : ℝ) (9/10), ∀ i, walls s (delta (M-L) (X (τ+s)) (Y (τ+s))) i ≤ 0 := by
  let v (s : ℝ) := delta (M-L) (X (τ+s)) (Y (τ+s))
  let u (s : ℝ) := rates (slope (X (τ+s)) (Y (τ+s))) (damping (X (τ+s)) (Y (τ+s)))
    (Y (τ+s) 3) (Y (τ+s) 1) (L - X (τ+s) 4) (v s)
  have diff : ∀ s ∈ Icc (0 : ℝ) (9/10), ∀ i,
      HasDerivWithinAt (fun t => walls t (v t) i) (drift s (u s) i) (Icc 0 (9/10)) s :=
    fun s hs => walls_deriv (v := v) (delta_deriv hlm hτ hX hY hs)
  have start : X τ = Y τ := same_start hτ hX hY ⟨by linarith [hτ.1], le_rfl⟩
  have init : ∀ i, walls 0 (v 0) i ≤ 0 := by
    intro i
    fin_cases i <;> norm_num [walls, v, add_zero, start, delta]
  apply faces (f := fun s => walls s (v s)) (d := fun s => drift s (u s)) diff init
  intro s hs box i hit
  have st := Ico_subset_Icc_self hs
  have x := hx s st
  have y := hy s st
  have sites : X (τ+s) 4 ∈ Icc 0 L :=
    hX.after _ ⟨le_add_of_nonneg_right hs.1, by linarith [hτ.2, hs.2]⟩ 4
  have cap : L ∈ Icc (0 : ℝ) (36/100) := ⟨hL, hlm.le.trans hM⟩
  have bh : L - X (τ+s) 4 ∈ Icc (0 : ℝ) (36/100) :=
    ⟨sub_nonneg.mpr sites.2, (sub_le_self L sites.1).trans cap.2⟩
  have hh : 2043/100 ≤ damping (X (τ+s)) (Y (τ+s)) := by
    unfold damping
    linarith only [x.2.2, x.2.1.1, y.2.1.1]
  exact inward st (slope_bound x.2.1.1 y.2.1.1) hh ⟨by linarith [y.2.1.1], y.2.1.2⟩
    y.1 bh box i hit

/-- Every larger capacity lowers the early free concentration. The lower
coefficient is strictly positive for all positive elapsed times in the
stated interval, and the upper coefficient is a uniform Lipschitz bound. -/
theorem load_order {τ L M : ℝ} {X Y : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hL : 0 ≤ L) (hlm : L < M) (hM : M ≤ 36/100) (hX : LoadBounds τ L X)
    (hY : LoadBounds τ M Y) (hx : Early τ X) (hy : Early τ Y) :
    ∀ s ∈ Icc (0 : ℝ) (9/10),
      (36/100*s - 38/100*s^2)*(M-L) ≤ X (τ+s) 1 - Y (τ+s) 1 ∧
        X (τ+s) 1 - Y (τ+s) 1 ≤ 622/1000*(M-L) := by
  let v (s : ℝ) := delta (M-L) (X (τ+s)) (Y (τ+s))
  have valid := order_walls hτ hL hlm hM hX hY hx hy
  intro s hs
  have gap : v s 4 - v s 3 = (X (τ+s) 1 - Y (τ+s) 1) / (M-L) := by
    norm_num [v, delta]
    ring
  have result := gap_bound (valid s hs)
  rw [gap] at result
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlm)).mp result.1, (div_le_iff₀ (sub_pos.mpr hlm)).mp result.2⟩

/-- Scalar consequences of the first comparison. Here v denotes the
normalized differences and u their rates. We use the upper bound on the
second-pool difference only after improving the output estimate. -/
private structure RateBounds (s : ℝ) (v u : State) : Prop where
  occupied_lo : 1.75928 - 3.32 * v 4 ≤ u 4
  occupied_hi : u 4 ≤ 1.95 - 3.15 * v 4
  precursor_lo : -0.001 ≤ v 0
  total : u 3 = v 0 + 0.8 * v 4 - v 3
  pool : 0 ≤ v 2 → u 2 ≤ v 4 - v 3 + 0.504*s - 20.43*v 2
  precursor : v 2 ≤ 0.008 + 0.05*s → u 0 ≤ 9.5 * (0.008 + 0.05*s) - v 0

private theorem rate_bounds {s g h z y b : ℝ} {v : State}
    (hs : s ∈ Icc (0 : ℝ) (9/10)) (hg : g ∈ Icc (0 : ℝ) (95/10))
    (hh : 2043/100 ≤ h) (hz : z ∈ Icc (0 : ℝ) (1/10))
    (hy : y ∈ Icc (176/100 : ℝ) (195/100)) (hb : b ∈ Icc (0 : ℝ) (36/100))
    (box : ∀ i, walls s v i ≤ 0) : RateBounds s v (rates g h z y b v) := by
  have a₀ : -1/1000 - v 0 ≤ 0 := box 0
  have j₁ : v 1 - 63/100*s ≤ 0 := box 3
  have r₀ : -2/1000 - v 3 ≤ 0 := box 6
  have c₁ : v 4 - 62/100 ≤ 0 := box 9
  have nn := mul_nonneg hs.1 (show 0 ≤ 36/100 - 38/100*s by linarith [hs.2])
  have out : 0 ≤ v 4 - v 3 := by linarith only [nn, (gap_bound box).1]
  have room : 0 ≤ 1 - v 4 := by linarith only [c₁]
  constructor
  · change 1.75928 - 3.32 * v 4 ≤ y * (1 - v 4) - b * (v 4 - v 3) - 6/5 * v 4
    linarith only [r₀, mul_le_mul_of_nonneg_right hy.1 room, mul_le_mul_of_nonneg_right hb.2 out]
  · change y * (1 - v 4) - b * (v 4 - v 3) - 6/5 * v 4 ≤ 1.95 - 3.15 * v 4
    linarith only [mul_le_mul_of_nonneg_right hy.2 room, mul_nonneg hb.1 out]
  · linarith only [a₀]
  · change v 0 + 4/5 * v 4 - v 3 = v 0 + 0.8 * v 4 - v 3
    norm_num
  · intro nonneg
    change v 4 - v 3 + 8*z*v 1 - h*v 2 ≤ v 4 - v 3 + 0.504*s - 20.43*v 2
    have j := mul_le_mul_of_nonneg_left (sub_nonpos.mp j₁) hz.1
    linarith only [j, mul_le_mul_of_nonneg_right hz.2 hs.1, mul_le_mul_of_nonneg_right hh nonneg]
  · intro hi
    change g*v 2 - v 0 ≤ 9.5 * (0.008 + 0.05*s) - v 0
    have p : 0 ≤ 0.008 + 0.05*s := by linarith [hs.1]
    linarith only [mul_le_mul_of_nonneg_left hi hg.1, mul_le_mul_of_nonneg_right hg.2 p]

/-- Compare either sign of one coordinate with a polynomial, using the
signed derivative inequality only when the proposed bound is exceeded. -/
private theorem polynomial_bound {v u : ℝ → State} (zero : ∀ i, v 0 i = 0)
    (diff : ∀ s ∈ Icc (0 : ℝ) (3/5), ∀ i,
      HasDerivWithinAt (fun t => v t i) (u s i) (Icc 0 (3/5)) s)
    (i : Fin 5) (m a b c d e : ℝ) (ha : 0 ≤ a)
    (step : ∀ s ∈ Icc (0 : ℝ) (3/5), a + b*s + c*s^2 + d*s^3 + e*s^4 < m*v s i →
      m*u s i ≤ b + 2*c*s + 3*d*s^2 + 4*e*s^3) :
    ∀ s ∈ Icc (0 : ℝ) (3/5), m*v s i ≤ a + b*s + c*s^2 + d*s^3 + e*s^4 := by
  let f (s : ℝ) := m*v s i - (a + b*s + c*s^2 + d*s^3 + e*s^4)
  let r (s : ℝ) := m*u s i - (b + 2*c*s + 3*d*s^2 + 4*e*s^3)
  have derivative (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (3/5)) :
      HasDerivWithinAt f (r s) (Icc 0 (3/5)) s := by
    have id' := (hasDerivAt_id' s).hasDerivWithinAt (s := Icc 0 (3/5))
    have q := ((((id'.const_mul b).const_add a).add ((id'.pow 2).const_mul c)).add
      ((id'.pow 3).const_mul d)).add ((id'.pow 4).const_mul e)
    refine (((diff s hs i).const_mul m).sub q).congr_deriv ?_
    norm_num [r]
    ring
  have init : f 0 ≤ 0 := by simpa [f, zero] using ha
  have down (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (3/5)) (h : 0 < f s) : r s ≤ 0 :=
    sub_nonpos.mpr (step s hs (sub_pos.mp h))
  exact fun s hs => sub_nonpos.mp (ceiling init derivative down s hs)

/-- First enclose occupancy and the total from below. These estimates
sharpen the fast-pool bound, hence the precursor and finally the upper
bound on total output. The estimates are uniform in the two capacities. -/
private theorem short_gap {v u : ℝ → State} (zero : ∀ i, v 0 i = 0)
    (diff : ∀ s ∈ Icc (0 : ℝ) (3/5), ∀ i,
      HasDerivWithinAt (fun t => v t i) (u s i) (Icc 0 (3/5)) s)
    (rate : ∀ s ∈ Icc (0 : ℝ) (3/5), RateBounds s (v s) (u s)) :
    ∀ s ∈ Icc (1/2 : ℝ) (3/5), 28/100 ≤ v s 4 - v s 3 ∧ v s 4 - v s 3 ≤ 42/100 := by
  have bound := polynomial_bound zero diff
  have loC := bound 4 (-1) 0 (-1.75) 2.8 (-2.5) 0.985 le_rfl (by
    intro s hs hit
    linarith only [hit, (rate s hs).occupied_lo, hs.1, sq_nonneg s,
      pow_nonneg hs.1 3, pow_nonneg hs.1 4, sq_nonneg (s^2 - 0.67*s + 0.05)])
  have hiC := bound 4 1 0 1.96 (-2.9) 2.35 (-0.85) le_rfl (by
    intro s hs hit
    have d := sub_nonneg.mpr hs.2
    have w := mul_nonneg hs.1 d
    linarith only [hit, (rate s hs).occupied_hi, hs.1, d, w,
      mul_nonneg w hs.1, mul_nonneg w (sq_nonneg s),
      mul_nonneg w (sq_nonneg (s - 0.45))])
  have loR := bound 3 (-1) 0 0.001 (-0.68) 0.91 (-0.485) le_rfl (by
    intro s hs hit
    have w := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    linarith only [hit, (rate s hs).total, (rate s hs).precursor_lo, loC s hs, hs.1, w,
      mul_nonneg w hs.1, mul_nonneg w (sq_nonneg s),
      mul_nonneg w (sq_nonneg (s - 0.09))])
  have hiZ := bound 2 1 0.008 0.05 0 0 0 (by norm_num) (by
    intro s hs hit
    have p : 0 ≤ v s 2 := by linarith only [hit, hs.1]
    have w := sq_nonneg (s - 0.3)
    linarith only [hit, (rate s hs).pool p, loR s hs, hiC s hs, hs.2, w,
      mul_nonneg w (sub_nonneg.mpr hs.2), sq_nonneg ((s - 0.3)^2)])
  have hiA := bound 0 1 0 0.085 0.19 0 0 le_rfl (by
    intro s hs hit
    have z : v s 2 ≤ 0.008 + 0.05*s := by linarith only [hiZ s hs]
    linarith only [hit, (rate s hs).precursor z, hs.2, sq_nonneg s])
  have hiR := bound 3 1 0 0 0.827 (-0.575) 0 le_rfl (by
    intro s hs hit
    have w := sq_nonneg s
    linarith only [hit, (rate s hs).total, hiA s hs, hiC s hs, hs.1, w,
      mul_nonneg w (sub_nonneg.mpr hs.2), mul_nonneg w (sq_nonneg (3/5-s))])
  intro s hs
  have st : s ∈ Icc (0 : ℝ) (3/5) := ⟨by linarith [hs.1], hs.2⟩
  have h := sub_nonneg.mpr hs.2
  have l := sub_nonneg.mpr hs.1
  constructor
  · linarith only [loC s st, hiR s st, h, mul_nonneg h l,
      mul_nonneg (sq_nonneg (3/5-s)) l, mul_nonneg (pow_nonneg h 3) l]
  · linarith only [hiC s st, loR s st, h, sq_nonneg (3/5-s), pow_nonneg h 3, pow_nonneg h 4]

/-- A tighter sensitivity estimate around the first minimum. Both bounds
are uniform in the pair of capacities and in elapsed time from 0.5 to 0.6. -/
theorem load_order_short {τ L M : ℝ} {X Y : ℝ → State}
    (hτ : τ ∈ Icc (14 : ℝ) 87) (hL : 0 ≤ L) (hlm : L < M) (hM : M ≤ 36/100)
    (hX : LoadBounds τ L X) (hY : LoadBounds τ M Y) (hx : Early τ X) (hy : Early τ Y) :
    ∀ s ∈ Icc (1/2 : ℝ) (3/5),
      28/100*(M-L) ≤ X (τ+s) 1 - Y (τ+s) 1 ∧ X (τ+s) 1 - Y (τ+s) 1 ≤ 42/100*(M-L) := by
  let v (s : ℝ) := delta (M-L) (X (τ+s)) (Y (τ+s))
  let u (s : ℝ) := rates (slope (X (τ+s)) (Y (τ+s))) (damping (X (τ+s)) (Y (τ+s)))
    (Y (τ+s) 3) (Y (τ+s) 1) (L - X (τ+s) 4) (v s)
  have incl : Icc (0 : ℝ) (3/5) ⊆ Icc (0 : ℝ) (9/10) := Icc_subset_Icc le_rfl (by norm_num)
  have diff : ∀ s ∈ Icc (0 : ℝ) (3/5), ∀ i,
      HasDerivWithinAt (fun t => v t i) (u s i) (Icc 0 (3/5)) s :=
    fun s hs i => (delta_deriv hlm hτ hX hY (incl hs) i).mono incl
  have start : X τ = Y τ := same_start hτ hX hY ⟨by linarith [hτ.1], le_rfl⟩
  have zero : ∀ i, v 0 i = 0 := by
    intro i
    fin_cases i <;> norm_num [v, start, delta]
  have rate : ∀ s ∈ Icc (0 : ℝ) (3/5), RateBounds s (v s) (u s) := by
    intro s hs
    have st := incl hs
    have x := hx s st
    have y := hy s st
    have sites : X (τ+s) 4 ∈ Icc 0 L :=
      hX.after _ ⟨le_add_of_nonneg_right hs.1, by linarith [hτ.2, hs.2]⟩ 4
    have bh : L - X (τ+s) 4 ∈ Icc (0 : ℝ) (36/100) :=
      ⟨sub_nonneg.mpr sites.2, (sub_le_self L sites.1).trans (hlm.le.trans hM)⟩
    have hh : 2043/100 ≤ damping (X (τ+s)) (Y (τ+s)) := by
      unfold damping
      linarith only [x.2.2, x.2.1.1, y.2.1.1]
    exact rate_bounds st (slope_bound x.2.1.1 y.2.1.1) hh ⟨by linarith [y.2.1.1], y.2.1.2⟩
      y.1 bh (order_walls hτ hL hlm hM hX hY hx hy s st)
  intro s hs
  have gap : v s 4 - v s 3 = (X (τ+s) 1 - Y (τ+s) 1) / (M-L) := by
    norm_num [v, delta]
    ring
  have result := short_gap zero diff rate s hs
  rw [gap] at result
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlm)).mp result.1, (div_le_iff₀ (sub_pos.mpr hlm)).mp result.2⟩

end
end SAIF
