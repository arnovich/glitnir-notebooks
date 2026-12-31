import SAIF.Model

/-! # Outward rounding on a fixed grid

A centre is a difference of two natural numbers in units of `1 / scale`.
Addition and subtraction preserve it exactly. Products first cancel the
positive and negative parts, then allow one grid unit each for rounding
the centre and the radius. Reciprocals require a strictly positive interval.
The soundness statements concern arbitrary real numbers in these intervals.
-/

namespace SAIF

def scale : ℕ := 1000000000000000000

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

structure Ball where
  p : ℕ
  n : ℕ
  r : ℕ

namespace Ball

noncomputable def mid (a : Ball) : ℝ := ((a.p : ℝ) - a.n) / scale
noncomputable def rad (a : Ball) : ℝ := (a.r : ℝ) / scale
def Has (a : Ball) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

def pos (a : Ball) : Bool := Nat.blt (Nat.add a.n a.r) a.p
def cut (a : Ball) : Ball := ⟨a.p, a.n, 0⟩
def neg (a : Ball) : Ball := ⟨a.n, a.p, a.r⟩
def add (a b : Ball) : Ball :=
  ⟨Nat.add a.p b.p, Nat.add a.n b.n, Nat.add a.r b.r⟩
def sub (a b : Ball) : Ball := add a (neg b)

private def plus (a : Ball) : ℕ := Nat.sub a.p a.n
private def minus (a : Ball) : ℕ := Nat.sub a.n a.p
private def size (a : Ball) : ℕ := Nat.add a.plus a.minus
def mag (a : Ball) : Ball := ⟨Nat.add a.size a.r, 0, 0⟩

private def same (a b : Ball) : ℕ :=
  Nat.add (Nat.mul a.plus b.plus) (Nat.mul a.minus b.minus)
private def opp (a b : Ball) : ℕ :=
  Nat.add (Nat.mul a.plus b.minus) (Nat.mul a.minus b.plus)
private def spread (a b : Ball) : ℕ :=
  Nat.add (Nat.mul a.mag.p b.r) (Nat.mul a.r b.size)

def mul (a b : Ball) : Ball :=
  ⟨Nat.div (same a b) scale, Nat.div (opp a b) scale,
    Nat.add 2 (Nat.div (spread a b) scale)⟩

def inv (a : Ball) : Ball :=
  let sq := Nat.mul scale scale
  let lo := Nat.div sq (Nat.add a.plus a.r)
  let hi := Nat.add (Nat.div sq (Nat.sub a.plus a.r)) 1
  let m := Nat.div (Nat.add lo hi) 2
  ⟨m, 0, Nat.sub hi m⟩

instance : Add Ball := ⟨add⟩
instance : Sub Ball := ⟨sub⟩
instance : Neg Ball := ⟨neg⟩
instance : Mul Ball := ⟨mul⟩

variable {a b : Ball} {x y : ℝ}

theorem scaled_has : a.Has x ↔ |x * scale - ((a.p : ℝ) - a.n)| ≤ (a.r : ℝ) := by
  unfold Has mid rad
  have h : x - ((a.p : ℝ) - a.n) / scale = (x * scale - ((a.p : ℝ) - a.n)) / scale := by
    conv_rhs => rw [sub_div, mul_div_cancel_right₀ _ scale_pos.ne']
  rw [h, abs_div, abs_of_pos scale_pos, div_le_div_iff_of_pos_right scale_pos]

theorem rad_nonneg (a : Ball) : 0 ≤ a.rad := div_nonneg (Nat.cast_nonneg _) scale_pos.le

theorem cut_has (a : Ball) : a.cut.Has a.mid := by
  simp [Has, cut, mid, rad]

theorem Has.pos (ha : a.Has x) (hp : a.pos = true) : 0 < x := by
  have hp' : a.n + a.r < a.p := Nat.blt_eq.mp hp
  have h : (a.n : ℝ) + a.r < a.p := by exact_mod_cast hp'
  apply pos_of_mul_pos_left _ scale_pos.le
  linarith [(abs_le.mp (scaled_has.mp ha)).1]

theorem Has.add (ha : a.Has x) (hb : b.Has y) : (a + b).Has (x + y) := by
  rw [scaled_has]
  change |(x + y) * scale - (((a.p + b.p : ℕ) : ℝ) - (a.n + b.n : ℕ))| ≤
    ((a.r + b.r : ℕ) : ℝ)
  push_cast
  rw [show (x + y) * scale - ((a.p + (b.p : ℝ)) - (a.n + (b.n : ℝ))) =
    (x * scale - (a.p - (a.n : ℝ))) + (y * scale - (b.p - (b.n : ℝ))) by ring]
  exact (abs_add_le _ _).trans (add_le_add (scaled_has.mp ha) (scaled_has.mp hb))

theorem Has.neg (ha : a.Has x) : (-a).Has (-x) := by
  rw [scaled_has]
  change |(-x) * scale - ((a.n : ℝ) - a.p)| ≤ (a.r : ℝ)
  rw [show (-x) * scale - ((a.n : ℝ) - a.p) = -(x * scale - (a.p - (a.n : ℝ))) by ring,
    abs_neg]
  exact scaled_has.mp ha

theorem Has.sub (ha : a.Has x) (hb : b.Has y) : (a - b).Has (x - y) := by
  rw [sub_eq_add_neg x]
  exact ha.add hb.neg

private theorem parts (a : Ball) :
    (a.plus : ℝ) - a.minus = (a.p : ℝ) - a.n ∧ (a.size : ℝ) = |(a.p : ℝ) - a.n| := by
  change (((a.p - a.n : ℕ) : ℝ) - (a.n - a.p : ℕ) = (a.p : ℝ) - a.n) ∧
    ((((a.p - a.n) + (a.n - a.p) : ℕ) : ℝ) = |(a.p : ℝ) - a.n|)
  rw [Nat.cast_add]
  rcases le_total a.n a.p with h | h
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    simp
  · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    constructor <;> ring

private theorem mag_size (a : Ball) : (a.mag.p : ℝ) = |(a.p : ℝ) - a.n| + a.r := by
  change ((a.size + a.r : ℕ) : ℝ) = _
  rw [Nat.cast_add, (parts a).2]

private theorem scaled_mag (ha : a.Has x) : |x * scale| ≤ (a.mag.p : ℝ) := by
  rw [mag_size, add_comm]
  simpa only [sub_add_cancel] using
    (abs_add_le (x * scale - ((a.p : ℝ) - a.n)) (a.p - (a.n : ℝ))).trans
      (add_le_add_left (scaled_has.mp ha) _)

theorem Has.mag (ha : a.Has x) : |x| ≤ a.mag.mid := by
  change |x| ≤ ((a.mag.p : ℝ) - (0 : ℕ)) / scale
  rw [Nat.cast_zero, sub_zero, le_div_iff₀ scale_pos]
  simpa only [abs_mul, abs_of_pos scale_pos] using scaled_mag ha

private theorem floor_bounds (n k : ℕ) (hk : 0 < k) :
    ((n / k : ℕ) : ℝ) * k ≤ n ∧ (n : ℝ) < ((n / k : ℕ) : ℝ) * k + k := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n k
  · exact_mod_cast (Nat.lt_div_mul_add (a := n) hk)

private theorem product_center (a b : Ball) :
    ((a.p : ℝ) - a.n) * ((b.p : ℝ) - b.n) = (same a b : ℝ) - opp a b := by
  rw [← (parts a).1, ← (parts b).1]
  change _ = (((a.plus * b.plus + a.minus * b.minus : ℕ) : ℝ) -
    ((a.plus * b.minus + a.minus * b.plus : ℕ) : ℝ))
  push_cast
  ring

private theorem product_spread (ha : a.Has x) (hb : b.Has y) :
    |x * scale * (y * scale) - ((a.p : ℝ) - a.n) * ((b.p : ℝ) - b.n)| ≤
      (spread a b : ℝ) := by
  change _ ≤ ((a.mag.p * b.r + a.r * b.size : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, (parts b).2]
  apply (abs_sub_le _ (x * scale * (b.p - (b.n : ℝ))) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul (_ - _) _]
  exact add_le_add
    (mul_le_mul (scaled_mag ha) (scaled_has.mp hb) (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (scaled_has.mp ha) (abs_nonneg _))

private theorem product_rounding (a b : Ball) :
    |(same a b : ℝ) - opp a b - (((a * b).p : ℝ) - (a * b).n) * scale| ≤ (scale : ℝ) := by
  change |(same a b : ℝ) - opp a b -
    (((same a b / scale : ℕ) : ℝ) - (opp a b / scale : ℕ)) * scale| ≤ (scale : ℝ)
  have hp := floor_bounds (same a b) scale (by decide)
  have hn := floor_bounds (opp a b) scale (by decide)
  rw [abs_le]
  constructor <;> linarith

private theorem product_radius (a b : Ball) :
    (spread a b : ℝ) + scale ≤ ((a * b).r : ℝ) * scale := by
  change (spread a b : ℝ) + scale ≤ ((2 + spread a b / scale : ℕ) : ℝ) * scale
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith [(floor_bounds (spread a b) scale (by decide)).2]

theorem Has.mul (ha : a.Has x) (hb : b.Has y) : (a * b).Has (x * y) := by
  rw [scaled_has]
  apply le_of_mul_le_mul_right _ scale_pos
  conv_lhs => rhs; rw [← abs_of_pos scale_pos]
  rw [← abs_mul, sub_mul, show x * y * scale * scale = x * scale * (y * scale) by ring]
  have spread_bound := product_spread ha hb
  rw [product_center] at spread_bound
  exact (abs_sub_le _ _ _).trans
    ((add_le_add spread_bound (product_rounding a b)).trans (product_radius a b))

/-- Enclose a closed interval with integral endpoints on the same grid.
When its width is odd, one spare unit lies on the lower side. -/
private theorem bracket {lo hi : ℕ} {z : ℝ} (hl : (lo : ℝ) ≤ z) (hh : z ≤ hi) :
    |z - (((lo + hi) / 2 : ℕ) : ℝ)| ≤ ((hi - (lo + hi) / 2 : ℕ) : ℝ) := by
  have hm : (((lo + hi) / 2 : ℕ) : ℝ) * 2 ≤ (lo : ℝ) + hi := by
    exact_mod_cast Nat.div_mul_le_self (lo + hi) 2
  have hm' : (lo + hi) / 2 ≤ hi := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith
  rw [Nat.cast_sub hm', abs_le]
  constructor <;> linarith

private theorem inverse_bounds {l u : ℕ} (hl : 0 < l) (hx : 0 < x)
    (hlx : (l : ℝ) ≤ x * scale) (hxu : x * scale ≤ (u : ℝ)) :
    ((scale * scale / u : ℕ) : ℝ) ≤ x⁻¹ * scale ∧
    x⁻¹ * scale ≤ ((scale * scale / l + 1 : ℕ) : ℝ) := by
  have hu : 0 < u := Nat.cast_pos.mp ((mul_pos hx scale_pos).trans_le hxu)
  have lower := (floor_bounds (scale * scale) u hu).1
  have upper := (floor_bounds (scale * scale) l hl).2
  rw [Nat.cast_mul] at lower upper
  rw [inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ scale_pos
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxu (Nat.cast_nonneg _)).trans lower
  · apply (div_le_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ scale_pos
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hlx (Nat.cast_nonneg _))
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact upper.le

theorem Has.inv (ha : a.Has x) (hp : a.pos = true) : a.inv.Has x⁻¹ := by
  have hn : a.n + a.r < a.p := Nat.blt_eq.mp hp
  have hpr : a.r < a.plus := by
    change a.r < a.p - a.n
    omega
  have hplus : (a.plus : ℝ) = (a.p : ℝ) - a.n := Nat.cast_sub (by omega : a.n ≤ a.p)
  have h := abs_le.mp (scaled_has.mp ha)
  have hl : ((a.plus - a.r : ℕ) : ℝ) ≤ x * scale := by
    rw [Nat.cast_sub hpr.le, hplus]
    linarith
  have hu : x * scale ≤ ((a.plus + a.r : ℕ) : ℝ) := by
    rw [Nat.cast_add, hplus]
    linarith
  have hb := inverse_bounds (Nat.sub_pos_of_lt hpr) (ha.pos hp) hl hu
  rw [scaled_has, show a.inv.n = 0 by rfl, Nat.cast_zero, sub_zero]
  exact bracket hb.1 hb.2

end Ball
end SAIF
