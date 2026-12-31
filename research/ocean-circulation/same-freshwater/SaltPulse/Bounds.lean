import SaltPulse.Pulses

/-!
# Sharp bounds without knowing the shape of the pulse

Fix a tilt z. The weighted duration is ∫ (z² + q(t)) dt. Under constant
input v² the corresponding cost per unit state increase is
(z² + v²)/(D(x) + v²). This fraction is monotone in v² for each x.
The cheaper clock bounds the maximum progress and the more expensive one
bounds the minimum progress. The two clocks exchange roles at |x| = z.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

def price (v z x : ℝ) : ℝ := (z^2 + v^2) * delay v x

def cheap (b k z x : ℝ) : ℝ := min (price b z x) (price k z x)

def dear (b k z x : ℝ) : ℝ := max (price b z x) (price k z x)

variable {b k v z W R : ℝ} {x q : ℝ → ℝ}

theorem price_cont (hv : 0 < v) (z : ℝ) : Continuous (price v z) :=
  continuous_const.mul (delay_cont hv)

theorem price_pos (hv : 0 < v) (z x : ℝ) : 0 < price v z x :=
  mul_pos (by positivity) (delay_pos hv x)

theorem price_exact (hv : 0 < v) (z x : ℝ) :
    price v z x * (D x + v^2) = z^2 + v^2 := by
  rw [price,delay,mul_assoc,one_div,inv_mul_cancel₀ (den_pos hv x).ne',mul_one]

/-- Every intermediate level satisfies both inequalities, by affinity in the level. -/
theorem envelope (hb : 0 < b) (hk : b < k) (z x : ℝ) {a : ℝ}
    (h : a ∈ Icc (b^2) (k^2)) :
    cheap b k z x * (D x + a) ≤ z^2 + a ∧ z^2 + a ≤ dear b k z x * (D x + a) := by
  have K := hb.trans hk
  have Lb : cheap b k z x * (D x + b^2) ≤ z^2 + b^2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (den_pos hb x).le).trans_eq (price_exact hb z x)
  have Lk : cheap b k z x * (D x + k^2) ≤ z^2 + k^2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (den_pos K x).le).trans_eq (price_exact K z x)
  have Ub : z^2 + b^2 ≤ dear b k z x * (D x + b^2) :=
    (price_exact hb z x).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (den_pos hb x).le)
  have Uk : z^2 + k^2 ≤ dear b k z x * (D x + k^2) :=
    (price_exact K z x).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (den_pos K x).le)
  constructor
  · rcases le_total (cheap b k z x) 1 with l|l
    · nlinarith only [Lb,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.1)]
    · nlinarith only [Lk,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.2)]
  · rcases le_total (dear b k z x) 1 with l|l
    · nlinarith only [Uk,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.2)]
    · nlinarith only [Ub,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.1)]

/-- The measured exposure supplies the same upper and lower comparison
quantity, for any tilt. -/
theorem compare_clocks (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x) (z : ℝ) :
    let cost := W*(z^2+b^2) + R*(z^2+k^2)
    primitive (cheap b k z) (x (W+R)) - primitive (cheap b k z) (-1) ≤ cost ∧
    cost ≤ primitive (dear b k z) (x (W+R)) - primitive (dear b k z) (-1) := by
  have L : Continuous (cheap b k z) := (price_cont hb z).min (price_cont (hb.trans hk) z)
  have U : Continuous (dear b k z) := (price_cont hb z).max (price_cont (hb.trans hk) z)
  have cont := h.ac.continuousOn
  have J {g : ℝ → ℝ} (hg : Continuous g) :
      IntervalIntegrable (fun t => g (x t)*(D (x t)+q t)) volume 0 (W+R) :=
    ((D_cont.comp_continuousOn cont).intervalIntegrable.add a.integrable).continuousOn_mul
      (hg.comp_continuousOn cont)
  have C : IntervalIntegrable (fun t => z^2 + q t) volume 0 (W+R) :=
    intervalIntegrable_const.add a.integrable
  have I : (∫ t in (0:ℝ)..(W+R), z^2 + q t) = W*(z^2+b^2) + R*(z^2+k^2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const a.integrable,
      intervalIntegral.integral_const,smul_eq_mul,← dose,a.exposure]
    ring
  have left := intervalIntegral.integral_mono_on hT (J L) C
    (fun t ht => (envelope hb hk z (x t) (a.bounds t ht)).1)
  have right := intervalIntegral.integral_mono_on hT C (J U)
    (fun t ht => (envelope hb hk z (x t) (a.bounds t ht)).2)
  have H (g : ℝ → ℝ) (hg : Continuous g) := h.clock hg
    (show (0:ℝ) ∈ Icc 0 (W+R) from ⟨le_rfl,hT⟩) (show W+R ∈ Icc 0 (W+R) from ⟨hT,le_rfl⟩)
  rw [← H _ L,I,h.start] at left
  rw [← H _ U,I,h.start] at right
  exact ⟨left,right⟩

private theorem by_region (hb : 0 < b) (hk : b < k) {u : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1) :
    (|u| ≤ z → price k z u ≤ price b z u) ∧
    (z ≤ |u| → price b z u ≤ price k z u) := by
  have K := hb.trans hk
  have hbk : 0 ≤ k^2-b^2 := by nlinarith
  have d := D_eq (x:=u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simp only [price,delay,mul_one_div]
  constructor
  · intro l
    apply (div_le_div_iff₀ (den_pos K u) (den_pos hb u)).mpr
    have H : 0 ≤ z^2 - D u := by
      rw [d,←sq_abs u]
      nlinarith [abs_nonneg u]
    nlinarith only [mul_nonneg H hbk]
  · intro l
    apply (div_le_div_iff₀ (den_pos hb u) (den_pos K u)).mpr
    have H : 0 ≤ D u - z^2 := by
      rw [d,←sq_abs u]
      nlinarith [hz.1]
    nlinarith only [mul_nonneg H hbk]

private theorem span {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hz : z ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f)
    (inner : ∀ t ∈ Icc (-1:ℝ) 1, |t| ≤ z → f t = price v z t)
    (outer : ∀ t ∈ Icc (-1:ℝ) 1, z ≤ |t| → f t = price u z t) :
    primitive f 1 - primitive f (-1) =
      2 * (travel u 1 - travel u z) * (z^2+u^2) + 2 * travel v z * (z^2+v^2) := by
  have h {w : ℝ} (hw : 0 < w) {a c : ℝ} (h₁ : a ∈ Icc (-4:ℝ) 4)
      (h₂ : c ∈ Icc (-4:ℝ) 4) (hac : a ≤ c)
      (e : EqOn f (price w z) (Icc a c)) :
      primitive f c - primitive f a = (z^2+w^2)*(travel w c - travel w a) := by
    rw [← P_eq hw h₁,← P_eq hw h₂]
    unfold primitive P
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _),intervalIntegral.integral_congr
        (by rwa [uIcc_of_le hac] : EqOn f (price w z) (uIcc a c))]
    unfold price primitive
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_interval_sub_left ((delay_cont hw).intervalIntegrable _ _)
        ((delay_cont hw).intervalIntegrable _ _)]
  obtain ⟨hz₀,hz₁⟩ := hz
  have l := h hu (a:=-1) (c:=-z) (by norm_num) ⟨by linarith,by linarith⟩ (by linarith)
    (fun t ht => outer t ⟨ht.1,by linarith [ht.2]⟩
      (by linarith [neg_le_abs t,ht.2]))
  have m := h hv (a:=-z) (c:=z) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith) (fun t ht => inner t ⟨by linarith [ht.1],by linarith [ht.2]⟩ (abs_le.mpr ht))
  have r := h hu (a:=z) (c:=1) ⟨by linarith,by linarith⟩ (by norm_num) hz₁
    (fun t ht => outer t ⟨by linarith [ht.1],ht.2⟩ (ht.1.trans (le_abs_self t)))
  rw [travel_neg,travel_neg] at l
  rw [travel_neg] at m
  linarith only [l,m,r]

/-- An upper bound for progress, with the exact residual in the cheaper clock. -/
theorem maximum_progress (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x) (hz : z ∈ Icc (0:ℝ) 1)
    (hw : W = 2*(travel b 1 - travel b z)) :
    let f := primitive (cheap b k z)
    StrictMono f ∧ f (x (W+R)) - f 1 ≤ (R - 2*travel k z)*(z^2+k^2) := by
  have K := hb.trans hk
  have L : Continuous (cheap b k z) := (price_cont hb z).min (price_cont K z)
  have F := span hb K hz L
    (fun _ ht h' => min_eq_right ((by_region hb hk hz ht).1 h'))
    (fun _ ht h' => min_eq_left ((by_region hb hk hz ht).2 h'))
  have M := primitive_strict L fun t => lt_min (price_pos hb z t) (price_pos K z t)
  refine ⟨M,?_⟩
  rw [← hw] at F
  linarith only [F,(compare_clocks hb hk hT a h z).1]

/-- A lower bound in the more expensive clock. Surplus low time is allowed. -/
theorem minimum_progress (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x) (hz : z ∈ Icc (0:ℝ) 1) :
    let f := primitive (dear b k z)
    StrictMono f ∧ (W - 2*travel b z)*(z^2+b^2) +
      (R - 2*(travel k 1 - travel k z))*(z^2+k^2) ≤ f (x (W+R)) - f 1 := by
  have K := hb.trans hk
  have U : Continuous (dear b k z) := (price_cont hb z).max (price_cont K z)
  have F := span K hb hz U
    (fun _ ht h' => max_eq_left ((by_region hb hk hz ht).1 h'))
    (fun _ ht h' => max_eq_right ((by_region hb hk hz ht).2 h'))
  have M := primitive_strict U fun t => (price_pos hb z t).trans_le (le_max_left _ _)
  refine ⟨M,?_⟩
  linarith only [F,(compare_clocks hb hk hT a h z).2]

/-- Strict and non-strict bounds distinguish touching the separatrix from passing it. -/
theorem all_below (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x) (hz : z ∈ Icc (0:ℝ) 1)
    (hw : W = 2*(travel b 1 - travel b z)) :
    (R < 2*travel k z → x (W+R) < 1) ∧ (R ≤ 2*travel k z → x (W+R) ≤ 1) := by
  obtain ⟨M,L⟩ := maximum_progress hb hk hT a h hz hw
  have K := hb.trans hk
  exact ⟨fun hr => M.lt_iff_lt.mp (sub_neg.mp (L.trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (by positivity)))),
    fun hr => M.le_iff_le.mp (sub_nonpos.mp (L.trans
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (by positivity))))⟩

theorem all_reach (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x) (hz : z ∈ Icc (0:ℝ) 1)
    (hw : 2*travel b z ≤ W) :
    (2*(travel k 1 - travel k z) ≤ R → 1 ≤ x (W+R)) ∧
    (2*(travel k 1 - travel k z) < R → 1 < x (W+R)) := by
  obtain ⟨M,H⟩ := minimum_progress hb hk hT a h hz
  have U := (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hw)
    (by positivity : 0 ≤ z^2+b^2))).trans H
  have K := hb.trans hk
  exact ⟨fun hr => M.le_iff_le.mp (sub_nonneg.mp
    ((mul_nonneg (sub_nonneg.mpr hr) (by positivity)).trans U)),
    fun hr => M.lt_iff_lt.mp (sub_pos.mp
      ((mul_pos (sub_pos.mpr hr) (by positivity)).trans_le U))⟩

theorem long_pulse (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x)
    (hw : 2*travel b 1 ≤ W) (hr : 0 ≤ R) : 1 ≤ x (W+R) :=
  (all_reach hb hk hT a h (show (1:ℝ) ∈ Icc 0 1 by norm_num) hw).1 (by linarith)

theorem long_strict (hb : 0 < b) (hk : b < k) (hT : 0 ≤ W+R)
    (a : Admissible b k W R q) (h : Solution (W+R) q x)
    (hw : 2*travel b 1 < W) (hr : 0 ≤ R) : 1 < x (W+R) := by
  obtain ⟨M,H⟩ := minimum_progress hb hk hT a h (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  apply M.lt_iff_lt.mp
  apply sub_pos.mp
  apply lt_of_lt_of_le _ H
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hw) (by positivity))
    (mul_nonneg (by linarith) (by positivity))

#print axioms all_below
#print axioms all_reach
end SaltPulse
