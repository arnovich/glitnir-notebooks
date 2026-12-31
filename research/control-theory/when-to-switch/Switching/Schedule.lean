import Switching.Regime

/-! Switching schedules: guaranteed decay, growth, and the exact minimum stay. -/

namespace Switching
open Real Set Filter Topology

/-- A switched motion. Stay `n` lasts `dwell n`; the push alternates direction at each
switch and the state is continuous across it. -/
structure Motion (K : ℝ) (dwell : ℕ → ℝ) (u v : ℕ → ℝ → ℝ) : Prop where
  even : ∀ n, Even n → Leg K (u n) (v n)
  odd : ∀ n, ¬ Even n → Leg K (v n) (u n)
  joinU : ∀ n, u (n + 1) 0 = u n (dwell n)
  joinV : ∀ n, v (n + 1) 0 = v n (dwell n)

/-- The squared distance from rest, `t` after switch number `n`. -/
def size (u v : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := u n t ^ 2 + v n t ^ 2

/-- Time elapsed before stay `n` begins. -/
def elapsed (dwell : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, dwell i

variable {K : ℝ} {dwell : ℕ → ℝ} {u v : ℕ → ℝ → ℝ}

theorem Motion.bound (hK : 0 ≤ K) (h : Motion K dwell u v) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    size u v n t ≤ exp (2 * (stretch K t - t)) * size u v n 0 := by
  by_cases hn : Even n
  · exact (h.even n hn).bound hK ht
  · have := (h.odd n hn).bound hK ht
    simp only [size]
    linarith

theorem Motion.join (h : Motion K dwell u v) (n : ℕ) :
    size u v (n + 1) 0 = size u v n (dwell n) := by
  simp only [size, h.joinU, h.joinV]

/-- **Slow switching is safe.** If every stay lasts at least `τ`, the size decays at
`rate K τ` for every schedule, up to one fixed factor between switches. -/
theorem slow_switching (hK : 0 ≤ K) {τ : ℝ} (hτ : 0 < τ) (hd : ∀ n, τ ≤ dwell n)
    (h : Motion K dwell u v) :
    (∀ n, size u v n 0 ≤ exp (-(2 * rate K τ * elapsed dwell n)) * size u v 0 0) ∧
    ∀ n, ∀ t ≥ 0, size u v n t ≤ exp (2 * stretch K τ) *
      (exp (-(2 * rate K τ * (elapsed dwell n + t))) * size u v 0 0) := by
  have hs := stretch_nonneg hK hτ.le
  have long {t : ℝ} (ht : τ ≤ t) : stretch K t - t ≤ -(rate K τ * t) := by
    have := stretch_rate hK hτ ht
    have e : rate K τ * t = t - t / τ * stretch K τ := by rw [rate]; field_simp
    linarith
  have at_switch (n : ℕ) :
      size u v n 0 ≤ exp (-(2 * rate K τ * elapsed dwell n)) * size u v 0 0 := by
    induction n with
    | zero => simp [elapsed]
    | succ n ih =>
      rw [h.join]
      calc _ ≤ exp (2 * (stretch K (dwell n) - dwell n)) * size u v n 0 :=
            h.bound hK n (hτ.le.trans (hd n))
        _ ≤ exp (2 * -(rate K τ * dwell n)) *
              (exp (-(2 * rate K τ * elapsed dwell n)) * size u v 0 0) := by
            gcongr
            · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
            · exact long (hd n)
        _ = _ := by
            rw [← mul_assoc, ← exp_add, elapsed, elapsed, Finset.sum_range_succ]
            congr 2; ring
  refine ⟨at_switch, fun n t ht => ?_⟩
  have any : stretch K t - t ≤ stretch K τ - rate K τ * t := by
    rcases le_total τ t with h1 | h1
    · linarith [long h1]
    · have h2 : stretch K t ≤ stretch K τ := arsinh_le_arsinh.mpr (by gcongr)
      have h3 : rate K τ ≤ 1 := by rw [rate]; linarith [div_nonneg hs hτ.le]
      nlinarith
  calc _ ≤ exp (2 * (stretch K t - t)) * size u v n 0 := h.bound hK n ht
    _ ≤ exp (2 * (stretch K τ - rate K τ * t)) *
          (exp (-(2 * rate K τ * elapsed dwell n)) * size u v 0 0) := by
        gcongr
        · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
        · exact at_switch n
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]; congr 2; ring

/-- **A weak push is always safe.** For `K ≤ 2` no schedule, however fast or irregular,
ever takes the state further from rest than it started. -/
theorem weak_push (hK : 0 ≤ K) (hK2 : K ≤ 2) (hd : ∀ n, 0 ≤ dwell n)
    (h : Motion K dwell u v) : ∀ n, ∀ t ≥ 0, size u v n t ≤ size u v 0 0 := by
  have step (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : size u v n t ≤ size u v n 0 := by
    refine (h.bound hK n ht).trans (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_)
    rw [exp_le_one_iff]
    have : stretch K t ≤ t := by
      rw [stretch, ← arsinh_sinh t, arsinh_sinh, ← arsinh_sinh t, arsinh_le_arsinh, arsinh_sinh]
      exact (by nlinarith : K * t / 2 ≤ t).trans (self_le_sinh_iff.mpr ht)
    linarith
  have at_switch (n : ℕ) : size u v n 0 ≤ size u v 0 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [h.join]; exact (step n (hd n)).trans ih
  exact fun n t ht => (step n ht).trans (at_switch n)

/-- **Fast switching can grow.** Whenever `sinh τ < K τ / 2`, switching every `τ` from
one explicit start multiplies the size by the same factor above one, for ever. -/
theorem fast_switching {τ : ℝ} (hτ : 0 < τ) (hfast : sinh τ < K * τ / 2)
    (h : Motion K (fun _ => τ) u v) (hu : u 0 0 = 1) (hv : v 0 0 = exp (stretch K τ)) :
    (∀ n, size u v (2 * n) 0 = exp (4 * (stretch K τ - τ)) ^ n * size u v 0 0) ∧
    0 < stretch K τ - τ ∧ Tendsto (fun n => size u v (2 * n) 0) atTop atTop := by
  set α := stretch K τ with hα
  have hs : K * τ = 2 * sinh α := by rw [hα, stretch, sinh_arsinh]; ring
  have hgap : 0 < α - τ := by
    rw [sub_pos, hα, stretch]
    calc τ = arsinh (sinh τ) := (arsinh_sinh τ).symm
      _ < _ := arsinh_lt_arsinh.mpr hfast
  have e : exp α * exp (-α) = 1 := by rw [← exp_add]; simp
  have hs' : K * τ = exp α - exp (-α) := by rw [hs, sinh_eq]; ring
  let g := exp (2 * (α - τ))
  have hg : g = exp (-τ) ^ 2 * exp α ^ 2 := by
    simp only [g]; rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have two (n : ℕ) : u (2 * n) 0 = g ^ n ∧ v (2 * n) 0 = g ^ n * exp α := by
    induction n with
    | zero => simp [hu, hv]
    | succ n ih =>
      obtain ⟨a1, b1⟩ := (h.even (2 * n) (even_two_mul n)).formula τ hτ.le
      obtain ⟨a2, b2⟩ := (h.odd (2 * n + 1) (by simp)).formula τ hτ.le
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h.joinU, h.joinV, b2, a2, h.joinU, h.joinV,
        a1, b1, ih.1, ih.2, hs', hg]
      constructor
      · linear_combination (-(exp (-τ) ^ 2) * (exp (-τ) ^ 2 * exp α ^ 2) ^ n) * e
      · linear_combination (exp (-τ) ^ 2 * (exp (-τ) ^ 2 * exp α ^ 2) ^ n * (exp (-α) - 2 * exp α)) * e
  have sz (n : ℕ) : size u v (2 * n) 0 = exp (4 * (α - τ)) ^ n * size u v 0 0 := by
    have hg4 : exp (4 * (α - τ)) = g ^ 2 := by
      simp only [g]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    simp only [size, (two n).1, (two n).2, hu, hv, hg4]
    ring
  refine ⟨sz, hgap, ?_⟩
  simp only [sz]
  refine Tendsto.atTop_mul_const ?_ (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_exp_iff.mpr (by linarith)))
  simp only [size, hu]
  positivity

/-- **The minimum safe stay.** For `K > 2` one positive time separates the two cases. -/
theorem threshold (hK : 2 < K) : ∃ T > 0, ∀ τ > 0,
    (K * τ / 2 ≤ sinh τ ↔ T ≤ τ) ∧ (sinh τ < K * τ / 2 ↔ τ < T) := by
  let f := fun t => sinh t - K * t / 2
  have hf : Continuous f := by fun_prop
  -- near zero the line is above sinh
  have hsmall : ∃ a > 0, f a < 0 := by
    have hd : HasDerivAt f (1 - K / 2) 0 := by
      have := (hasDerivAt_sinh 0).fun_sub (((hasDerivAt_id (0:ℝ)).const_mul K).div_const 2)
      simpa [f] using this
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx))
    obtain ⟨a, ha, ha0⟩ := ((hlim.eventually_lt_const (by linarith : 1 - K / 2 < 0)).and
      self_mem_nhdsWithin).exists
    refine ⟨a, ha0, ?_⟩
    simp only [zero_add, f, sinh_zero, mul_zero, zero_div, sub_zero, smul_eq_mul] at ha
    simp only [f]
    have ha0' : 0 < a := ha0
    by_contra hc
    exact absurd ha (not_lt.mpr (mul_nonneg (inv_nonneg.mpr ha0'.le) (not_lt.mp hc)))
  obtain ⟨a, ha, hfa⟩ := hsmall
  -- far out sinh is above the line
  have hbig : 0 ≤ f (2 * K) := by
    have h1 : (2 * K) ^ 2 / 2 + 2 * K + 1 ≤ exp (2 * K) := by
      have := quadratic_le_exp_of_nonneg (x := 2 * K) (by linarith); linarith
    have h2 : exp (-(2 * K)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    simp only [f, sinh_eq]
    nlinarith
  have mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (h : K * s / 2 ≤ sinh s) :
      K * t / 2 ≤ sinh t := by
    calc K * t / 2 = t / s * (K * s / 2) := by field_simp
      _ ≤ t / s * sinh s := by gcongr; exact div_nonneg (hs.le.trans hst) hs.le
      _ ≤ sinh (t / s * s) := sinh_scale ((one_le_div hs).mpr hst) hs.le
      _ = _ := by rw [div_mul_cancel₀ _ hs.ne']
  have hab : a ≤ 2 * K := by
    by_contra hc
    have := mono (by linarith : (0:ℝ) < 2 * K) (not_le.mp hc).le (by simpa [f] using hbig)
    simp only [f] at hfa; linarith
  obtain ⟨T, ⟨hT1, hT2⟩, hT⟩ := intermediate_value_Icc hab hf.continuousOn ⟨hfa.le, hbig⟩
  have hT0 : 0 < T := ha.trans_le hT1
  have hTe : sinh T = K * T / 2 := by simp only [f] at hT; linarith
  have strict {τ : ℝ} (hτ : 0 < τ) (h : τ < T) : sinh τ < K * τ / 2 := by
    have hw : 0 < 1 - τ / T := by rw [sub_pos, div_lt_one hT0]; exact h
    have hc := sinh_strictConvex.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT0.le) hT0.ne
      hw (by positivity : 0 < τ / T) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sinh_zero] at hc
    rw [div_mul_cancel₀ _ hT0.ne', hTe] at hc
    calc _ < _ := hc
      _ = _ := by field_simp
  refine ⟨T, hT0, fun τ hτ => ⟨⟨fun h => ?_, fun h => mono hT0 h hTe.ge⟩,
    ⟨fun h => ?_, strict hτ⟩⟩⟩
  · by_contra hc; exact absurd h (not_le.mpr (strict hτ (not_le.mp hc)))
  · by_contra hc; exact absurd h (not_lt.mpr (mono hT0 (not_lt.mp hc) hTe.ge))

/-- Every schedule and start has a motion. -/
theorem motion_exists (K : ℝ) (dwell : ℕ → ℝ) (u₀ v₀ : ℝ) :
    ∃ u v, Motion K dwell u v ∧ u 0 0 = u₀ ∧ v 0 0 = v₀ := by
  let after (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    (exp (-t) * (p.1 + K * t * p.2), exp (-t) * p.2)
  let run (n : ℕ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
    if Even n then after t p else (after t p.swap).swap
  let s : ℕ → ℝ × ℝ := fun n => Nat.rec (u₀, v₀) (fun n p => run n p (dwell n)) n
  have zero (n : ℕ) (p : ℝ × ℝ) : run n p 0 = p := by
    simp only [run, after]; split_ifs <;> simp
  refine ⟨fun n t => (run n (s n) t).1, fun n t => (run n (s n) t).2,
    ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_, fun n => ?_⟩, ?_, ?_⟩
  · simpa only [run, after, hn, ite_true] using leg_exists K (s n).1 (s n).2
  · simpa only [run, after, hn, ite_false, Prod.fst_swap, Prod.snd_swap] using leg_exists K (s n).2 (s n).1
  · simp only [zero]; rfl
  · simp only [zero]; rfl
  · simp only [zero]; rfl
  · simp only [zero]; rfl

theorem exp_ratio (p q : ℕ) (hq : q ≠ 0) : exp ((p : ℝ) / q) ^ q = exp 1 ^ p := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [← exp_nat_mul, ← exp_nat_mul]
  congr 1
  field_simp

set_option maxRecDepth 4000 in
/-- With a push of 3 the minimum safe stay lies between 1.62 and 1.63. -/
theorem push_three : sinh (81 / 50) < 3 * (81 / 50) / 2 ∧
    3 * (163 / 100) / 2 < sinh (163 / 100) := by
  constructor
  · have h : exp (81 / 50) < 5.054 := by
      have p := exp_ratio 81 50 (by norm_num)
      push_cast at p
      refine lt_of_pow_lt_pow_left₀ 50 (by norm_num) ?_
      rw [p]
      exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)).trans (by norm_num)
    have h' : (5.054 : ℝ)⁻¹ < exp (-(81 / 50)) := by
      rw [exp_neg]; exact inv_strictAnti₀ (exp_pos _) h
    rw [sinh_eq]; norm_num at h h' ⊢; linarith
  · have h : 5.1 < exp (163 / 100) := by
      have p := exp_ratio 163 100 (by norm_num)
      push_cast at p
      refine lt_of_pow_lt_pow_left₀ 100 (exp_pos _).le ?_
      rw [p]
      have low : (2.718 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
      exact lt_trans (b := (2.718 : ℝ) ^ 163) (by norm_num)
        (pow_lt_pow_left₀ low (by norm_num) (by norm_num))
    have h' : exp (-(163 / 100)) < (5.1 : ℝ)⁻¹ := by
      rw [exp_neg]; exact inv_strictAnti₀ (by norm_num) h
    rw [sinh_eq]; norm_num at h h' ⊢; linarith

/-- One time separates the safe schedules from the unsafe constant ones. -/
theorem exact_threshold {K : ℝ} (hK : 2 < K) : ∃ T > 0, sinh T = K * T / 2 ∧
    (∀ dwell u v, Motion K dwell u v → (∀ n, T ≤ dwell n) →
      ∀ n, size u v n 0 ≤ size u v 0 0) ∧
    ∀ τ, 0 < τ → τ < T → ∃ u v, Motion K (fun _ => τ) u v ∧
      Tendsto (fun n => size u v (2 * n) 0) atTop atTop := by
  obtain ⟨T, hT, h⟩ := threshold hK
  have hle : K * T / 2 ≤ sinh T := (h T hT).1.mpr le_rfl
  have hge : ¬ sinh T < K * T / 2 := fun hc => lt_irrefl T ((h T hT).2.mp hc)
  -- At the threshold itself the two sides agree, by continuity from below.
  have heq : sinh T = K * T / 2 := by
    refine le_antisymm ?_ hle
    have hs : Tendsto sinh (𝓝[<] T) (𝓝 (sinh T)) :=
      continuous_sinh.continuousAt.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun t => K * t / 2) (𝓝[<] T) (𝓝 (K * T / 2)) :=
      (Continuous.tendsto (by fun_prop) T).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hs hl ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact ((h t ht.1).2.mpr ht.2).le
  refine ⟨T, hT, heq, fun dwell u v m hd n => ?_, fun τ hτ hlt => ?_⟩
  · refine ((slow_switching (by linarith) hT hd m).1 n).trans
      (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_)
    have hs : 0 ≤ elapsed dwell n :=
      Finset.sum_nonneg fun i _ => hT.le.trans (hd i)
    have := mul_nonneg ((rate_nonneg hT).mpr hle) hs
    rw [exp_le_one_iff]
    linarith
  · obtain ⟨u, v, m, hu, hv⟩ := motion_exists K (fun _ => τ) 1
      (exp (stretch K τ))
    exact ⟨u, v, m,
      (fast_switching hτ ((h τ hτ).2.mpr hlt) m hu hv).2.2⟩

/-- With a push of 3 the minimum safe stay lies between 1.62 and 1.63. -/
theorem bracket_three : sinh 1.62 < 3 * 1.62 / 2 ∧ 3 * 1.63 / 2 < sinh 1.63 := by
  have h := push_three
  norm_num at h ⊢
  exact h

end Switching
