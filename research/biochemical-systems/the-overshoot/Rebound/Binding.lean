import Rebound.Global
import Rebound.Overshoot

/-! New binding sites appear in a loop at rest.

`L` sites bind output at rate `on` and release it at rate `off`. This file shows that the
motion exists for all time, stays physical and is the only one, for a wide class of
production laws. It then compares feedback with a constant supply. -/

namespace Rebound
open Set Filter Topology
open scoped RealInnerProductSpace NNReal

/-- Binding and release rates and the number of new sites. -/
structure Sites where
  on : ℝ
  off : ℝ
  size : ℝ
  on_pos : 0 < on
  off_pos : 0 < off
  size_pos : 0 < size

/-- The net binding rate at free output `y` and `c` occupied sites. -/
def Sites.rate (s : Sites) (y c : ℝ) : ℝ := s.on * y * (s.size - c) - s.off * c

/-- The loop at rest receives `s.size` empty sites at time zero. -/
structure Loaded (r : Rates) (F : ℝ → ℝ → ℝ) (s : Sites) (a b : ℝ)
    (x y c z₁ z₂ : ℝ → ℝ) : Prop where
  loop : Loop r F x y c (fun t => s.rate (y t) (c t)) z₁ z₂
  x0 : x 0 = r.δ * r.target
  y0 : y 0 = r.target
  c0 : c 0 = 0
  z₁0 : z₁ 0 = a
  z₂0 : z₂ 0 = b

/-- Concentrations are nonnegative and no more sites are occupied than exist. -/
structure Physical (s : Sites) (x y c z₁ z₂ : ℝ → ℝ) : Prop where
  posx : ∀ t ≥ 0, 0 ≤ x t
  posy : ∀ t ≥ 0, 0 ≤ y t
  posc : ∀ t ≥ 0, 0 ≤ c t
  cap : ∀ t ≥ 0, c t ≤ s.size
  posz₁ : ∀ t ≥ 0, 0 ≤ z₁ t
  posz₂ : ∀ t ≥ 0, 0 ≤ z₂ t

/-- Enough regularity of a production law for motions to exist for all time. -/
structure Regular (F : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ F u v
  growth : ∃ A ≥ 0, ∀ u v, 0 ≤ u → 0 ≤ v → F u v ≤ A * (1 + u + v)
  lipschitz : LocallyLipschitz fun p : ℝ × ℝ => F (max p.1 0) (max p.2 0)

abbrev State := EuclideanSpace ℝ (Fin 5)

theorem Rates.target_pos (r : Rates) : 0 < r.target := div_pos r.μ_pos r.θ_pos

variable {r : Rates} {F : ℝ → ℝ → ℝ} {s : Sites} {a b : ℝ} {x y c z₁ z₂ : ℝ → ℝ}

theorem hasDerivWithinAt_euc {p : ℝ → State} {v : State} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt p v S t ↔ ∀ i, HasDerivWithinAt (fun t => p t i) (v i) S t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i => ?_
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine iff_of_eq (congrArg (HasFDerivWithinAt _ · S t) ?_)
  ext
  simp

/-- The equations as a polynomial of the state, its clamped coordinates and the production. -/
def assemble (r : Rates) (s : Sites) (q : State × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : State :=
  let (p, X, Y, C, U, V, R, f) := q
  !₂[f - r.γ * p 0,
    X - r.δ * p 1 - (s.on * Y * R - s.off * C),
    s.on * Y * R - s.off * C,
    r.μ - r.η * U * V,
    r.θ * Y - r.η * U * V]

theorem assemble_smooth (r : Rates) (s : Sites) : ContDiff ℝ 1 (assemble r s) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [assemble] <;> fun_prop

theorem coordinate (i : Fin 5) : LocallyLipschitz fun p : State => p i :=
  ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)

/-- The equations with every species replaced by its nonnegative part in the products. -/
noncomputable def clamped (r : Rates) (F : ℝ → ℝ → ℝ) (s : Sites) (p : State) : State :=
  assemble r s (p, max (p 0) 0, max (p 1) 0, max (p 2) 0, max (p 3) 0, max (p 4) 0,
    max (s.size - p 2) 0, F (max (p 3) 0) (max (p 4) 0))

theorem clamped_lipschitz (r : Rates) (hF : Regular F) (s : Sites) :
    LocallyLipschitz (clamped r F s) := by
  have pos (i : Fin 5) := (coordinate i).max_const 0
  have room : LocallyLipschitz fun p : State => max (s.size - p 2) 0 :=
    LocallyLipschitz.max_const (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)) 0
  have supply : LocallyLipschitz fun p : State => F (max (p 3) 0) (max (p 4) 0) :=
    hF.lipschitz.comp ((coordinate 3).prodMk (coordinate 4))
  exact (assemble_smooth r s).locallyLipschitz.comp (LocallyLipschitz.id.prodMk ((pos 0).prodMk
    ((pos 1).prodMk ((pos 2).prodMk ((pos 3).prodMk ((pos 4).prodMk (room.prodMk supply)))))))

set_option maxHeartbeats 1000000 in
theorem clamped_growth (r : Rates) (hF : Regular F) (s : Sites) :
    ∃ C ≥ 0, ∀ p, ⟪p, clamped r F s p⟫ ≤ C * (1 + ‖p‖ ^ 2) := by
  obtain ⟨A, hA, grow⟩ := hF.growth
  have := s.on_pos; have := s.off_pos; have := r.μ_pos; have := r.θ_pos
  refine ⟨3 * A + 1 + s.off + s.on * s.size ^ 2 + r.μ + r.θ, by positivity, fun p => ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [clamped, assemble, PiLp.inner_apply, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val]
  generalize p 0 = x; generalize p 1 = y; generalize p 2 = c
  generalize p 3 = u; generalize p 4 = v
  set N := 1 + (x ^ 2 + y ^ 2 + c ^ 2 + u ^ 2 + v ^ 2) with hN
  have hU := le_max_right u 0; have hV := le_max_right v 0
  have hY := le_max_right y 0; have hC := le_max_right c 0; have hX := le_max_right x 0
  have hR := le_max_right (s.size - c) 0
  have sq (w : ℝ) : max w 0 ^ 2 ≤ w ^ 2 ∧ w * max w 0 = max w 0 ^ 2 := by
    rcases le_total w 0 with h | h
    · simp [max_eq_right h, sq_nonneg]
    · simp [max_eq_left h, pow_two]
  have hf := grow _ _ hU hV
  have hf0 := hF.nonneg _ _ hU hV
  generalize F (max u 0) (max v 0) = f at *
  obtain ⟨u1, u2⟩ := sq u; obtain ⟨v1, v2⟩ := sq v; obtain ⟨y1, y2⟩ := sq y
  obtain ⟨c1, c2⟩ := sq c; obtain ⟨x1, x2⟩ := sq x
  have cR : c * max (s.size - c) 0 ≤ s.size ^ 2 := by
    rcases le_total (s.size - c) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg s.size]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (2 * c - s.size), sq_nonneg s.size]
  have t1 : f * x ≤ 3 * A * N := by
    have : f * x ≤ f * |x| := by gcongr; exact le_abs_self x
    have : f * |x| ≤ A * (1 + max u 0 + max v 0) * |x| := by gcongr
    have : (1 + max u 0 + max v 0) * |x| ≤ 3 * N := by
      nlinarith [sq_abs x, sq_nonneg (|x| - 1), sq_nonneg (|x| - max u 0),
        sq_nonneg (|x| - max v 0), sq_nonneg y, sq_nonneg c]
    nlinarith [mul_le_mul_of_nonneg_left this hA]
  have t2 : max x 0 * y ≤ N := by
    nlinarith [sq_nonneg (max x 0 - y), sq_nonneg c, sq_nonneg u, sq_nonneg v]
  have t3 : max c 0 * y ≤ N := by
    nlinarith [sq_nonneg (max c 0 - y), sq_nonneg x, sq_nonneg u, sq_nonneg v]
  have t4 : max y 0 * (c * max (s.size - c) 0) ≤ s.size ^ 2 * N := by
    have : max y 0 ≤ N := by
      nlinarith [sq_nonneg (max y 0 - 1), sq_nonneg x, sq_nonneg u, sq_nonneg v, sq_nonneg c]
    calc _ ≤ max y 0 * s.size ^ 2 := by gcongr
      _ ≤ N * s.size ^ 2 := by gcongr
      _ = _ := by ring
  have t5 : u ≤ N := by
    nlinarith [sq_nonneg (u - 1), sq_nonneg x, sq_nonneg y, sq_nonneg v, sq_nonneg c]
  have t6 : max y 0 * v ≤ N := by
    nlinarith [sq_nonneg (max y 0 - v), sq_nonneg x, sq_nonneg u, sq_nonneg c]
  have n1 : 0 ≤ s.on * max (s.size - c) 0 * (y * max y 0) := by rw [y2]; positivity
  have n2 : 0 ≤ s.off * (c * max c 0) := by rw [c2]; positivity
  have n3 : 0 ≤ r.η * max v 0 * (u * max u 0) := by
    have := r.η_pos; rw [u2]; positivity
  have n4 : 0 ≤ r.η * max u 0 * (v * max v 0) := by
    have := r.η_pos; rw [v2]; positivity
  have n5 := mul_nonneg r.γ_pos.le (sq_nonneg x)
  have n6 := mul_nonneg r.δ_pos.le (sq_nonneg y)
  have m3 := mul_le_mul_of_nonneg_left t3 s.off_pos.le
  have m4 := mul_le_mul_of_nonneg_left t4 s.on_pos.le
  have m5 := mul_le_mul_of_nonneg_left t5 r.μ_pos.le
  have m6 := mul_le_mul_of_nonneg_left t6 r.θ_pos.le
  linarith

/-- **The motion exists** for all time and stays physical. -/
theorem loaded_exists (hF : Regular F) (rest : Rest r F a b) (s : Sites) :
    ∃ x y c z₁ z₂, Loaded r F s a b x y c z₁ z₂ ∧ Physical s x y c z₁ z₂ := by
  obtain ⟨C, hC, grow⟩ := clamped_growth r hF s
  obtain ⟨p, h0, hp⟩ := exists_solution (clamped_lipschitz r hF s) hC grow
    !₂[r.δ * r.target, r.target, 0, a, b]
  have d (i : Fin 5) : Moves (fun t => p t i) fun t => clamped r F s (p t) i := fun t ht =>
    (hasDerivWithinAt_euc.mp (hp t ht)) i
  have hon := s.on_pos.le; have hoff := s.off_pos.le; have hη := r.η_pos.le
  have tp := r.target_pos.le
  have M (w : ℝ) : 0 ≤ max w 0 := le_max_right _ _
  have px : ∀ t ≥ 0, 0 ≤ p t 0 := (d 0).stays_nonneg
    (by simpa [h0] using mul_nonneg r.δ_pos.le tp) fun t _ h => by
      have := hF.nonneg _ _ (M (p t 3)) (M (p t 4))
      have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr r.γ_pos.le) h
      simp [clamped, assemble]; linarith
  have py : ∀ t ≥ 0, 0 ≤ p t 1 := (d 1).stays_nonneg (by simpa [h0] using tp) fun t _ h => by
    have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr r.δ_pos.le) h
    have := mul_nonneg hoff (M (p t 2))
    simp only [clamped, assemble, PiLp.toLp_apply, Matrix.cons_val, max_eq_right h]
    linarith [M (p t 0)]
  have pc : ∀ t ≥ 0, 0 ≤ p t 2 := (d 2).stays_nonneg (by simp [h0]) fun t _ h => by
    have := mul_nonneg (mul_nonneg hon (M (p t 1))) (M (s.size - p t 2))
    simp only [clamped, assemble, PiLp.toLp_apply, Matrix.cons_val, max_eq_right h]
    linarith
  have pcap : ∀ t ≥ 0, 0 ≤ s.size - p t 2 :=
    Moves.stays_nonneg (f' := fun t => -clamped r F s (p t) 2)
      (fun t ht => (d 2 t ht).const_sub _) (by simpa [h0] using s.size_pos.le) fun t _ h => by
        have := mul_nonneg hoff (M (p t 2))
        simp only [clamped, assemble, PiLp.toLp_apply, Matrix.cons_val, max_eq_right h]
        linarith
  have pu : ∀ t ≥ 0, 0 ≤ p t 3 := (d 3).stays_nonneg (by simpa [h0] using rest.pos₁.le)
    fun t _ h => by
      simp only [clamped, assemble, PiLp.toLp_apply, Matrix.cons_val, max_eq_right h]
      linarith [r.μ_pos]
  have pv : ∀ t ≥ 0, 0 ≤ p t 4 := (d 4).stays_nonneg (by simpa [h0] using rest.pos₂.le)
    fun t _ h => by
      have := mul_nonneg r.θ_pos.le (M (p t 1))
      simp only [clamped, assemble, PiLp.toLp_apply, Matrix.cons_val, max_eq_right h]
      linarith
  refine ⟨(p · 0), (p · 1), (p · 2), (p · 3), (p · 4),
    ⟨⟨fun t ht => (d 0 t ht).congr_deriv ?_, fun t ht => (d 1 t ht).congr_deriv ?_,
      fun t ht => (d 2 t ht).congr_deriv ?_, fun t ht => (d 3 t ht).congr_deriv ?_,
      fun t ht => (d 4 t ht).congr_deriv ?_⟩, by simp [h0], by simp [h0], by simp [h0],
      by simp [h0], by simp [h0]⟩,
    ⟨px, py, pc, fun t ht => by linarith [pcap t ht], pu, pv⟩⟩ <;>
  simp [clamped, assemble, Sites.rate, max_eq_left (px t ht), max_eq_left (py t ht),
    max_eq_left (pc t ht), max_eq_left (pcap t ht), max_eq_left (pu t ht), max_eq_left (pv t ht)]

/-- Two motions agree on `[0, T]` if a locally Lipschitz law matches production on both. -/
theorem loaded_unique {G : ℝ → ℝ → ℝ} (hG : LocallyLipschitz fun p : ℝ × ℝ => G p.1 p.2)
    {x' y' c' z₁' z₂' : ℝ → ℝ} (h : Loaded r F s a b x y c z₁ z₂)
    (h' : Loaded r F s a b x' y' c' z₁' z₂') {T : ℝ}
    (e : ∀ t ∈ Icc 0 T, F (z₁ t) (z₂ t) = G (z₁ t) (z₂ t))
    (e' : ∀ t ∈ Icc 0 T, F (z₁' t) (z₂' t) = G (z₁' t) (z₂' t)) :
    ∀ t ∈ Icc 0 T, x t = x' t ∧ y t = y' t ∧ c t = c' t ∧ z₁ t = z₁' t ∧ z₂ t = z₂' t := by
  let Φ : State → State := fun p =>
    assemble r s (p, p 0, p 1, p 2, p 3, p 4, s.size - p 2, G (p 3) (p 4))
  have hΦ : LocallyLipschitz Φ := by
    have room : LocallyLipschitz fun p : State => s.size - p 2 :=
      ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
    have supply : LocallyLipschitz fun p : State => G (p 3) (p 4) :=
      hG.comp ((coordinate 3).prodMk (coordinate 4))
    exact (assemble_smooth r s).locallyLipschitz.comp (LocallyLipschitz.id.prodMk
      ((coordinate 0).prodMk ((coordinate 1).prodMk ((coordinate 2).prodMk ((coordinate 3).prodMk
        ((coordinate 4).prodMk (room.prodMk supply)))))))
  have solves {x y c z₁ z₂ : ℝ → ℝ} (h : Loaded r F s a b x y c z₁ z₂)
      (e : ∀ t ∈ Icc 0 T, F (z₁ t) (z₂ t) = G (z₁ t) (z₂ t)) : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => (!₂[x t, y t, c t, z₁ t, z₂ t] : State))
        (Φ !₂[x t, y t, c t, z₁ t, z₂ t]) (Ici 0) t := by
    intro t ht
    rw [hasDerivWithinAt_euc]
    intro i
    fin_cases i
    · exact (h.loop.dx t ht.1).congr_deriv (by simp [Φ, assemble, e t ht])
    · exact (h.loop.dy t ht.1).congr_deriv (by simp [Φ, assemble, Sites.rate])
    · exact (h.loop.dc t ht.1).congr_deriv (by simp [Φ, assemble, Sites.rate])
    · exact (h.loop.dz₁ t ht.1).congr_deriv (by simp [Φ, assemble])
    · exact (h.loop.dz₂ t ht.1).congr_deriv (by simp [Φ, assemble])
  have key := solution_unique hΦ (solves h e) (solves h' e')
    (by simp [h.x0, h.y0, h.c0, h.z₁0, h.z₂0, h'.x0, h'.y0, h'.c0, h'.z₁0, h'.z₂0])
  intro t ht
  have k (i : Fin 5) := congrArg (fun p : State => p i) (key ht)
  exact ⟨by simpa using k 0, by simpa using k 1, by simpa using k 2, by simpa using k 3,
    by simpa using k 4⟩

/-- New sites always cause a shortage at first. -/
theorem Loaded.dips (h : Loaded r F s a b x y c z₁ z₂) : ∃ t ≥ 0, y t < r.target := by
  by_contra no
  push Not at no
  have d := h.loop.dy 0 le_rfl
  have nonneg : 0 ≤ x 0 - r.δ * y 0 - s.rate (y 0) (c 0) := by
    have lim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (d.mono Ioi_subset_Ici_self)
    refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    rw [slope_def_field, h.y0]
    exact div_nonneg (by linarith [no t ht.le]) (by linarith)
  have : 0 < s.on * r.target * s.size :=
    mul_pos (mul_pos s.on_pos r.target_pos) s.size_pos
  rw [h.x0, h.y0, h.c0] at nonneg
  simp only [Sites.rate, sub_zero, mul_zero] at nonneg
  linarith

/-- **Feedback always overshoots.** After new binding sites appear, free output rises
above target at some time, for every law in `Law`, every rate and every number of sites. -/
theorem Loaded.overshoots (h : Loaded r F s a b x y c z₁ z₂) (hF : Law F)
    (rest : Rest r F a b) (phys : Physical s x y c z₁ z₂) : ∃ t ≥ 0, r.target < y t := by
  obtain ⟨t₀, ht₀, dip⟩ := h.dips
  exact h.loop.overshoot hF (by rw [h.z₁0, h.z₂0]; exact rest) phys.posz₂ phys.cap ht₀ dip

/-! ### The same load without feedback -/

theorem hasDerivAt_pos_sq (u : ℝ) : HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun v hv => by simp [max_eq_right (le_of_lt hv)])
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two)
    rw [one_mul, norm_pow, norm_pow]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self v) (abs_nonneg v)
  · rw [max_eq_left h.le]
    exact ((hasDerivAt_pow 2 u).congr_deriv (by simp)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun v hv => by simp [max_eq_left (le_of_lt hv)])

/-- The number of sites occupied when free output is at target. -/
noncomputable def Sites.held (s : Sites) (r : Rates) : ℝ :=
  s.on * r.target * s.size / (s.on * r.target + s.off)

/-- Two quantities that only push each other up through a bounded coupling. -/
theorem cooperative {d m k R L : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hRL : R ≤ L) (e g : ℝ) :
    2 * max e 0 * (-d * e - (k * R * e - m * g)) + 2 * max g 0 * (k * R * e - m * g) ≤
      (m + k * L) * (max e 0 ^ 2 + max g 0 ^ 2) := by
  have hE := le_max_right e 0; have hG := le_max_right g 0
  have e1 : max e 0 * e = max e 0 ^ 2 := by
    rcases le_total e 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, pow_two]
  have g1 : max g 0 * g = max g 0 ^ 2 := by
    rcases le_total g 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h, pow_two]
  have eg : max e 0 * g ≤ max e 0 * max g 0 := by gcongr; exact le_max_left _ _
  have ge : max g 0 * e ≤ max g 0 * max e 0 := by gcongr; exact le_max_left _ _
  have kR : 0 ≤ k * R := by positivity
  have kRL : k * R ≤ k * L := by gcongr
  generalize max e 0 = E at *
  generalize max g 0 = G at *
  have a1 := mul_le_mul_of_nonneg_left eg hm
  have a2 := mul_le_mul_of_nonneg_left ge kR
  have a3 : 2 * (E * G) ≤ E ^ 2 + G ^ 2 := by nlinarith [sq_nonneg (E - G)]
  have a4 := mul_le_mul_of_nonneg_left a3 hm
  have a5 := mul_le_mul_of_nonneg_left a3 kR
  have a6 := mul_le_mul_of_nonneg_right kRL (add_nonneg (sq_nonneg E) (sq_nonneg G))
  have a7 : 0 ≤ (d + k * R) * E ^ 2 := by positivity
  have a8 : 0 ≤ m * G ^ 2 := by positivity
  linear_combination a4 + a5 + a6 + 2 * a1 + 2 * a2 + 2 * a7 + 2 * a8 - 2 * (d + k * R) * e1 -
    2 * m * g1

/-- **A constant supply never overshoots.** With production fixed at its resting value, the
same load never lifts free output above target, and the lost area is at most the amount the
sites hold at target, divided by the loss rate of the output. -/
theorem Loaded.steady_supply (h : Loaded r (fun _ _ => r.γ * (r.δ * r.target)) s a b x y c z₁ z₂)
    (phys : Physical s x y c z₁ z₂) : ∀ t ≥ 0,
      y t ≤ r.target ∧ c t ≤ s.held r ∧ -(s.held r / r.δ) ≤ area r y t := by
  have on := s.on_pos; have off := s.off_pos; have size := s.size_pos; have tp := r.target_pos
  -- The precursor does not move.
  have flat : ∀ t ≥ 0, x t = r.δ * r.target := by
    have m : Moves (fun t => x t - r.δ * r.target) fun t => -r.γ * (x t - r.δ * r.target) :=
      fun t ht => ((h.loop.dx t ht).sub_const _).congr_deriv (by ring)
    have lo := m.stays_nonneg (by simp [h.x0]) fun t _ e =>
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr r.γ_pos.le) e
    have hi := m.neg.stays_nonneg (by simp [h.x0]) fun t _ e => by
      nlinarith [r.γ_pos]
    exact fun t ht => by linarith [lo t ht, hi t ht]
  set m := s.on * r.target + s.off with hm
  have mpos : 0 < m := by positivity
  have hs : m * s.held r = s.on * r.target * s.size := by
    rw [Sites.held, ← hm]; field_simp
  let V := fun t => max (y t - r.target) 0 ^ 2 + max (c t - s.held r) 0 ^ 2
  have dV : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V
      (2 * max (y t - r.target) 0 * (x t - r.δ * y t - s.rate (y t) (c t)) +
        2 * max (c t - s.held r) 0 * s.rate (y t) (c t)) (Ici 0) t := fun t ht =>
    ((hasDerivAt_pos_sq _).comp_hasDerivWithinAt t ((h.loop.dy t ht).sub_const _)).add
      ((hasDerivAt_pos_sq _).comp_hasDerivWithinAt t ((h.loop.dc t ht).sub_const _))
  set K := m + s.on * s.size with hK
  have small : ∀ t ∈ Ici (0 : ℝ), 2 * max (y t - r.target) 0 *
      (x t - r.δ * y t - s.rate (y t) (c t)) +
        2 * max (c t - s.held r) 0 * s.rate (y t) (c t) ≤ K * V t := fun t ht => by
    have room : 0 ≤ s.size - c t := by linarith [phys.cap t ht]
    have room' : s.size - c t ≤ s.size := by linarith [phys.posc t ht]
    have split : s.rate (y t) (c t) =
        s.on * (s.size - c t) * (y t - r.target) - m * (c t - s.held r) := by
      rw [Sites.rate, mul_sub m, hs, hm]; ring
    simp only [V]
    rw [flat t ht, split]
    have := cooperative r.δ_pos.le mpos.le on.le room room' (y t - r.target) (c t - s.held r)
    calc _ = _ := by ring
      _ ≤ _ := this
  have fade : Moves (fun t => -(V t * Real.exp (-K * t))) fun t =>
      -((2 * max (y t - r.target) 0 * (x t - r.δ * y t - s.rate (y t) (c t)) +
        2 * max (c t - s.held r) 0 * s.rate (y t) (c t) - K * V t) * Real.exp (-K * t)) :=
    fun t ht => ((dV t ht).mul ((((hasDerivAt_id t).const_mul (-K)).exp).hasDerivWithinAt)).neg.congr_deriv
      (by simp only [id]; ring)
  have heldpos : 0 ≤ s.held r := by unfold Sites.held; positivity
  have none : ∀ t ≥ 0, V t = 0 := fun t ht => by
    have g := fade.grows (s := 0) le_rfl (fun u hu => by
      have := mul_nonneg (sub_nonneg.mpr (small u hu)) (Real.exp_pos (-K * u)).le
      linarith) t ht
    have v0 : V 0 = 0 := by simp [V, h.y0, h.c0, heldpos]
    rw [v0] at g
    have e := Real.exp_pos (-K * t)
    have vn : 0 ≤ V t := by positivity
    nlinarith
  intro t ht
  have v := none t ht
  have ey : max (y t - r.target) 0 = 0 := by
    have := sq_nonneg (max (c t - s.held r) 0)
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simp only [V] at v; linarith) (sq_nonneg _))
  have ec : max (c t - s.held r) 0 = 0 := by
    have := sq_nonneg (max (y t - r.target) 0)
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simp only [V] at v; linarith) (sq_nonneg _))
  have hy : y t ≤ r.target := by linarith [max_eq_right_iff.mp ey]
  have hc : c t ≤ s.held r := by linarith [max_eq_right_iff.mp ec]
  refine ⟨hy, hc, ?_⟩
  -- Output plus occupied sites changes only through the shortage.
  have sub : Icc 0 t ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have total : Moves (fun t => y t + c t) fun t => -r.δ * (y t - r.target) := fun u hu =>
    ((h.loop.dy u hu).add (h.loop.dc u hu)).congr_deriv (by simp only [flat u hu]; ring)
  have eq : -r.δ * area r y t = y t + c t - (y 0 + c 0) := by
    rw [area, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (total.continuousOn.mono sub)
      (fun u hu => (total u hu.1.le).mono fun w hw => hu.1.le.trans (le_of_lt hw)) ?_
    exact (continuousOn_const.mul ((h.loop.dy.continuousOn.mono sub).sub
      continuousOn_const)).intervalIntegrable_of_Icc ht
  rw [h.y0, h.c0] at eq
  rw [← neg_div, div_le_iff₀ r.δ_pos]
  linarith

end Rebound
