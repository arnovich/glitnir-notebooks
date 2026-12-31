module

public import Bridge.Charges

/-!
# The early ACP pool stays small

The early FabB reactions have the same malonyl factor. After separating
this factor, each stage is a monotone function of its own substrate.
An upper bound on the entering rate gives an invariant upper bound on
the substrate and hence on the outgoing rate. The proof never divides
by malonyl-ACP, which starts at zero.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set Filter Topology

/-- All free elongation intermediates through length fourteen.
The unused 10u species is proved to remain zero separately. -/
def early (x : X) :=
  x a4 + x a6 + x a8 + x a10 + x a12 + x a14 + x u12 + x u14

/-- These coordinates are unaffected by all 79 downstream columns. -/
def earlySlot : Species → Prop
  | fabH | fabB | u10 | a4 | a6 | a8 | a10 | a12 | a14 | u12 | u14 => True
  | _ => False

theorem early_axis {i : Species} (hi : earlySlot i) (x : X) :
    system 0 (coord i) x = upstream (coord i) x := by
  have off (j : Species) (hj : ¬ earlySlot j) : coord i j = 0 :=
    ite_eq_right (by rintro rfl; contradiction)
  have hb (j : Fin 6) : ((siteB j).src.substrates.map (coord i)).sum = 0 := by
    fin_cases j <;> simp [siteB, Origin.substrates, off a16 id, off u16 id, off a18 id, off u18 id]
  have hc (j : Fin 7) : ((siteC j).src.substrates.map (coord i)).sum = 0 := by
    fin_cases j <;> simp [siteC, Origin.substrates, off a16 id, off u16 id, off u20 id, off u18 id]
  have hr (o : Origin) : (o.returns.map (coord i)).sum = 0 := by
    cases o <;> simp [Origin.returns, off acp id]
  simp only [system, downstream, transferB, transferC, makePL, dilute, bind_value,
    step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb, hc, hr,
    off freeB id, off freeC id, off (b _) id, off (c _) id, off (lpa _) id,
    off (pa _) id, off (pl _) id, add_zero, sub_zero, zero_mul, Finset.sum_const_zero]

variable {T : ℝ} {z : ℝ → X} {t : ℝ} {x : X}

theorem Phase.early_constants (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T) :
    z t u10 = 0 ∧ z t fabH = start fabH ∧ z t fabB = start fabB := by
  have eq (i : Species) (hi : earlySlot i) (h : ∀ y, upstream (coord i) y = 0) :
      z t i = start i := by
    simpa only [total_coord, h0] using hz.conserved le_rfl (coord i)
      (fun y => (early_axis hi y).trans (h y)) t ht
  refine ⟨eq u10 trivial ?_, eq fabH trivial ?_, eq fabB trivial ?_⟩
  all_goals intro y; simp [upstream, step, elongate, coord]

/-- The nonnegative factor shared by all FabB rates. -/
def malFactor (x : X) := x mal / (2.5 + x mal)

def fabCapacity (s : ℝ) := 10 * start fabB * s

def stageCap (s q : ℝ) := 2.5 * q / (fabCapacity s - q)

theorem malFactor_nonneg (hx : 0 ≤ x) : 0 ≤ malFactor x :=
  div_nonneg (hx mal) (add_nonneg (by norm_num) (hx mal))

theorem initiation_upper (hx : 0 ≤ x) (hh : x fabH = start fabH) :
    initiation x ≤ 9.84 * malFactor x := by
  have hm : 0 ≤ x mal := hx mal
  have ha : 0 < acetyl := by norm_num [acetyl]
  rw [initiation, bi, hh, malFactor, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num [acetyl, start]
  linarith only [hm, sq_nonneg (x mal)]

theorem elongation_factor (hx : 0 ≤ x) (hb : x fabB = start fabB) (i : Species) (s : ℝ) :
    elongation i s x = (fabCapacity s * x i / (2.5 + x i)) * malFactor x := by
  have hm : 0 < 2.5 + x mal := add_pos_of_pos_of_nonneg (by norm_num) (hx mal)
  have hi : 0 < 2.5 + x i := add_pos_of_pos_of_nonneg (by norm_num) (hx i)
  rw [elongation, bi, hb, malFactor, fabCapacity,
    show 2.5 * 2.5 + x i * 2.5 + x mal * 2.5 + x i * x mal =
      (2.5 + x i) * (2.5 + x mal) by ring]
  field_simp

/-- A scalar upper barrier. Vanishing velocity on the boundary is allowed. -/
theorem stage_barrier {f q : ℝ → ℝ} {c : ℝ}
    (h0 : f 0 ≤ c) (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (q s) (Icc 0 T) s)
    (hs : ∀ s ∈ Icc 0 T, c ≤ f s → q s ≤ 0) (ht : t ∈ Icc 0 T) : f t ≤ c := by
  have line (ε : ℝ) (hε : 0 < ε) : f t ≤ c + t * ε := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := q)
      (B := fun s => c + s * ε) (B' := fun _ => ε)
      (fun s h => (hd s h).continuousWithinAt)
      (fun s h => (hd s (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (right_window h))
      (by simpa using h0) (fun _ => (hasDerivAt_mul_const ε).const_add c) ?_ ht
    intro s h he
    exact lt_of_le_of_lt (hs s (Ico_subset_Icc_self h)
      (he.symm ▸ le_add_of_nonneg_right (mul_nonneg h.1 hε.le))) hε
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  have hc : ContinuousWithinAt (fun ε : ℝ => c + t * ε) (Ioi 0) 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
  have h := ContinuousWithinAt.closure_le (f := fun _ => f t) zero
    continuousWithinAt_const hc line
  simpa using h

/-- Propagate the incoming bound q to the next stage. -/
theorem Phase.stage (hz : Phase 0 T z) (h0 : z 0 = start)
    (i : Species) (f : X → ℝ) (s q : ℝ) (hi : start i = 0)
    (hq : 0 ≤ q) (hk : q < fabCapacity s)
    (drift : ∀ y, system 0 (coord i) y = f y - elongation i s y)
    (inlet : ∀ a ∈ Icc 0 T, f (z a) ≤ q * malFactor (z a)) :
    ∀ a ∈ Icc 0 T, z a i ≤ stageCap s q ∧ elongation i s (z a) ≤ q * malFactor (z a) := by
  have hk' := sub_pos.mpr hk
  have init : z 0 i ≤ stageCap s q := by
    rw [h0, hi, stageCap]
    exact div_nonneg (mul_nonneg (by norm_num) hq) hk'.le
  have df (a) (ha : a ∈ Icc 0 T) : HasDerivWithinAt (fun u => z u i)
      (f (z a) - elongation i s (z a)) (Icc 0 T) a :=
    (hasDerivWithinAt_pi.mp (hz a ha).2 i).congr_deriv (drift (z a))
  have pos (a) (ha : a ∈ Icc 0 T) : 0 < 2.5 + z a i :=
    add_pos_of_pos_of_nonneg (by norm_num) ((hz a ha).1 i)
  have barrier (a) (ha : a ∈ Icc 0 T) (hc : stageCap s q ≤ z a i) :
      f (z a) - elongation i s (z a) ≤ 0 := by
    apply sub_nonpos.mpr
    rw [elongation_factor (hz a ha).1 (hz.early_constants h0 ha).2.2]
    refine (inlet a ha).trans (mul_le_mul_of_nonneg_right ?_ (malFactor_nonneg (hz a ha).1))
    rw [stageCap, div_le_iff₀ hk'] at hc
    rw [le_div_iff₀ (pos a ha)]
    linarith only [hc]
  intro a ha
  have cap := stage_barrier init df barrier ha
  refine ⟨cap, ?_⟩
  rw [elongation_factor (hz a ha).1 (hz.early_constants h0 ha).2.2]
  refine mul_le_mul_of_nonneg_right ?_ (malFactor_nonneg (hz a ha).1)
  rw [stageCap, le_div_iff₀ hk'] at cap
  rw [div_le_iff₀ (pos a ha)]
  linarith only [cap]

theorem elongation_branch (x : X) :
    elongation a10 (0.97 * (1 + ratio)) x =
      elongation a10 0.97 x + elongation a10 (0.97 * ratio) x := by
  unfold elongation bi
  ring

/-- The factor 9.84 covers the FabH input even as malonyl-ACP tends to
zero. Both outputs at 10-ACP are counted before splitting the bound. -/
theorem Phase.early_cap (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T) :
    z t u10 = 0 ∧ z t fabH = start fabH ∧ z t fabB = start fabB ∧ early (z t) ≤ 10 := by
  obtain ⟨hu, hh, hb⟩ := hz.early_constants h0 ht
  refine ⟨hu, hh, hb, ?_⟩
  have p4 := hz.stage h0 a4 initiation 0.33 9.84 rfl (by norm_num)
    (by norm_num [fabCapacity, start])
    (by intro y; rw [early_axis (i := a4) trivial]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => initiation_upper (hz s hs).1 (hz.early_constants h0 hs).2.1)
  have p6 := hz.stage h0 a6 (elongation a4 0.33) 0.86 9.84 rfl (by norm_num)
    (by norm_num [fabCapacity, start])
    (by intro y; rw [early_axis (i := a6) trivial]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => (p4 s hs).2)
  have p8 := hz.stage h0 a8 (elongation a6 0.86) 0.97 9.84 rfl (by norm_num)
    (by norm_num [fabCapacity, start])
    (by intro y; rw [early_axis (i := a8) trivial]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => (p6 s hs).2)
  have p10 := hz.stage h0 a10 (elongation a8 0.97) (0.97 * (1 + ratio)) 9.84 rfl (by norm_num)
    (by norm_num [fabCapacity, start, ratio])
    (by intro y; rw [early_axis (i := a10) trivial, elongation_branch]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => (p8 s hs).2)
  let qs := 9.84 / (1 + ratio)
  let qu := ratio * qs
  have p12 := hz.stage h0 a12 (elongation a10 0.97) 1 qs rfl (by norm_num [qs, ratio])
    (by norm_num [qs, fabCapacity, start, ratio])
    (by intro y; rw [early_axis (i := a12) trivial]; simp [upstream, step, coord, elongate]; ring)
    (by
      intro s hs
      have h := (p10 s hs).2
      rw [elongation_branch, branch_rates] at h
      unfold qs ratio
      unfold ratio at h
      linarith only [h])
  have p14 := hz.stage h0 a14 (elongation a12 1) 0.3 qs rfl (by norm_num [qs, ratio])
    (by norm_num [qs, fabCapacity, start, ratio])
    (by intro y; rw [early_axis (i := a14) trivial]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => (p12 s hs).2)
  have pu12 := hz.stage h0 u12 (elongation a10 (0.97 * ratio)) 1 qu rfl
    (by norm_num [qu, qs, ratio])
    (by norm_num [qu, qs, fabCapacity, start, ratio])
    (by intro y; rw [early_axis (i := u12) trivial]; simp [upstream, step, coord, elongate]; ring)
    (by
      intro s hs
      have h := (p10 s hs).2
      rw [elongation_branch, branch_rates] at h
      rw [branch_rates]
      unfold qu qs ratio
      unfold ratio at h
      linarith only [h])
  have pu14 := hz.stage h0 u14 (elongation u12 1) 0.3 qu rfl
    (by norm_num [qu, qs, ratio])
    (by norm_num [qu, qs, fabCapacity, start, ratio])
    (by intro y; rw [early_axis (i := u14) trivial]; simp [upstream, step, coord, elongate]; ring)
    (fun s hs => (pu12 s hs).2)
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (p4 t ht).1 (p6 t ht).1) (p8 t ht).1) (p10 t ht).1) (p12 t ht).1)
    (p14 t ht).1) (pu12 t ht).1) (pu14 t ht).1
  exact h.trans (by norm_num [stageCap, fabCapacity, start, qu, qs, ratio])

end Bridge
