import PeriodicFlow.AxisData
import PeriodicFlow.SignedExchange

/-! Any finite number of consecutive ordered pairs can simultaneously
approach the sharp geometric estimate with the same positive sign.
A single unit-frequency mode transports every pair in the chain. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

def triadChainMode (n j : ℕ) : RefGrid := ![(n:ℤ)+j,(n:ℤ),0]

private def lineModes (n L : ℕ) : Finset RefGrid :=
  (Finset.range (L+1)).image (triadChainMode n)

private def waves (n L : ℕ) : Spectrum := fun k =>
  if k ∈ lineModes n L ∨ -k ∈ lineModes n L then EuclideanSpace.single 2 1 else 0

def triadChainData (n L : ℕ) : Spectrum :=
  axisWave 0 1 1 (-2) + waves n L

private theorem waves_support (n L : ℕ) (k : RefGrid)
    (out : k ∉ lineModes n L ∪ (lineModes n L).image Neg.neg) : waves n L k = 0 := by
  refine ite_eq_right ?_
  rintro (m|m)
  · exact out (Finset.mem_union_left _ m)
  exact out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-k,m,neg_neg _⟩))

private theorem line_height {k : RefGrid} {n L : ℕ} (m : k ∈ lineModes n L) :
    k 1 = n ∧ k 2 = 0 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
  simp [triadChainMode]

private theorem waves_data {n : ℕ} (hn : 0 < n) (L : ℕ) : PhysicalData (waves n L) := by
  constructor
  · intro l
    apply summable_of_ne_finset_zero (s := lineModes n L ∪ (lineModes n L).image Neg.neg)
    intro k out
    simp [waves_support n L k out]
  · intro k j
    by_cases h : j = 2 <;> simp [waves,or_comm,EuclideanSpace.single,h] <;> split_ifs <;> simp [h]
  · intro k
    unfold waves
    split
    · rename_i h
      rw [EuclideanSpace.inner_single_right]
      have zero : k 2 = 0 := by
        rcases h with m|m
        · exact (line_height m).2
        simpa using (line_height m).2
      simp [refVector,zero]
    simp
  have off : (0:RefGrid) ∉ lineModes n L := by
    intro m
    simpa [hn.ne'] using (line_height m).1.symm
  simp [waves,off]

private theorem waves_mass (n L : ℕ) : mass (waves n L) ≤ 2*((L:ℝ)+1) := by
  let S := lineModes n L ∪ (lineModes n L).image Neg.neg
  have out (k : RefGrid) (hk : k ∉ S) : ‖waves n L k‖ = 0 := by rw [waves_support n L k hk,norm_zero]
  have size : (lineModes n L).card ≤ L+1 :=
    (Finset.card_image_le).trans (Finset.card_range _).le
  have card : S.card ≤ 2*(L+1) := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add size (Finset.card_image_le.trans size))
  rw [mass,tsum_eq_sum out]
  calc
    _ ≤ ∑ _k ∈ S, (1:ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold waves
      split <;> simp [EuclideanSpace.single]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card

private theorem chain_data {n : ℕ} (hn : 0 < n) (L : ℕ) :
    PhysicalData (triadChainData n L) ∧ mass (triadChainData n L) ≤ 2*((L:ℝ)+2) := by
  have adv := axis_data 0 1 1 (-2) (by decide) (by decide)
  have ws := waves_data hn L
  refine ⟨adv.add ws,?_⟩
  have add := (mass_add (axisWave 0 1 1 (-2)) (waves n L)
    (by simpa using adv.rapid 0) (by simpa using ws.rapid 0)).2
  have size := axis_size 0 1 1 (-2)
  norm_num at size
  unfold triadChainData
  linarith only [size,add,waves_mass n L]

private theorem chain_mode {n j L : ℕ} (hn : 0 < n) (hj : j ≤ L) :
    triadChainData n L (triadChainMode n j) = EuclideanSpace.single 2 1 := by
  have m : triadChainMode n j ∈ lineModes n L :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
  have ne (a : ℤ) : triadChainMode n j ≠ axisKey 0 a := by
    intro eq
    simpa [triadChainMode,axisKey,hn.ne'] using congrFun eq 1
  simp [triadChainData,axisWave,axisMode,ne,waves,m]

private theorem chain_adv {n : ℕ} (hn : 0 < n) (L : ℕ) :
    triadChainData n L (axisKey 0 1) = EuclideanSpace.single 1 Complex.I := by
  have off : axisKey 0 1 ∉ lineModes n L := by
    intro m
    simpa [axisKey,hn.ne'] using (line_height m).1.symm
  have neg : -axisKey 0 1 ∉ lineModes n L := by
    intro m
    simpa [axisKey,hn.ne'] using (line_height m).1.symm
  have z : ((-2 : ℂ) / (2 * Complex.I)) = Complex.I := by
    rw [div_eq_iff (by simp)]
    norm_num [← mul_assoc,Complex.I_mul_I,mul_comm]
  have ne : axisKey 0 1 ≠ axisKey 0 (-1) := by
    intro eq
    simpa [axisKey] using congrFun eq 0
  simp [triadChainData,waves,off,neg,axisWave,axisMode,ne,z]

private theorem chain_shift (n j : ℕ) :
    triadChainMode n (j+1) - triadChainMode n j = axisKey 0 1 := by
  ext i
  fin_cases i <;> simp [triadChainMode,axisKey,← add_assoc]

private theorem chain_work {n L j : ℕ} (hn : 0 < n) (hj : j < L) :
    triExchange (triadChainData n L) (triadChainMode n (j+1)) (triadChainMode n j) = n := by
  let v := triadChainData n L
  let k := triadChainMode n (j+1)
  let q := triadChainMode n j
  change -(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re = _
  unfold k q v
  rw [chain_shift,chain_adv hn,chain_mode hn hj.le,chain_mode hn (Nat.succ_le_of_lt hj),
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  norm_num [refVector,triadChainMode,EuclideanSpace.single]

private theorem chain_square (n j : ℕ) :
    frequency (triadChainMode n j)^2 = ((n:ℝ)+j)^2 + (n:ℝ)^2 := by
  simp [frequency,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,refVector,triadChainMode,
    Complex.norm_intCast,sq_abs]

private theorem unit_adv : frequency (axisKey 0 1) = 1 := by
  simp [frequency,refVector,axisKey,EuclideanSpace.norm_eq,Fin.sum_univ_three]

private theorem chain_gap {x y m n a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : 0 < n) (hm : n ≤ m) (ha : 0 ≤ a)
    (sx : x^2 = (m+1)^2+n^2) (sy : y^2 = m^2+n^2) (small : a*(m+1) < n) :
    n ≤ y ∧ y < x ∧ x ≤ 2*(m+1) ∧ a * Real.sqrt (x*y) < 2*((x-y)*n) := by
  have pos := hn.trans_le hm
  have le : n ≤ y := (sq_le_sq₀ hn.le hy).mp (by linarith only [sy,sq_nonneg m])
  have lt : y < x := (sq_lt_sq₀ hy hx).mp (by linarith only [sx,sy,pos])
  have sides := pow_le_pow_left₀ hn.le hm 2
  have bounded : x ≤ 2*(m+1) := (sq_le_sq₀ hx (by positivity)).mp
    (by linarith only [sides,sx,sq_nonneg m,pos])
  have gap : x ≤ 2*((x-y)*(m+1)) := by
    apply le_of_mul_le_mul_right _ (add_pos (hy.trans_lt lt) (hn.trans_le le))
    linarith only [sides,sx,sy,mul_le_mul_of_nonneg_left lt.le hx,
      congrArg (fun z => m*z) sx,congrArg (fun z => m*z) sy,pos]
  refine ⟨le,lt,bounded,lt_of_le_of_lt (b := a*x) ?_ ?_⟩
  · exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr
      ⟨hx,by rw [sq x]; exact mul_le_mul_of_nonneg_left lt.le hx⟩) ha
  have grow := mul_lt_mul_of_pos_left small (sub_pos.mpr lt)
  linarith only [grow,mul_le_mul_of_nonneg_left gap ha]

/-- The witness has two unit-frequency modes and a real chain of high modes
together with its conjugate. Its Fourier mass bound is independent of n. -/
theorem triad_chain_at {n L : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (room : a * (n + (L:ℝ) + 1) < n) :
    let v := triadChainData n L
    let K := 2*(n + (L:ℝ) + 1)
    let p := axisKey 0 1
    let q := triadChainMode n
    PhysicalData v ∧ mass v ≤ 2*((L:ℝ)+2) ∧ frequency p = 1 ∧ ∀ j < L,
      let k := q (j+1)
      let l := q j
      k-l = p ∧ (n:ℝ) ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖v k‖ = 1 ∧ ‖v p‖ = 1 ∧ ‖v l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
      a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
        2*((signedWeight K k - signedWeight K l)*triExchange v k l) := by
  obtain ⟨phys,size⟩ := chain_data hn L
  refine ⟨phys,size,unit_adv,fun j hj => ?_⟩
  have real : (0:ℝ) < n := by exact_mod_cast hn
  have le : (j:ℝ) ≤ L := by exact_mod_cast hj.le
  let k := triadChainMode n (j+1)
  let l := triadChainMode n j
  let K := 2*(n + (L:ℝ) + 1)
  have above : (n:ℝ) ≤ n+j := le_add_of_nonneg_right (by positivity)
  have side : frequency k^2 = ((n:ℝ)+j+1)^2 + (n:ℝ)^2 := by
    rw [chain_square,Nat.cast_add,Nat.cast_one,add_assoc]
  have small : a * ((n:ℝ)+j+1) < n :=
    (mul_le_mul_of_nonneg_left (by linarith only [le]) ha).trans_lt room
  obtain ⟨low,lt,high,sharp⟩ := chain_gap (frequency_nonneg k) (frequency_nonneg l)
    real above ha side (chain_square n j) small
  have fit : frequency k ≤ K := by unfold K; linarith only [high,le]
  refine ⟨chain_shift n j,low,lt,fit,?_⟩
  rw [signed_weight_low fit,signed_weight_low (lt.le.trans fit),
    chain_work hn hj,unit_adv,chain_adv hn,chain_mode hn hj.le,chain_mode hn (Nat.succ_le_of_lt hj)]
  simpa [EuclideanSpace.single,PiLp.norm_single] using
    And.intro (mul_pos (sub_pos.mpr lt) real) sharp

/-- For any prescribed margin and finite length, one common smooth
spectrum attains the specified fraction on every edge at once. -/
theorem triad_chain_sharp_mass {a : ℝ} (ha : a < 1) (B : ℝ) (L : ℕ) :
    ∃ (v : Spectrum) (K : ℝ) (p : RefGrid) (q : ℕ → RefGrid),
      PhysicalData v ∧ mass v ≤ 2*((L:ℝ)+2) ∧ frequency p = 1 ∧ ∀ j < L,
        let k := q (j+1)
        let l := q j
        k-l = p ∧ B < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        ‖v k‖ = 1 ∧ ‖v p‖ = 1 ∧ ‖v l‖ = 1 ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
          2*((signedWeight K k - signedWeight K l)*triExchange v k l) := by
  let b := max a 0
  have hb : b < 1 := max_lt ha zero_lt_one
  have nb : 0 ≤ b := le_max_right _ _
  obtain ⟨n,big⟩ := exists_nat_gt (max (max B 0) (b*(L+1)/(1-b)))
  have top := (le_max_left _ _).trans_lt big
  have pos : (0:ℝ) < n := (le_max_right _ _).trans_lt top
  have hn : 0 < n := by exact_mod_cast pos
  have small := (div_lt_iff₀ (sub_pos.mpr hb)).mp ((le_max_right _ _).trans_lt big)
  have room : b * (n + (L:ℝ) + 1) < n := by linarith only [small]
  obtain ⟨phys,size,unit,each⟩ := triad_chain_at nb hn room
  refine ⟨triadChainData n L,2*(n + (L:ℝ) + 1),axisKey 0 1,triadChainMode n,
    phys,size,unit,fun j hj => ?_⟩
  obtain ⟨shift,low,lt,fit,x,p,y,work,sharp⟩ := each j hj
  refine ⟨shift,((le_max_left _ _).trans_lt top).trans_le low,lt,fit,x,p,y,work,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left a 0) (by
    rw [unit]; positivity)) sharp

theorem triad_chain_sharp {a : ℝ} (ha : a < 1) (B : ℝ) (L : ℕ) :
    ∃ (v : Spectrum) (K : ℝ) (p : RefGrid) (q : ℕ → RefGrid),
      PhysicalData v ∧ frequency p = 1 ∧ ∀ j < L,
        let k := q (j+1)
        let l := q j
        k-l = p ∧ B < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
          2*((signedWeight K k - signedWeight K l)*triExchange v k l) := by
  obtain ⟨v,K,p,q,phys,_,unit,each⟩ := triad_chain_sharp_mass ha B L
  refine ⟨v,K,p,q,phys,unit,fun j hj => ?_⟩
  obtain ⟨shift,low,lt,fit,_,_,_,work,sharp⟩ := each j hj
  exact ⟨shift,low,lt,fit,work,sharp⟩

end PeriodicFlow
