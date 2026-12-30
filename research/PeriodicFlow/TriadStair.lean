import PeriodicFlow.AxisData
import PeriodicFlow.TriadStairBound

/-! A sequence of alternating unit steps covers an entire octave.
All selected transfers in the same smooth field have positive sign
and their worst efficiency loss is at most 1/(2n)². -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

/-- Two steps advance one lattice unit in each horizontal coordinate. -/
def triadStairMode (n j : ℕ) : RefGrid :=
  ![↑(n + (j+1)/2 : ℕ),↑(n + j/2 : ℕ),0]

private def stairModes (n : ℕ) : Finset RefGrid :=
  (Finset.range (2*n+1)).image (triadStairMode n)

private def stairWaves (n : ℕ) : Spectrum := fun k =>
  if k ∈ stairModes n ∨ -k ∈ stairModes n then EuclideanSpace.single 2 1 else 0

/-- The two transporting modes are in phase. The staircase and its
reflection have real vertical polarization. -/
def triadStairData (n : ℕ) : Spectrum :=
  axisWave 0 1 1 (-2) + axisWave 1 0 1 (-2) + stairWaves n

private theorem stair_coords {n : ℕ} (hn : 0 < n) {k : RefGrid} (m : k ∈ stairModes n) :
    0 < k 0 ∧ 0 < k 1 ∧ k 2 = 0 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
  simp [triadStairMode]
  omega

private theorem stair_physical {n : ℕ} (hn : 0 < n) : PhysicalData (triadStairData n) := by
  have x := axis_data 0 1 1 (-2) (by decide) (by decide)
  have y := axis_data 1 0 1 (-2) (by decide) (by decide)
  refine (x.add y).add ?_
  constructor
  · intro l
    apply summable_of_ne_finset_zero (s := stairModes n ∪ (stairModes n).image Neg.neg)
    intro k out
    have off : ¬ (k ∈ stairModes n ∨ -k ∈ stairModes n) := by
      rintro (m|m)
      · exact out (Finset.mem_union_left _ m)
      exact out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-k,m,neg_neg _⟩))
    simp [stairWaves,off]
  · intro k j
    by_cases h : j = 2 <;> simp [stairWaves,or_comm,EuclideanSpace.single,h] <;>
      split_ifs <;> simp [h]
  · intro k
    unfold stairWaves
    split
    · rename_i h
      rw [EuclideanSpace.inner_single_right]
      have zero : k 2 = 0 := by
        rcases h with m|m
        · exact (stair_coords hn m).2.2
        simpa using (stair_coords hn m).2.2
      simp [refVector,zero]
    simp
  have off : (0:RefGrid) ∉ stairModes n := by
    intro m
    simpa using (stair_coords hn m).1
  simp [stairWaves,off]

private theorem stair_mode {n j : ℕ} (hn : 0 < n) (hj : j ≤ 2*n) :
    triadStairData n (triadStairMode n j) = EuclideanSpace.single 2 1 := by
  have m : triadStairMode n j ∈ stairModes n :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
  have ne₀ (a : ℤ) : triadStairMode n j ≠ axisKey 0 a := by
    intro eq
    simpa [eq,axisKey] using (stair_coords hn m).2.1
  have ne₁ (a : ℤ) : triadStairMode n j ≠ axisKey 1 a := by
    intro eq
    simpa [eq,axisKey] using (stair_coords hn m).1
  simp [triadStairData,axisWave,axisMode,ne₀,ne₁,stairWaves,m]

private theorem stair_axes {n : ℕ} (hn : 0 < n) :
    triadStairData n (axisKey 0 1) = EuclideanSpace.single 1 Complex.I ∧
    triadStairData n (axisKey 1 1) = EuclideanSpace.single 0 Complex.I := by
  have off (i : Fin 3) : stairWaves n (axisKey i 1) = 0 := by
    refine ite_eq_right ?_
    rintro (m|m) <;> obtain ⟨a,b,_⟩ := stair_coords hn m <;>
      fin_cases i <;> simp [axisKey] at a b
  have z : ((-2 : ℂ) / (2 * Complex.I)) = Complex.I := by
    rw [div_eq_iff (by simp)]
    norm_num [← mul_assoc,Complex.I_mul_I,mul_comm]
  have x (a : ℤ) : axisKey 0 1 ≠ axisKey 1 a := by
    intro eq
    simpa [axisKey] using congrFun eq 0
  have y (a : ℤ) : axisKey 1 1 ≠ axisKey 0 a := by
    intro eq
    simpa [axisKey] using congrFun eq 1
  have neg (i : Fin 3) : axisKey i 1 ≠ axisKey i (-1) := by
    intro eq
    simpa [axisKey] using congrFun eq i
  simp [triadStairData,off,axisWave,axisMode,x,y,neg,z]

private theorem stair_square (n j : ℕ) :
    frequency (triadStairMode n j)^2 =
      ((n:ℝ)+↑((j+1)/2))^2 + ((n:ℝ)+↑(j/2))^2 := by
  unfold triadStairMode
  generalize (j+1)/2 = a, j/2 = b
  simp [frequency,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,refVector,
    Complex.norm_intCast,sq_abs]

private theorem stair_range {n j : ℕ} (hj : j ≤ 2*n) :
    2*(n:ℝ)^2 ≤ frequency (triadStairMode n j)^2 ∧
    frequency (triadStairMode n j) ≤ frequency (triadStairMode n (2*n)) := by
  have coord (a : ℕ) (ha : a ≤ n) :
      (n:ℝ)^2 ≤ ((n:ℝ)+a)^2 ∧ ((n:ℝ)+a)^2 ≤ (n + (n:ℝ))^2 := by
    have le : (a:ℝ) ≤ n := by exact_mod_cast ha
    exact ⟨pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2,
      pow_le_pow_left₀ (by positivity) (by linarith) 2⟩
  have x := coord ((j+1)/2) (by omega)
  have y := coord (j/2) (by omega)
  constructor
  · rw [stair_square,two_mul]
    exact add_le_add x.1 y.1
  apply (sq_le_sq₀ (frequency_nonneg _) (frequency_nonneg _)).mp
  rw [stair_square,stair_square,show (2*n+1)/2 = n by omega,show 2*n/2 = n by omega]
  exact add_le_add x.2 y.2

private theorem stair_double (n : ℕ) :
    frequency (triadStairMode n (2*n)) = 2*frequency (triadStairMode n 0) := by
  apply (sq_eq_sq₀ (frequency_nonneg _) (mul_nonneg (by norm_num) (frequency_nonneg _))).mp
  rw [mul_pow,stair_square,stair_square,show (2*n+1)/2 = n by omega,show 2*n/2 = n by omega]
  norm_num
  ring

private theorem stair_work {n j : ℕ} (hn : 0 < n) (hj : j < 2*n)
    {i d : Fin 3} (shift : triadStairMode n (j+1) - triadStairMode n j = axisKey i 1)
    (mode : triadStairData n (axisKey i 1) = EuclideanSpace.single d Complex.I) :
    let k := triadStairMode n (j+1)
    let q := triadStairMode n j
    let v := triadStairData n
    frequency (k-q) = 1 ∧ ‖v (k-q)‖ = 1 ∧ triExchange v k q = (k d:ℝ) := by
  dsimp only
  constructor
  · rw [shift]
    fin_cases i <;> simp [frequency,refVector,axisKey,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  constructor
  · rw [shift,mode]
    simp [EuclideanSpace.single,PiLp.norm_single]
  let k := triadStairMode n (j+1)
  let q := triadStairMode n j
  let v := triadStairData n
  change -(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re = _
  unfold k q v
  rw [shift,mode,stair_mode hn hj.le,stair_mode hn (Nat.succ_le_of_lt hj),
    EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  simp [refVector,EuclideanSpace.single,Complex.mul_re,Complex.mul_im]

private theorem stair_edge {n j : ℕ} (hn : 0 < n) (hj : j < 2*n) :
    let k := triadStairMode n (j+1)
    let q := triadStairMode n j
    let v := triadStairData n
    frequency (k-q) = 1 ∧ ‖v (k-q)‖ = 1 ∧ frequency q < frequency k ∧
    0 < triExchange v k q ∧
    frequency k^2 + frequency q^2 = 2*triExchange v k q * (frequency k^2 - frequency q^2) + 1 := by
  let k := triadStairMode n (j+1)
  let q := triadStairMode n j
  let v := triadStairData n
  let s := (n:ℝ) + ↑(j/2)
  have pos : 0 < s := by unfold s; positivity
  have step : (j+1+1)/2 = j/2+1 := by omega
  by_cases even : (j+1)/2 = j/2
  · have shift : k-q = axisKey 0 1 := by
      ext i
      fin_cases i <;> simp [k,q,triadStairMode,axisKey] <;> omega
    obtain ⟨unit,amp,work⟩ := stair_work hn hj shift (stair_axes hn).1
    have val : triExchange v k q = s := by
      rw [work]
      unfold s triadStairMode
      rw [even]
      generalize j/2 = a
      simp
    have sk : frequency k^2 = (s+1)^2 + s^2 := by
      rw [stair_square,step,even,Nat.cast_add,Nat.cast_one]
      unfold s
      ring
    have sq : frequency q^2 = s^2 + s^2 := by rw [stair_square,even]
    refine ⟨unit,amp,?_,val.symm ▸ pos,?_⟩
    · exact (sq_lt_sq₀ (frequency_nonneg _) (frequency_nonneg _)).mp (by linarith only [sq,sk,pos])
    rw [val,sk,sq]
    ring
  have odd : (j+1)/2 = j/2+1 := by omega
  have shift : k-q = axisKey 1 1 := by
    ext i
    fin_cases i <;> simp [k,q,triadStairMode,axisKey] <;> omega
  obtain ⟨unit,amp,work⟩ := stair_work hn hj shift (stair_axes hn).2
  have val : triExchange v k q = s+1 := by
    rw [work]
    unfold s triadStairMode
    rw [step]
    generalize j/2 = a
    simp [add_assoc]
  have sk : frequency k^2 = (s+1)^2 + (s+1)^2 := by
    rw [stair_square,step,odd,Nat.cast_add,Nat.cast_one]
    unfold s
    ring
  have sq : frequency q^2 = (s+1)^2 + s^2 := by
    rw [stair_square,odd,Nat.cast_add,Nat.cast_one]
    unfold s
    ring
  refine ⟨unit,amp,?_,by rw [val]; positivity,?_⟩
  · exact (sq_lt_sq₀ (frequency_nonneg _) (frequency_nonneg _)).mp (by linarith only [sq,sk,pos])
  rw [val,sk,sq]
  ring

theorem triad_stair_units {n j : ℕ} (hn : 0 < n) (hj : j < 2*n) :
    let v := triadStairData n
    let q := triadStairMode n
    ‖v (q (j+1))‖ = 1 ∧ ‖v (q (j+1)-q j)‖ = 1 ∧ ‖v (q j)‖ = 1 := by
  have amp (i : ℕ) (hi : i ≤ 2*n) : ‖triadStairData n (triadStairMode n i)‖ = 1 := by
    rw [stair_mode hn hi]
    simp [EuclideanSpace.single,PiLp.norm_single]
  exact ⟨amp _ (Nat.succ_le_of_lt hj),(stair_edge hn hj).2.1,amp _ hj.le⟩

/-- The two alternating advectors let a sequence of positive, nearly
optimal links double its radius exactly, with no change of field. -/
theorem triad_stair_at {n : ℕ} (hn : 0 < n) :
    let v := triadStairData n
    let q := triadStairMode n
    let K := frequency (q (2*n))
    PhysicalData v ∧ (n:ℝ) ≤ frequency (q 0) ∧ 0 < frequency (q 0) ∧
      frequency (q (2*n)) = 2*frequency (q 0) ∧ ∀ j < 2*n,
        let k := q (j+1)
        let l := q j
        frequency (k-l) = 1 ∧ 0 < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        1 - 1/(2*(n:ℝ))^2 ≤ triadEfficiency K v k l := by
  let q := triadStairMode n
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have lower (j : ℕ) (hj : j ≤ 2*n) : (n:ℝ) ≤ frequency (q j) := by
    refine (sq_le_sq₀ pos.le (frequency_nonneg _)).mp ?_
    exact le_trans (by linarith only [sq_nonneg (n:ℝ)]) (stair_range hj).1
  have start := lower 0 (Nat.zero_le _)
  refine ⟨stair_physical hn,start,pos.trans_le start,stair_double n,fun j hj => ?_⟩
  obtain ⟨vk,vp,vq⟩ := triad_stair_units hn hj
  obtain ⟨unit,_,inc,work,id⟩ := stair_edge hn hj
  have hx := stair_range (Nat.succ_le_of_lt hj)
  have size : (2*(n:ℝ))^2 ≤ frequency (q (j+1))^2 + frequency (q j)^2 := by
    unfold q
    linarith only [hx.1,(stair_range hj.le).1]
  have low := pos.trans_le (lower j hj.le)
  exact ⟨unit,low,inc,hx.2,triad_stair_bound pos size low inc hx.2 unit vk vp vq work id⟩

theorem triad_stair {n : ℕ} (hn : 0 < n) :
    ∃ (v : Spectrum) (K : ℝ) (q : ℕ → RefGrid),
      PhysicalData v ∧ (n:ℝ) ≤ frequency (q 0) ∧ 0 < frequency (q 0) ∧
      frequency (q (2*n)) = 2*frequency (q 0) ∧ ∀ j < 2*n,
        let k := q (j+1)
        let l := q j
        frequency (k-l) = 1 ∧ 0 < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        1 - 1/(2*(n:ℝ))^2 ≤ triadEfficiency K v k l :=
  ⟨triadStairData n,frequency (triadStairMode n (2*n)),triadStairMode n,triad_stair_at hn⟩

end PeriodicFlow
