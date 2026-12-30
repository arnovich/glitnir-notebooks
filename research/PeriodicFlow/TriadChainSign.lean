import PeriodicFlow.TriadChain

/-! No signed exchange of the explicit chain points against its
increasing radial weights. The full raw exchange therefore retains
at least the contribution of the selected consecutive pairs. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

private def highMode (n L : ℕ) (k : RefGrid) : Prop :=
  ∃ j ≤ L, k = triadChainMode n j ∨ k = -triadChainMode n j

private theorem mode_options {n L : ℕ} (hn : 0 < n) {k : RefGrid}
    (on : triadChainData n L k ≠ 0) :
    (k = axisKey 0 1 ∧ triadChainData n L k = EuclideanSpace.single 1 Complex.I) ∨
    (k = axisKey 0 (-1) ∧ triadChainData n L k = EuclideanSpace.single 1 (-Complex.I)) ∨
    (highMode n L k ∧ triadChainData n L k = EuclideanSpace.single 2 1) := by
  let S := (Finset.range (L+1)).image (triadChainMode n)
  have eq : triadChainData n L k = axisWave 0 1 1 (-2) k +
      (if k ∈ S ∨ -k ∈ S then EuclideanSpace.single 2 1 else 0) := rfl
  have pair (h : k ∈ S ∨ -k ∈ S) : highMode n L k := by
    rcases h with m|m
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
      exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),Or.inl rfl⟩
    obtain ⟨j,hj,a⟩ := Finset.mem_image.mp m
    exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),Or.inr (by rw [a,neg_neg])⟩
  by_cases h : k ∈ S ∨ -k ∈ S
  · have ne (m : ℤ) : k ≠ axisKey 0 m := by
      intro hk
      obtain ⟨j,_,rfl|rfl⟩ := pair h <;> simpa [triadChainMode,axisKey,hn.ne'] using congrFun hk 1
    exact Or.inr (Or.inr ⟨pair h,by simp [eq,h,axisWave,axisMode,ne]⟩)
  rw [ite_eq_right h,add_zero] at eq
  have z : ((-2 : ℂ) / (2 * Complex.I)) = Complex.I := by
    rw [div_eq_iff (by simp)]
    norm_num [← mul_assoc,Complex.I_mul_I,mul_comm]
  have ne : axisKey 0 1 ≠ axisKey 0 (-1) := by
    intro same
    simpa [axisKey] using congrFun same 0
  by_cases hp : k = axisKey 0 1
  · exact Or.inl ⟨hp,by rw [eq,hp]; simp [axisWave,axisMode,ne,z]⟩
  by_cases hm : k = axisKey 0 (-1)
  · exact Or.inr (Or.inl ⟨hm,by rw [eq,hm]; simp [axisWave,axisMode,ne.symm,z]⟩)
  exact (on (by simp [eq,axisWave,axisMode,hp,hm])).elim

private theorem active_high {n L : ℕ} (hn : 0 < n) {k q : RefGrid}
    (active : triExchange (triadChainData n L) k q ≠ 0) :
    highMode n L k ∧ triadChainData n L k = EuclideanSpace.single 2 1 := by
  let v := triadChainData n L
  change -(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re ≠ 0 at active
  have on : v k ≠ 0 := fun h => active (by rw [h]; simp)
  have adv : v (k-q) ≠ 0 := fun h => active (by rw [h]; simp)
  rcases mode_options hn on with ⟨hk,_⟩|⟨hk,_⟩|ok
  · exfalso
    apply active
    unfold v
    rcases mode_options hn adv with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;>
      rw [h,EuclideanSpace.inner_single_right,hk] <;> simp [refVector,axisKey]
  · exfalso
    apply active
    unfold v
    rcases mode_options hn adv with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;>
      rw [h,EuclideanSpace.inner_single_right,hk] <;> simp [refVector,axisKey]
  exact ok

private theorem active_axis {n L : ℕ} (hn : 0 < n) {k q : RefGrid}
    (active : triExchange (triadChainData n L) k q ≠ 0) :
    (k-q = axisKey 0 1 ∧ triadChainData n L (k-q) = EuclideanSpace.single 1 Complex.I) ∨
    k-q = axisKey 0 (-1) := by
  have hi := (active_high hn active).1
  have zero : k 2 = 0 := by
    obtain ⟨j,_,rfl|rfl⟩ := hi <;> simp [triadChainMode]
  let v := triadChainData n L
  change -(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re ≠ 0 at active
  have adv : v (k-q) ≠ 0 := fun h => active (by rw [h]; simp)
  rcases mode_options hn adv with h|⟨h,_⟩|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  apply active
  unfold v
  rw [h,EuclideanSpace.inner_single_right]
  simp [refVector,zero]

private theorem fit_mode {n L : ℕ} {k : RefGrid} (high : highMode n L k) :
    frequency k ≤ 2*(n + (L:ℝ) + 1) := by
  obtain ⟨j,le,side⟩ := high
  have eq : frequency k ^ 2 = ((n:ℝ)+j)^2 + (n:ℝ)^2 := by
    rcases side with rfl|rfl <;>
      simp [frequency,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,refVector,triadChainMode,
        Complex.norm_intCast,sq_abs]
  have small : (j:ℝ) ≤ L := by exact_mod_cast le
  have x : (n:ℝ)+j ≤ n+(L:ℝ)+1 := by linarith
  have y : (n:ℝ) ≤ n+(L:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine (sq_le_sq₀ (frequency_nonneg _) (by positivity)).mp ?_
  linarith only [eq,pow_le_pow_left₀ (by positivity) x 2,pow_le_pow_left₀ (by positivity) y 2,
    sq_nonneg ((n:ℝ)+L+1)]

private theorem axis_gap {k q : RefGrid} (shift : k-q = axisKey 0 1) :
    frequency k^2 - frequency q^2 = 2*(k 0:ℝ)-1 := by
  have eq : q = k - axisKey 0 1 := by rw [← shift,sub_sub_cancel]
  have plane (p : RefGrid) :
      frequency p^2 = (p 0:ℝ)^2 + (p 1:ℝ)^2 + (p 2:ℝ)^2 := by
    simp [frequency,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,refVector,
      Complex.norm_intCast,sq_abs]
  rw [eq,plane,plane]
  simp [axisKey]
  ring

private theorem forward {n L : ℕ} (hn : 0 < n) {k q : RefGrid}
    (phys : PhysicalData (triadChainData n L))
    (active : triExchange (triadChainData n L) k q ≠ 0) (shift : k-q = axisKey 0 1)
    (mode : triadChainData n L (k-q) = EuclideanSpace.single 1 Complex.I) :
    let K := 2*(n + (L:ℝ) + 1)
    0 ≤ (signedWeight K k - signedWeight K q) * triExchange (triadChainData n L) k q := by
  have opp : triExchange (triadChainData n L) q k ≠ 0 := by
    rw [tri_swap phys]
    exact neg_ne_zero.mpr active
  obtain ⟨a,x⟩ := active_high hn active
  obtain ⟨b,y⟩ := active_high hn opp
  have work : triExchange (triadChainData n L) k q = (k 1:ℝ) := by
    let v := triadChainData n L
    change -(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re = _
    unfold v
    rw [x,y,mode,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
    simp [refVector,EuclideanSpace.single,Complex.mul_re,Complex.mul_im]
  have gap := axis_gap shift
  dsimp only
  rw [signed_weight_low (fit_mode a),signed_weight_low (fit_mode b),work]
  obtain ⟨j,_,hk|hk⟩ := a
  · have one : (1:ℝ) ≤ (k 0:ℝ) := by
      exact_mod_cast (show (1:ℤ) ≤ k 0 by rw [hk]; simp [triadChainMode]; omega)
    have h : frequency q ≤ frequency k := (sq_le_sq₀ (frequency_nonneg q)
      (frequency_nonneg k)).mp (by linarith only [gap,one])
    exact mul_nonneg (sub_nonneg.mpr h) (by simp [hk,triadChainMode])
  · have neg : (k 0:ℝ) ≤ 0 := by
      exact_mod_cast (show k 0 ≤ (0:ℤ) by simp [hk,triadChainMode])
    have h : frequency k ≤ frequency q := (sq_le_sq₀ (frequency_nonneg k)
      (frequency_nonneg q)).mp (by linarith only [gap,neg])
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (by simp [hk,triadChainMode])

/-- At the indicated taper all ordered pairs have nonnegative weighted
exchange, including those outside the selected positive-frequency chain. -/
theorem triad_chain_nonnegative {n : ℕ} (hn : 0 < n) (L : ℕ) (k q : RefGrid) :
    let K := 2*(n + (L:ℝ) + 1)
    0 ≤ (signedWeight K k - signedWeight K q) * triExchange (triadChainData n L) k q := by
  have room : (0:ℝ)*(n + (L:ℝ) + 1) < n := by simp [hn]
  have phys := (triad_chain_at le_rfl hn room).1
  by_cases zero : triExchange (triadChainData n L) k q = 0
  · simp [zero]
  rcases active_axis hn zero with ⟨shift,mode⟩|rev
  · exact forward hn phys zero shift mode
  have opp : triExchange (triadChainData n L) q k ≠ 0 := by
    rw [tri_swap phys]
    exact neg_ne_zero.mpr zero
  have shift : q-k = axisKey 0 1 := by
    rw [← neg_sub k q,rev]
    ext i
    fin_cases i <;> simp [axisKey]
  rcases active_axis hn opp with ⟨_,mode⟩|bad
  · dsimp only
    rw [tri_swap phys k q,mul_neg,← neg_mul,neg_sub]
    exact forward hn phys opp shift mode
  rw [shift] at bad
  simpa [axisKey] using congrFun bad 0

/-- Sum only the chosen L edges in the positive direction. All other
contributions are nonnegative, so the whole raw exchange is at least this large. -/
theorem triad_chain_total {n L : ℕ} {a H : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (room : a * (n + (L:ℝ) + 1) < n) (fit : 2*(n + (L:ℝ) + 1) ≤ H) :
    a*n*L/2 ≤ signedExchange H (2*(n + (L:ℝ) + 1)) (triadChainData n L) := by
  let v := triadChainData n L
  let K := 2*(n + (L:ℝ) + 1)
  let S := (log_finite H).toFinset
  let m := triadChainMode n
  let w := fun k q => (signedWeight K k - signedWeight K q) * triExchange v k q
  let row := fun k => ∑ q ∈ S, w k q
  have pos (k q : RefGrid) : 0 ≤ w k q := triad_chain_nonnegative hn L k q
  have on (j : ℕ) (hj : j ≤ L) : m j ∈ S :=
    (log_finite H).mem_toFinset.mpr ((fit_mode (n := n) (L := L) (k := m j)
      ⟨j,hj,Or.inl rfl⟩).trans fit)
  have each (j : ℕ) (hj : j ∈ Finset.range L) : a*n/2 ≤ row (m (j+1)) := by
    have low := Finset.mem_range.mp hj
    obtain ⟨_,_,unit,all⟩ := triad_chain_at ha hn room
    obtain ⟨_,le,lt,_,x,p,y,_,sharp⟩ := all j low
    rw [unit,x,p,y,one_mul,mul_one,mul_one,mul_one] at sharp
    have more : (n:ℝ) ≤ Real.sqrt (frequency (m (j+1)) * frequency (m j)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul (le.trans lt.le) le (by positivity) (frequency_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum (f := w (m (j+1))) (fun q _ => pos _ q)
      (on j low.le))
    have step := (mul_le_mul_of_nonneg_left more ha).trans_lt sharp
    change a*(n:ℝ) < 2 * w (m (j+1)) (m j) at step
    linarith only [step]
  let outputs := fun j => m (j+1)
  have inj : Function.Injective outputs := by
    intro i j h
    have eq := congrFun h 0
    simp [outputs,m,triadChainMode] at eq
    exact eq
  have subset : (Finset.range L).image outputs ⊆ S := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact on _ (Finset.mem_range.mp hj)
  change _ ≤ ∑ k ∈ S, row k
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg subset (f := row)
    (fun k _ _ => Finset.sum_nonneg fun q _ => pos k q))
  rw [Finset.sum_image inj.injOn]
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end PeriodicFlow
