import PeriodicFlow.SignedExchange

/-! Stability of forward transfer near the sharp angular bound. The
normalized comparison is invariant under separate positive scalings
of the three amplitudes, including their different heat factors. -/
namespace PeriodicFlow
open scoped InnerProductSpace

def durationSharp (a K : ℝ) (k q : RefGrid) (V : Spectrum) : Prop :=
  0 < (signedWeight K k - signedWeight K q) * triExchange V k q ∧
  a * (frequency (k-q) * Real.sqrt (frequency k * frequency q) *
    ‖V k‖ * ‖V (k-q)‖ * ‖V q‖) <
    2 * ((signedWeight K k - signedWeight K q) * triExchange V k q)

private noncomputable def work (k : RefGrid) (x p y : RefSpace) :=
  -(Complex.I * ⟪refVector k,p⟫_ℂ * ⟪x,y⟫_ℂ).re

private theorem work_bound (k : RefGrid) (x p y : RefSpace) :
    |work k x p y| ≤ frequency k * ‖p‖ * (‖x‖ * ‖y‖) := by
  rw [work,abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
    (mul_nonneg (frequency_nonneg _) (norm_nonneg _))

private theorem variation {Z V : Spectrum} {k q : RefGrid} {ε : ℝ}
    (he : 0 ≤ ε) (nk : ‖Z k‖ = 1) (np : ‖Z (k-q)‖ = 1)
    (x : ‖V k‖ ≤ 2) (y : ‖V q‖ ≤ 2)
    (dk : ‖V k - Z k‖ ≤ ε) (dp : ‖V (k-q) - Z (k-q)‖ ≤ ε) (dq : ‖V q - Z q‖ ≤ ε) :
    triExchange Z k q - triExchange V k q ≤ 7 * frequency k * ε := by
  have split : triExchange V k q - triExchange Z k q =
      work k (V k) (V (k-q)-Z (k-q)) (V q) + work k (V k-Z k) (Z (k-q)) (V q) +
      work k (Z k) (Z (k-q)) (V q-Z q) := by
    change work k (V k) (V (k-q)) (V q) - work k (Z k) (Z (k-q)) (Z q) = _
    simp only [work,inner_sub_right,inner_sub_left,mul_sub,sub_mul,Complex.sub_re]
    ring
  have nn := frequency_nonneg k
  have first := (work_bound k (V k) (V (k-q)-Z (k-q)) (V q)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left dp nn)
      (mul_le_mul x y (norm_nonneg _) (by norm_num)) (by positivity) (by positivity))
  have second := (work_bound k (V k-Z k) (Z (k-q)) (V q)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul dk y (norm_nonneg _) he) (by positivity))
  have third := (work_bound k (Z k) (Z (k-q)) (V q-Z q)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dq (norm_nonneg _)) (by positivity))
  rw [np] at second
  rw [nk,np] at third
  linarith only [split,(abs_le.mp first).1,(abs_le.mp second).1,(abs_le.mp third).1]

theorem duration_pair {Z V : Spectrum} {k q : RefGrid} {a b K ε : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1) (margin : a + 35*ε ≤ b)
    (unit : frequency (k-q) = 1) (y : 1 ≤ frequency q) (lt : frequency q < frequency k)
    (le : frequency k ≤ K) (nk : ‖Z k‖ = 1) (np : ‖Z (k-q)‖ = 1) (nq : ‖Z q‖ = 1)
    (base : b * Real.sqrt (frequency k * frequency q) <
      2 * ((signedWeight K k - signedWeight K q) * triExchange Z k q))
    (dk : ‖V k - Z k‖ ≤ ε) (dp : ‖V (k-q) - Z (k-q)‖ ≤ ε) (dq : ‖V q - Z q‖ ≤ ε) :
    durationSharp a K k q V := by
  let w := signedWeight K k - signedWeight K q
  let A := Real.sqrt (frequency k * frequency q)
  have x := frequency_nonneg k
  have pos : 0 < A := Real.sqrt_pos.mpr (mul_pos (by linarith only [y,lt]) (by linarith only [y]))
  have triangle : frequency k ≤ frequency q + 1 := by
    have h : frequency k ≤ frequency q + frequency (k-q) := ref_length_add k q
    rwa [unit] at h
  have bound : frequency k ≤ 2*A := by
    apply (sq_le_sq₀ x (by positivity)).mp
    unfold A
    rw [mul_pow,Real.sq_sqrt (mul_nonneg x (frequency_nonneg _))]
    linarith only [mul_le_mul_of_nonneg_left (show frequency k ≤ 4*frequency q by
      linarith only [triangle,y]) x]
  have hw : w ∈ Set.Icc (0:ℝ) 1 := by
    unfold w
    rw [signed_weight_low le,signed_weight_low (lt.le.trans le)]
    exact ⟨sub_nonneg.mpr lt.le,by linarith only [triangle]⟩
  have two {j : RefGrid} (n : ‖Z j‖ = 1) (d : ‖V j - Z j‖ ≤ ε) : ‖V j‖ ≤ 1+ε := by
    linarith only [norm_le_norm_sub_add (V j) (Z j),n,d]
  have vk := two nk dk
  have vp := two np dp
  have vq := two nq dq
  have sizes : ‖V k‖ * ‖V (k-q)‖ * ‖V q‖ ≤ 1+7*ε := by
    calc
      _ ≤ (1+ε)*(1+ε)*(1+ε) := by gcongr
      _ ≤ 1+7*ε := by
        linarith only [mul_le_mul_of_nonneg_left he' he,
          mul_le_mul_of_nonneg_left he' (sq_nonneg ε)]
  have variation' := variation he nk np (by linarith only [vk,he']) (by linarith only [vq,he'])
    dk dp dq
  have error : w * (triExchange Z k q - triExchange V k q) ≤ 14*A*ε := by
    refine (mul_le_mul_of_nonneg_left variation' hw.1).trans
      ((mul_le_of_le_one_left (by positivity) hw.2).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right bound he]
  have step : a * (A * ‖V k‖ * ‖V (k-q)‖ * ‖V q‖) < 2*(w * triExchange V k q) := by
    change b*A < 2*(w * triExchange Z k q) at base
    linarith only [base,error,mul_le_mul_of_nonneg_right margin pos.le,
      mul_le_mul_of_nonneg_left sizes (mul_nonneg ha pos.le),
      mul_le_mul_of_nonneg_right ha' (mul_nonneg pos.le he)]
  unfold durationSharp
  rw [unit,one_mul]
  refine ⟨?_,step⟩
  change 0 < w * triExchange V k q
  exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) step) (by norm_num)

theorem duration_rescale {V : Spectrum} {a K : ℝ} {k q : RefGrid}
    (c : RefGrid → ℝ) (pos : ∀ i, 0 < c i)
    (high : durationSharp a K k q (fun i => c i • V i)) :
    durationSharp a K k q V := by
  let d := c k * c (k-q) * c q
  have hd : 0 < d := mul_pos (mul_pos (pos _) (pos _)) (pos _)
  have scale : triExchange (fun i => c i • V i) k q = d * triExchange V k q := by
    change work k (c k • V k) (c (k-q) • V (k-q)) (c q • V q) = d * work k (V k) (V (k-q)) (V q)
    unfold work d
    simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [durationSharp,scale] at high
  simp only [norm_smul,Real.norm_of_nonneg (pos _).le] at high
  obtain ⟨forward,sharp⟩ := high
  unfold d at forward sharp hd
  constructor
  · apply pos_of_mul_pos_left _ hd.le
    linarith only [forward]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [sharp]

end PeriodicFlow
