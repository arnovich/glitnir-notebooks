import PeriodicFlow.FarFlow

/-! A Pythagorean triad and its conjugate. All calculations are on one
snapshot. The parameter b reverses the signed flux without changing the
kinetic energy when its sign changes. -/
noncomputable section
namespace PeriodicFlow
open scoped ComplexConjugate InnerProductSpace

def triadWitnessP (n : ℕ) : RefGrid := ![4 * (n : ℤ),0,0]
def triadWitnessQ (n : ℕ) : RefGrid := ![0,3 * (n : ℤ),0]
def triadWitnessK (n : ℕ) : RefGrid := ![4 * (n : ℤ),3 * (n : ℤ),0]

private def witnessPair (k : RefGrid) (j : Fin 3) (z : ℂ) : Spectrum :=
  fun p => EuclideanSpace.single j
    ((if p = k then z else 0) + (if p = -k then conj z else 0))

private theorem witness_pair_data (k : RefGrid) (j : Fin 3) (z : ℂ) (nz : k ≠ 0)
    (perp : k j = 0) : PhysicalData (witnessPair k j z) := by
  constructor
  · intro l
    apply summable_of_ne_finset_zero (s := {k,-k})
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    simp [witnessPair,hp.1,hp.2,EuclideanSpace.single]
  · intro p l
    by_cases h : l = j <;> simp [witnessPair,EuclideanSpace.single,h,neg_eq_iff_eq_neg,add_comm]
    split_ifs <;> simp
  · intro p
    rw [witnessPair,EuclideanSpace.inner_single_right]
    by_cases h : p = k
    · simp [h,refVector,perp]
    by_cases g : p = -k
    · simp [g,refVector,perp]
    simp [h,g]
  simp [witnessPair,nz,nz.symm,EuclideanSpace.single]

/-- At p the amplitude is i b e₂. At q and k = p + q it is e₃. -/
def triadWitness (n : ℕ) (b : ℝ) : Spectrum :=
  witnessPair (triadWitnessP n) 1 (Complex.I * b) +
  witnessPair (triadWitnessQ n) 2 1 + witnessPair (triadWitnessK n) 2 1

variable {n : ℕ} {N h : ℝ}

local notation "P" => triadWitnessP
local notation "Q" => triadWitnessQ
local notation "K" => triadWitnessK
local notation "W" => triadWitness

theorem triad_witness_data (hn : 0 < n) (b : ℝ) : PhysicalData (W n b) := by
  have x : P n ≠ 0 := by
    intro e
    simpa [triadWitnessP, hn.ne'] using congrFun e 0
  have y : Q n ≠ 0 := by
    intro e
    simpa [triadWitnessQ, hn.ne'] using congrFun e 1
  have z : K n ≠ 0 := by
    intro e
    simpa [triadWitnessK, hn.ne'] using congrFun e 0
  exact ((witness_pair_data _ 1 _ x rfl).add
    (witness_pair_data _ 2 _ y rfl)).add (witness_pair_data _ 2 _ z rfl)

theorem witness_lengths (n : ℕ) :
    frequency (P n) = 4 * (n : ℝ) ∧ frequency (Q n) = 3 * (n : ℝ) ∧
    frequency (K n) = 5 * (n : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply (sq_eq_sq₀ (frequency_nonneg _) (by positivity)).mp <;>
    simp [frequency, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, refVector,
      triadWitnessP,triadWitnessQ,triadWitnessK,Complex.norm_intCast,sq_abs]
  ring

theorem witness_neg (k : RefGrid) : frequency (-k) = frequency k := by
  have e : refVector (-k) = -refVector k := by ext; simp [refVector]
  rw [frequency,e,norm_neg,frequency]

def witnessSupport (n : ℕ) : Finset RefGrid :=
  {P n, -P n, Q n, -Q n, K n, -K n}

theorem witness_off (n : ℕ) (b : ℝ) (i : RefGrid) (hi : i ∉ witnessSupport n) :
    W n b i = 0 := by
  simp only [witnessSupport,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi
  have zero (j : Fin 3) : (EuclideanSpace.single j 0 : RefSpace) = 0 := by
    simp [EuclideanSpace.single]
  simp [triadWitness,witnessPair,h₁,h₂,h₃,h₄,h₅,h₆,zero]

theorem witness_subset (cut : 5 * (n : ℝ) ≤ N) :
    witnessSupport n ⊆ (log_finite N).toFinset := by
  intro i hi
  rw [Set.Finite.mem_toFinset]
  change frequency i ≤ N
  simp only [witnessSupport,Finset.mem_insert,Finset.mem_singleton] at hi
  obtain ⟨hp,hq,hk⟩ := witness_lengths n
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [witness_neg,hp,hq,hk] <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem witness_modes (hn : 0 < n) (b : ℝ) :
    W n b (P n) = EuclideanSpace.single 1 (Complex.I * b) ∧
    W n b (-P n) = EuclideanSpace.single 1 (-(Complex.I * b)) ∧
    W n b (Q n) = EuclideanSpace.single 2 1 ∧
    W n b (-Q n) = EuclideanSpace.single 2 1 ∧
    W n b (K n) = EuclideanSpace.single 2 1 ∧
    W n b (-K n) = EuclideanSpace.single 2 1 := by
  have zero (j : Fin 3) : (EuclideanSpace.single j 0 : RefSpace) = 0 := by
    simp [EuclideanSpace.single]
  have h₃ : 3 * (n : ℤ) ≠ -(3 * (n : ℤ)) := by omega
  have h₄ : 4 * (n : ℤ) ≠ -(4 * (n : ℤ)) := by omega
  simp [triadWitness,witnessPair,h₃,h₄,zero,funext_iff,Fin.forall_fin_succ,triadWitnessP,
    triadWitnessQ,triadWitnessK,hn.ne',neg_eq_iff_eq_neg]

theorem witness_sum (hn : 0 < n) (f : RefGrid → ℝ) :
    ∑ i ∈ witnessSupport n, f i = f (P n) + (f (-P n) + (f (Q n) +
      (f (-Q n) + (f (K n) + f (-K n))))) := by
  unfold witnessSupport
  have h₃ : 3 * (n : ℤ) ≠ -(3 * (n : ℤ)) := by omega
  have h₄ : 4 * (n : ℤ) ≠ -(4 * (n : ℤ)) := by omega
  simp (disch := simp [funext_iff,Fin.forall_fin_succ,triadWitnessP,triadWitnessQ,
    triadWitnessK,hn.ne',h₃,h₄,neg_eq_iff_eq_neg]) only [Finset.sum_insert,Finset.sum_singleton]

theorem triad_witness_kinetic (hn : 0 < n) (cut : 5 * (n : ℝ) ≤ N) (b : ℝ) :
    logKinetic N (W n b) = 4 + 2 * b^2 := by
  rw [logKinetic, ← Finset.sum_subset (witness_subset cut)
    (fun i _ hi => by simp [witness_off _ _ _ hi]), witness_sum hn]
  obtain ⟨p,p',q,q',k,k'⟩ := witness_modes hn b
  simp [p,p',q,q',k,k',EuclideanSpace.single,PiLp.norm_single,sq_abs]
  ring

theorem witness_shift (hn : 0 < n) (b : ℝ) :
    W n b (K n - Q n) = EuclideanSpace.single 1 (Complex.I * b) ∧
    W n b (-K n - -Q n) = EuclideanSpace.single 1 (-(Complex.I * b)) ∧
    W n b (K n - -Q n) = 0 ∧ W n b (-K n - Q n) = 0 := by
  have e : K n - Q n = P n := by
    ext j
    fin_cases j <;> simp [triadWitnessK,triadWitnessQ,triadWitnessP]
  have e' : -K n - -Q n = -P n := by rw [← e]; abel
  rw [e,e']
  refine ⟨(witness_modes hn b).1,(witness_modes hn b).2.1,?_,?_⟩ <;>
    apply witness_off <;>
    simp [witnessSupport,funext_iff,Fin.forall_fin_succ,triadWitnessK,triadWitnessQ,
      triadWitnessP,hn.ne'] <;> omega

private theorem witness_exchange (v : Spectrum) (i j : RefGrid) :
    triExchange v i j = -(Complex.I * ⟪refVector i, v (i-j)⟫_ℂ * ⟪v i,v j⟫_ℂ).re := rfl

theorem triad_witness_exchange (hn : 0 < n) (b : ℝ) :
    triExchange (W n b) (K n) (Q n) = 3 * n * b ∧
    triExchange (W n b) (Q n) (K n) = -(3 * n * b) ∧
    triExchange (W n b) (-K n) (-Q n) = 3 * n * b := by
  obtain ⟨_,_,q,q',k,k'⟩ := witness_modes hn b
  obtain ⟨p,p',_,_⟩ := witness_shift hn b
  have f : triExchange (W n b) (K n) (Q n) = 3 * n * b := by
    rw [witness_exchange,p,k,q,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
    norm_num [refVector,triadWitnessK,EuclideanSpace.single]
    ring
  refine ⟨f,by rw [tri_swap (triad_witness_data hn b), f],?_⟩
  rw [witness_exchange,p',k',q',EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  norm_num [refVector,triadWitnessK,EuclideanSpace.single]
  ring

theorem triad_witness_velocity (hn : 0 < n) (b : ℝ) :
    velocity frequency (inverseWeight (W n b)) = W n b := by
  funext i
  by_cases hz : i = 0
  · simp [velocity,inverseWeight,hz,(triad_witness_data hn b).mean]
  rw [velocity,inverseWeight,smul_smul,frequency,mul_inv_cancel₀ (mt (ref_length_zero i).mp hz),
    one_smul]

private def witnessWork (v : Spectrum) (h : ℝ) (i j : RefGrid) : ℝ :=
  if h < frequency j ∧ h < frequency i - frequency j then
    (frequency i ^ 2 - frequency j ^ 2) * triExchange v i j
  else 0

private theorem witness_finite (hn : 0 < n) (cut : 5 * (n : ℝ) ≤ N) (b h : ℝ) :
    farFlow N (fun _ => inverseWeight (W n b)) h 0 =
      ∑ i ∈ witnessSupport n, ∑ j ∈ witnessSupport n, witnessWork (W n b) h i j := by
  simp only [farFlow,Finset.sum_filter,triad_witness_velocity hn b]
  symm
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_subset (witness_subset cut)
    (f := witnessWork (W n b) h i) ?_).trans (Finset.sum_subset (witness_subset cut) ?_)
  · intro j _ hj
    simp [witnessWork,witness_exchange,witness_off _ _ _ hj]
  intro i _ hi
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [witnessWork,witness_exchange,witness_off _ _ _ hi]

private theorem witness_orthogonal (v : Spectrum) (h : ℝ) (i j : RefGrid)
    (orth : ⟪v i,v j⟫_ℂ = 0) : witnessWork v h i j = 0 := by
  simp [witnessWork,witness_exchange,orth]

private theorem witness_orth (hn : 0 < n) (b h : ℝ) :
    witnessWork (W n b) h (P n) (Q n) = 0 ∧
    witnessWork (W n b) h (P n) (-Q n) = 0 ∧
    witnessWork (W n b) h (-P n) (Q n) = 0 ∧
    witnessWork (W n b) h (-P n) (-Q n) = 0 ∧
    witnessWork (W n b) h (K n) (P n) = 0 ∧
    witnessWork (W n b) h (K n) (-P n) = 0 ∧
    witnessWork (W n b) h (-K n) (P n) = 0 ∧
    witnessWork (W n b) h (-K n) (-P n) = 0 := by
  obtain ⟨p,p',q,q',k,k'⟩ := witness_modes hn b
  repeat' first | constructor | apply witness_orthogonal
  all_goals simp [p,p',q,q',k,k',EuclideanSpace.inner_single_right,EuclideanSpace.single]

/-- Every retained pair is included, with no absolute values. Only
(k,q) and (-k,-q) contribute. The exact work has either sign. -/
theorem triad_witness_work (hn : 0 < n) (cut : 5 * (n : ℝ) ≤ N)
    (low : 0 ≤ h) (gap : h < 2 * n) (b : ℝ) :
    farFlow N (fun _ => inverseWeight (W n b)) h 0 = 96 * b * (n : ℝ)^3 := by
  rw [witness_finite hn cut]
  obtain ⟨hp,hq,hk⟩ := witness_lengths n
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := witness_orth hn b h
  obtain ⟨f,_,f'⟩ := triad_witness_exchange hn b
  obtain ⟨_,_,u,u'⟩ := witness_shift hn b
  have g : triExchange (W n b) (K n) (-Q n) = 0 := by rw [witness_exchange,u]; simp
  have g' : triExchange (W n b) (-K n) (Q n) = 0 := by simp [witness_exchange,u']
  have pq : ¬ h < 3 * n - 4 * (n : ℝ) := by linarith
  have pk : ¬ h < 4 * n - 5 * (n : ℝ) := by linarith
  have qk : ¬ h < 3 * n - 5 * (n : ℝ) := by linarith
  have hq' : h < 3 * (n : ℝ) := by linarith
  have hk' : h < 5 * n - 3 * (n : ℝ) := by linarith
  simp only [witness_sum hn,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈]
  simp [witnessWork,witness_neg,hp,hq,hk,sub_self,not_lt.mpr low,pq,pk,qk,hq',hk',f,f',g,g']
  ring

theorem triad_witness_mass (hn : 0 < n) (b : ℝ) :
    mass (W n b) = 4 + 2 * |b| := by
  rw [mass,tsum_eq_sum (s := witnessSupport n)
    (fun i hi => by simp [witness_off _ _ _ hi]),witness_sum hn]
  obtain ⟨p,p',q,q',k,k'⟩ := witness_modes hn b
  simp [p,p',q,q',k,k',EuclideanSpace.single,PiLp.norm_single]
  ring

/-- At the initial time of an actual Galerkin solution, calculate both the
signed transfer and the instantaneous dissipation from the six coefficients. -/
theorem triad_witness_initial {T b : ℝ} {z g : ℝ → Spectrum} (hn : 0 < n)
    (cut : 5 * (n : ℝ) ≤ N) (low : 0 ≤ h) (gap : h < 2 * n)
    (path : LogCut N T (W n b) z g) :
    farFlow N z h 0 = 96 * b * (n : ℝ)^3 ∧
    viscRate N z 0 = (68 + 32 * b^2) * (n : ℝ)^2 := by
  have start : z 0 = inverseWeight (W n b) := by
    funext i
    rw [path.init]
    by_cases keep : frequency i ≤ N
    · simp [keep]
    have out : i ∉ witnessSupport n := fun hi =>
      keep ((log_finite N).mem_toFinset.mp (witness_subset cut hi))
    simp [keep,inverseWeight,witness_off _ _ _ out]
  constructor
  · rw [← triad_witness_work hn cut low gap b]
    simp only [farFlow,start]
  rw [viscRate,start,triad_witness_velocity hn b, ← Finset.sum_subset (witness_subset cut)
    (fun i _ hi => by simp [witness_off _ _ _ hi]),witness_sum hn]
  obtain ⟨hp,hq,hk⟩ := witness_lengths n
  obtain ⟨p,p',q,q',k,k'⟩ := witness_modes hn b
  simp [p,p',q,q',k,k',EuclideanSpace.single,PiLp.norm_single,sq_abs,witness_neg,hp,hq,hk]
  ring

end PeriodicFlow
