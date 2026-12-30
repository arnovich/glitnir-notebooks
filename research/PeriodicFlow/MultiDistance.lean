import PeriodicFlow.FourierSpan
import PeriodicFlow.UnboundedFamily

/-! A planar reference omits an entire coordinate axis, while a
single-shell reference can contain at most one of the chosen radii. -/
namespace PeriodicFlow
open scoped InnerProductSpace

variable {N : ℕ} {P : Spectrum}

theorem multi_series (data : PhysicalData P) :
    Summable fun k => ‖inverseWeight P k‖ := by
  have inv : PhysicalData (inverseWeight P) :=
    inverse_data (x := mass (inverseWeight P)) ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  simpa using inv.rapid 0

private theorem missing (s : Finset (Fin N)) (data : PhysicalData P)
    (miss : ∀ i ∈ s, ∀ k, multiWave i k ≠ 0 → P k = 0) :
    s.card * multiSlope N ≤ mass (inverseWeight (multiCenter N) - inverseWeight P) := by
  rw [← multi_part s]
  have total : PhysicalData (multiCenter N) := physical_data_sum multi_wave_data
  have ser := ((multi_series total).of_norm.sub (multi_series data).of_norm).norm
  have le (k : RefGrid) : ‖inverseWeight (∑ i ∈ s, multiWave i) k‖ ≤
      ‖(inverseWeight (multiCenter N) - inverseWeight P) k‖ := by
    by_cases active : ∃ i ∈ s, multiWave i k ≠ 0
    · obtain ⟨i,hi,ne⟩ := active
      have off (j : Fin N) (diff : j ≠ i) : multiWave j k = 0 :=
        by_contra fun h => diff (multi_disjoint h ne)
      simp only [multiCenter,inverseWeight,Pi.sub_apply,Finset.sum_apply,miss i hi k ne,
        smul_zero,sub_zero]
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ => off j),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ => off j)]
    push Not at active
    rw [inverseWeight,Finset.sum_apply,Finset.sum_eq_zero active,smul_zero,norm_zero]
    exact norm_nonneg _
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le ser).tsum_le_tsum le ser

private theorem axis_miss (plane : ¬ FullSpan P) :
    ∃ b : Fin 3, ∀ m : ℤ, m ≠ 0 → P (axisKey b m) = 0 := by
  by_contra! active
  apply plane
  intro v hv
  apply PiLp.ext
  intro b
  obtain ⟨m,ne,hit⟩ := active b
  have key : refVector (axisKey b m) = EuclideanSpace.single b (m:ℂ) := by
    ext j
    by_cases h : j = b <;> simp [refVector,axisKey,EuclideanSpace.single,h]
  have eq := hv _ hit
  rw [key,EuclideanSpace.inner_single_left] at eq
  simpa [ne] using eq

theorem multi_plane (n : ℕ) (data : PhysicalData P) (plane : ¬ FullSpan P) :
    n * multiSlope (3*n) ≤ mass (inverseWeight (multiCenter (3*n)) - inverseWeight P) := by
  obtain ⟨b,absent⟩ := axis_miss plane
  let f : Fin n → Fin (3*n) := fun j => ⟨3*j.val + b.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrArg Fin.val eq
    dsimp [f] at e
    omega
  have number : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  refine le_trans (le_of_eq (congrArg (fun m : ℕ => (m:ℝ) * multiSlope (3*n)) number.symm))
    (missing _ data ?_)
  intro i hi k hk
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  have dir : multiDir (f j) = b := by
    apply Fin.ext
    dsimp [multiDir,f]
    omega
  have ne := (multi_pos (f j)).ne'
  by_cases a : k = axisKey b (multiFreq (f j))
  · exact a.symm ▸ absent _ ne
  by_cases c : k = axisKey b (-multiFreq (f j))
  · exact c.symm ▸ absent _ (neg_ne_zero.mpr ne)
  exact (hk (by simp [multiWave,axisWave,axisMode,dir,a,c])).elim

theorem multi_shell (N : ℕ) (data : PhysicalData P) {d : ℝ}
    (shell : ∀ k, P k ≠ 0 → frequency k ^ 2 = d) :
    ((N - 1 : ℕ) : ℝ) * multiSlope N ≤
      mass (inverseWeight (multiCenter N) - inverseWeight P) := by
  have pos (i : Fin N) : (0:ℝ) < multiFreq i := by exact_mod_cast multi_pos i
  have strict : StrictMono (fun i : Fin N => (multiFreq i : ℝ)^2) := by
    intro i j lt
    have high : (multiFreq i : ℝ) < multiFreq j := by linarith only [pos i,multi_gap i j lt]
    exact pow_lt_pow_left₀ high (pos i).le (by decide)
  by_cases hit : ∃ i : Fin N, (multiFreq i : ℝ)^2 = d
  · obtain ⟨i,hi⟩ := hit
    have num : (Finset.univ.erase i).card = N-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    rw [← num]
    refine missing _ data fun j hj k hk => by_contra fun ne => ?_
    have eq := shell k ne
    rw [multi_wave_radius j k hk] at eq
    exact (Finset.mem_erase.mp hj).1 (strict.injective (eq.trans hi.symm))
  have small : ((N-1 : ℕ) : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  refine le_trans (mul_le_mul_of_nonneg_right small (show 0 ≤ multiSlope N by
    unfold multiSlope; positivity)) (missing _ data fun i _ k hk => by_contra fun ne => ?_)
  exact hit ⟨i,by rw [← multi_wave_radius i k hk,shell k ne]⟩

end PeriodicFlow
