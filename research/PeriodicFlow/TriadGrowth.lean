import PeriodicFlow.TriadPacking

/-! Disjoint output grids give a lower bound linear in the number of
squarings of the output radius. The cutoff threshold may depend on that
radius. -/
namespace PeriodicFlow
open Filter Set

variable {Z : Spectrum} {T U : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hu : 0 < U) (before : U < firstObstruction Z)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule)
include cuts data ht fail hu before rule threshold

/-- All larger output radii inherit the lower bound. The base B is fixed
before choosing the number of charges or the Galerkin cutoff. -/
theorem triad_late_growth_above :
    ∃ B : ℝ, 1 < B ∧ ∀ ℓ : ℕ, ∀ K : ℝ, B^(2^ℓ : ℕ) ≤ K →
      ∀ᶠ n in atTop, (ℓ:ℝ)*(octaveFloor/2) ≤
        ∫ t in U..firstObstruction Z, triadPrefix (2^n) (u n) K t := by
  obtain ⟨_,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨W₀,one,burst⟩ := triad_late_burst cuts data ht fail hu before rule threshold
  let b := max 1 ((4*mass Z^2+1)/(16*octaveFloor))
  let B := b * max 2 W₀
  let H := fun ℓ : ℕ => B^(2^ℓ : ℕ) / b
  have hb : 1 ≤ b := le_max_left _ _
  have pos := zero_lt_one.trans_le hb
  have large : max 2 W₀ ≤ B :=
    le_mul_of_one_le_left ((zero_le_one.trans one).trans (le_max_right _ _)) hb
  have big : 1 < B := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2)
    ((le_max_left _ _).trans large)
  have lower (ℓ : ℕ) : W₀ ≤ H ℓ := by
    refine (le_div_iff₀ pos).mpr ?_
    have power : B^1 ≤ B^(2^ℓ : ℕ) := pow_le_pow_right₀ big.le (one_le_pow₀ (by norm_num))
    rw [pow_one] at power
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) pos.le).trans power
  have grow (ℓ : ℕ) : b*(H ℓ)^2 = H (ℓ+1) := by
    unfold H
    rw [pow_succ (2:ℕ),pow_mul]
    field_simp
  have pack (ℓ : ℕ) (K : ℝ) (bound : H ℓ ≤ K) :
      ∀ᶠ n in atTop, (ℓ:ℝ)*(octaveFloor/2) ≤
        ∫ t in U..firstObstruction Z, triadPrefix (2^n) (u n) K t := by
    induction ℓ generalizing K with
    | zero =>
      refine Eventually.of_forall fun n => ?_
      rw [Nat.cast_zero,zero_mul]
      exact intervalIntegral.integral_nonneg before.le (fun t _ => triad_prefix_nonneg _ _ _ t)
    | succ ℓ ih =>
      let W := (H ℓ)^2
      have hh := one.trans (lower ℓ)
      have hp := zero_lt_one.trans_le hh
      have hw : W₀ ≤ W := (lower ℓ).trans (by
        unfold W
        rw [sq]
        exact le_mul_of_one_le_left hp.le hh)
      have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le (one.trans hw))
      filter_upwards [ih (H ℓ) le_rfl,burst W] with n cost largeBurst
      obtain ⟨j,hj,x,y,ux,xy,yv,_,pay⟩ := largeBurst W ⟨hw,le_rfl⟩
      have gap : H ℓ ≤ 2^j*Real.sqrt W :=
        (Real.le_sqrt_of_sq_le (le_refl W)).trans
          (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num)))
      have top : 2*(2^j*Real.sqrt W) ≤ K := by
        calc
          _ ≤ 2*(((4*mass Z^2+1)*W)/(32*octaveFloor)) :=
            mul_le_mul_of_nonneg_left ((octave_grid_mem hs j).mp hj).le (by norm_num)
          _ = ((4*mass Z^2+1)/(16*octaveFloor))*W := by ring
          _ ≤ b*W := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
          _ ≤ K := (grow ℓ).le.trans bound
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add cost pay).trans
        (triad_prefix_charge (cuts n) hu.le ux xy.le yv last hp gap top)
  refine ⟨B,big,fun ℓ K bound => pack ℓ K ?_⟩
  exact (div_le_self (by positivity) hb).trans bound

theorem triad_late_growth :
    ∃ B : ℝ, 1 < B ∧ ∀ ℓ : ℕ, ∀ᶠ n in atTop, (ℓ:ℝ)*(octaveFloor/2) ≤
      ∫ t in U..firstObstruction Z, triadPrefix (2^n) (u n) (B^(2^ℓ : ℕ)) t := by
  obtain ⟨B,big,all⟩ := triad_late_growth_above cuts data ht fail hu before rule threshold
  exact ⟨B,big,fun ℓ => all ℓ _ le_rfl⟩

theorem triad_late_packing (ℓ : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop, (ℓ:ℝ)*(octaveFloor/2) ≤
      ∫ t in U..firstObstruction Z, triadPrefix (2^n) (u n) H t := by
  obtain ⟨B,hb,burst⟩ := triad_late_growth cuts data ht fail hu before rule threshold
  exact ⟨B^(2^ℓ : ℕ),by positivity,burst ℓ⟩

end PeriodicFlow
