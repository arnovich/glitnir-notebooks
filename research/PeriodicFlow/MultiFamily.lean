import PeriodicFlow.MultiAxis
import PeriodicFlow.SeparatedShells

/-! Cycle the axis of differentiation and the velocity direction through
the three coordinates. Each new radius is 32 times its predecessor. -/
noncomputable section
namespace PeriodicFlow

variable {N : ℕ}

def multiDir (i : Fin N) : Fin 3 := ⟨i.val%3,by omega⟩
def multiVel (i : Fin N) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
def multiFreq (i : Fin N) : ℤ := 32^i.val
def multiSlope (N : ℕ) := 2 / Real.sqrt N

def multiWave (i : Fin N) :=
  axisWave (multiDir i) (multiVel i) (multiFreq i) (multiSlope N * multiFreq i)

def multiCenter (N : ℕ) := ∑ i : Fin N, multiWave i

theorem multi_transverse (i : Fin N) : multiDir i ≠ multiVel i := by
  intro eq
  have contra := congrArg Fin.val eq
  simp only [multiDir,multiVel] at contra
  omega

theorem multi_pos (i : Fin N) : 0 < multiFreq i := by
  unfold multiFreq
  positivity

theorem multi_gap (i j : Fin N) (lt : i < j) : 32 * (multiFreq i : ℝ) ≤ multiFreq j := by
  simp only [multiFreq,Int.cast_pow,Int.cast_ofNat]
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) lt

theorem multi_wave_data (i : Fin N) : PhysicalData (multiWave i) :=
  axis_data _ _ _ _ (multi_pos i) (multi_transverse i)

theorem multi_wave_radius (i : Fin N) (k : RefGrid) (hk : multiWave i k ≠ 0) :
    frequency k = multiFreq i :=
  axis_support _ _ _ _ (multi_pos i) k hk

theorem multi_family (N : ℕ) (w : Wind) (hw : SpatialPerturbation (3/16) w) :
    NoBlowup (field (multiCenter N) + w) := by
  have pos (i : Fin N) : (0:ℝ) < multiFreq i := by exact_mod_cast multi_pos i
  have slope : 0 ≤ multiSlope N := by unfold multiSlope; positivity
  have cap : (∑ _i : Fin N, multiSlope N ^ 2) ≤ 4 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,multiSlope,
      div_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
    rcases eq_or_ne N 0 with hz | hn
    · simp [hz]
    have hn' : 0 < (N:ℝ) := by positivity
    field_simp
    norm_num
  refine multi_wide (U := multiWave) (a := fun _ => multiSlope N) pos multi_gap cap multi_wave_data ?_ ?_ ?_ w hw
  · intro i k hk
    rw [multi_wave_radius i k hk]
  · intro i
    exact (axis_size _ _ _ _).trans_eq (abs_of_nonneg (mul_nonneg slope (pos i).le))
  exact fun i => multi_axis_cancel (multi_transverse i) _ _

end PeriodicFlow
