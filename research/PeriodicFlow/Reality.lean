import PeriodicFlow.Characters
import PeriodicFlow.Globalize

/-! Reflection and conjugation commute with the pressure-projected Fourier equation.
Uniqueness therefore propagates Hermitian symmetry from the initial coefficients. -/

noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace ComplexConjugate

/-- Hermitian symmetry of spatial Fourier coefficients. -/
def RealCoeffs (u : RefGrid → RefSpace) : Prop :=
  ∀ k j, u (-k) j = conj (u k j)

def conjugateVec : RefSpace →L[ℝ] RefSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j => conj (v j))
      map_add' := by intro a b; ext j; simp
      map_smul' := by intro r a; ext j; simp [Complex.real_smul] }

private theorem conjugate_vec_apply (v : RefSpace) (j : Fin 3) :
    conjugateVec v j = conj (v j) := rfl

private theorem conjugate_vec_smul (c : ℂ) (v : RefSpace) :
    conjugateVec (c • v) = conj c • conjugateVec v := by
  ext j
  simp [conjugate_vec_apply]

theorem conjugate_vec_norm (v : RefSpace) : ‖conjugateVec v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, conjugate_vec_apply]

private theorem opposite_vector (k : RefGrid) : refVector (-k) = -refVector k := by
  ext j
  simp [refVector]

private theorem inner_mirror (k : RefGrid) (v : RefSpace) :
    conj ⟪refDirection (-k), v⟫_ℂ = -⟪refDirection k, conjugateVec v⟫_ℂ := by
  have neg : refDirection (-k) = -refDirection k := by
    rw [refDirection, opposite_vector, norm_neg, smul_neg, refDirection]
  simp [neg, PiLp.inner_apply, RCLike.inner_apply, conjugate_vec_apply, ref_conj]

private theorem leray_mirror (k : RefGrid) (v : RefSpace) :
    conjugateVec (leray (refDirection (-k)) v) = leray (refDirection k) (conjugateVec v) := by
  have neg : conjugateVec (refDirection (-k)) = -refDirection k := by
    rw [refDirection, opposite_vector, norm_neg, smul_neg, map_neg]
    exact congrArg Neg.neg (show conjugateVec (refDirection k) = refDirection k by
      ext j; exact ref_conj k j)
  rw [leray, map_sub, conjugate_vec_smul, inner_mirror, neg, neg_smul, smul_neg, neg_neg, leray]

def mirror (a : RefGrid → RefSpace) : RefGrid → RefSpace :=
  fun k => conjugateVec (a (-k))

private theorem mirror_pair (a : RefGrid → RefSpace) (k p : RefGrid) :
    conjugateVec (weightedPair refDirection a a (-k) (-p)) =
      -weightedPair refDirection (mirror a) (mirror a) k p := by
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  have sub : -k - -p = -(k - p) := by abel
  simp only [weightedPair, neg_eq_zero, hk, ↓reduceIte, sub, conjugate_vec_smul, map_add,
    inner_mirror, leray_mirror, mirror, map_div₀, map_one, map_ofNat, neg_smul,
    ← neg_add, smul_neg]

theorem mirror_flux (a : RefGrid → RefSpace) (ha : Summable fun k => ‖a k‖)
    (k : RefGrid) : conjugateVec (flux refDirection a (-k)) = flux refDirection (mirror a) k := by
  have hs := (convolution_bound refDirection a a ref_direction_unit ha ha).1 (-k)
  rw [flux, conjugate_vec_smul, bilinear, conjugateVec.map_tsum hs,
    ← (Equiv.neg RefGrid).tsum_eq, flux, bilinear]
  simp only [Equiv.neg_apply, mirror_pair, tsum_neg, map_neg, Complex.conj_I, neg_neg,
    smul_neg, neg_smul]

theorem mirror_velocity (a : RefGrid → RefSpace) :
    mirror (velocity (fun k => ‖refVector k‖) a) =
      velocity (fun k => ‖refVector k‖) (mirror a) := by
  funext k
  rw [mirror, velocity, opposite_vector, norm_neg, map_smul, velocity, mirror]

private theorem mirror_segment {u : ℝ → RefGrid → RefSpace} {T : ℝ}
    (hu : Segment refDirection (fun k => ‖refVector k‖) T u) :
    Segment refDirection (fun k => ‖refVector k‖) T (fun s => mirror (u s)) := by
  constructor
  · intro j
    obtain ⟨hc, f, hf0, hf, upper⟩ := hu.smooth j
    refine ⟨fun k => continuousOn_const.smul
      (conjugateVec.continuous.comp_continuousOn (hu.smooth.base.cont (-k))),
      fun k => f (-k), fun k => hf0 (-k), (Equiv.neg RefGrid).summable_iff.mpr hf, ?_⟩
    intro s hs k
    simpa only [mirror, opposite_vector, norm_neg, norm_smul, conjugate_vec_norm]
      using upper s hs (-k)
  · intro k s hs
    have hv := hu.smooth.velocities.base.series s (Ioo_subset_Icc_self hs)
    have hd := conjugateVec.hasFDerivAt.comp_hasDerivAt s (hu.eqn (-k) s hs)
    rw [map_sub, mirror_flux _ hv k, mirror_velocity, opposite_vector, norm_neg, map_smul] at hd
    exact hd

private theorem segment_real {u : ℝ → RefGrid → RefSpace} {S t : ℝ}
    (hu : Segment refDirection (fun k => ‖refVector k‖) S u)
    (hx : RealCoeffs (u 0)) (ht : t ∈ Icc (0:ℝ) S) : RealCoeffs (u t) := by
  have eq : u 0 = mirror (u 0) := by
    symm
    ext k j
    rw [mirror, conjugate_vec_apply, hx k j, Complex.conj_conj]
  have hv := (mirror_segment hu).evolution ref_direction_unit (fun _ => norm_nonneg _)
    ref_length_add
  have he : u t = mirror (u t) := evolution_unique ref_direction_unit (fun _ => norm_nonneg _)
    (hu.evolution ref_direction_unit (fun _ => norm_nonneg _) ref_length_add) hv eq t ht
  intro k j
  have hm := congrFun he (-k)
  rw [mirror, neg_neg] at hm
  exact congrArg (fun v : RefSpace => v j) hm

/-- Hermitian symmetry on a closed segment requires no continuation beyond it. -/
theorem segment_real_velocity {u : ℝ → RefGrid → RefSpace} {S t : ℝ}
    (hu : Segment refDirection (fun k => ‖refVector k‖) S u)
    (hx : RealCoeffs (u 0)) (ht : t ∈ Icc (0:ℝ) S) :
    RealCoeffs (velocity (fun k => ‖refVector k‖) (u t)) := by
  intro k j
  simp [velocity, opposite_vector, segment_real hu hx ht k j, Complex.real_smul]

theorem real_flow {x : RefGrid → RefSpace} {u : ℝ → RefGrid → RefSpace}
    (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : RealCoeffs x) (t : ℝ) (ht : 0 ≤ t) : RealCoeffs (u t) := by
  exact segment_real (hu.2.1 t ht) (by rwa [hu.1]) (right_mem_Icc.mpr ht)

theorem real_velocity {x : RefGrid → RefSpace} {u : ℝ → RefGrid → RefSpace}
    (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : RealCoeffs x) (t : ℝ) (ht : 0 ≤ t) :
    RealCoeffs (velocity (fun k => ‖refVector k‖) (u t)) := by
  intro k j
  simp [velocity, opposite_vector, real_flow hu hx t ht k j, Complex.real_smul]

/-- Reflection of frequency conjugates the spatial character. -/
theorem ref_character_neg (k : RefGrid) (x : Fin 3 → ℝ) :
    refCharacter (-k) x = conj (refCharacter k x) := by
  simp [refCharacter, ← Complex.exp_conj, Finset.sum_neg_distrib]

/-- Every component of the absolutely convergent spatial series is real. -/
theorem real_synthesis (a : RefGrid → RefSpace) (ha : RealCoeffs a)
    (hs : Summable fun k => ‖a k‖) (x : Fin 3 → ℝ) (j : Fin 3) :
    ((∑' k, refCharacter k x • a k) j).im = 0 := by
  have series : Summable fun k => refCharacter k x • a k := by
    refine hs.of_norm_bounded fun k => ?_
    rw [norm_smul, refCharacter, Complex.norm_exp_ofReal_mul_I, one_mul]
  have sym : conjugateVec (∑' k, refCharacter k x • a k) =
      ∑' k, refCharacter k x • a k := by
    rw [conjugateVec.map_tsum series]
    refine Eq.trans ?_ ((Equiv.neg RefGrid).tsum_eq (fun k => refCharacter k x • a k))
    refine tsum_congr fun k => ?_
    rw [Equiv.neg_apply, ref_character_neg, conjugate_vec_smul]
    have eq : conjugateVec (a k) = a (-k) := PiLp.ext (fun i => (ha k i).symm)
    rw [eq]
  exact Complex.conj_eq_iff_im.mp (congrArg (fun v : RefSpace => v j) sym)

/-- The physical velocity from normalized real data is real throughout the half-line. -/
theorem real_flow_synthesis {x : RefGrid → RefSpace} {u : ℝ → RefGrid → RefSpace}
    (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : RealCoeffs x) (t : ℝ) (ht : 0 ≤ t) (p : Fin 3 → ℝ) (j : Fin 3) :
    ((∑' k, refCharacter k p • velocity (fun l => ‖refVector l‖) (u t) k) j).im = 0 :=
  real_synthesis _ (real_velocity hu hx t ht)
    ((hu.2.1 t ht).smooth.velocities.base.series t (right_mem_Icc.mpr ht)) p j

end PeriodicFlow
