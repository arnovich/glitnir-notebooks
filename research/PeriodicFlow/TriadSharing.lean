import PeriodicFlow.TriadDirection

/-! Two frequency triangles sharing a transporting velocity must
draw their projections from the same unit vector. -/
namespace PeriodicFlow
open scoped InnerProductSpace

def TriadSharingRule : Prop :=
  ∀ x y c : ℝ, 0 ≤ c → (x^2+y^2)^2 ≤ x^2 + 2*x*y*c + y^2 → x^2+y^2 ≤ 1+c

theorem triad_sharing_rule : TriadSharingRule := by
  intro x y c hc h
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with zero | pos
  · linarith only [zero,hc]
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,mul_nonneg hc (sq_nonneg (x-y))]

private theorem pair_norm {u v : RefSpace} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (x y : ℂ) :
    ‖x • u + y • v‖^2 ≤ ‖x‖^2 + 2*‖x‖*‖y‖*‖⟪u,v⟫_ℂ‖ + ‖y‖^2 := by
  have cap (a : ℂ) (z : RefSpace) (h : ‖z‖ ≤ 1) : ‖a • z‖^2 ≤ ‖a‖^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  rw [norm_add_sq (𝕜 := ℂ)]
  refine add_le_add (add_le_add (cap _ _ hu) ?_) (cap _ _ hv)
  refine (mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
  ring

theorem triad_two_projections (rule : TriadSharingRule) {u v z : RefSpace}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖⟪u,z⟫_ℂ‖^2 + ‖⟪v,z⟫_ℂ‖^2 ≤ 1 + ‖⟪u,v⟫_ℂ‖ := by
  let x := ⟪u,z⟫_ℂ
  let y := ⟪v,z⟫_ℂ
  let w := x • u + y • v
  have eq : ‖⟪w,z⟫_ℂ‖ = ‖x‖^2 + ‖y‖^2 := by
    unfold w
    rw [inner_add_left,inner_smul_left,inner_smul_left]
    change ‖starRingEnd ℂ x * x + starRingEnd ℂ y * y‖ = _
    rw [Complex.conj_mul',Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have bound : ‖⟪w,z⟫_ℂ‖ ≤ ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  apply rule _ _ _ (norm_nonneg _)
  rw [eq] at bound
  exact (pow_le_pow_left₀ (by positivity) bound 2).trans (pair_norm hu hv x y)

theorem triad_sharing_bound (angle : SignedAngleRule) (share : TriadSharingRule)
    {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid)
    (same : k-q = l-r) :
    triadEfficiency K v k q ^ 2 + triadEfficiency K v l r ^ 2 ≤
      1 + ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖ := by
  have first := triad_direction_bound angle phys K k q
  rw [same] at first
  have second := triad_direction_bound angle phys K l r
  exact (add_le_add (pow_le_pow_left₀ (triad_efficiency_nonneg _ _ _ _) first 2)
    (pow_le_pow_left₀ (triad_efficiency_nonneg _ _ _ _) second 2)).trans
    (triad_two_projections share (triad_unit_bound _) (triad_unit_bound _) (triad_unit_bound _))

theorem triad_incompatible (angle : SignedAngleRule) (share : TriadSharingRule)
    {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid)
    (same : k-q = l-r) {a : ℝ} (pos : 0 ≤ a)
    (sep : 1 + ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖ ≤ 2*a^2) :
    triadEfficiency K v k q ≤ a ∨ triadEfficiency K v l r ≤ a := by
  by_contra! h
  have pay := (triad_sharing_bound angle share phys K k q l r same).trans sep
  linarith only [pay,pow_lt_pow_left₀ h.1 pos (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ h.2 pos (by decide : 2 ≠ 0)]

end PeriodicFlow
