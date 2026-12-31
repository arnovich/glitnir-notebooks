import Band.Calibration

/-! # A comparison principle at the simple ceiling

A test J may fail to decrease if the controls are imperfect. We allow
a derivative error bounded by a constant times the product of the
instantaneous intermediate norm and the proportionality error.
The integral of the latter squared is charged to the remaining
gap to the ceiling. This works even for unbounded experiment lengths. -/
namespace Chain.Band.Scale
open Set
noncomputable section

variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (q : Scale g K P S)

def err (a b p s : ℝ) : ℝ := (p/q.M-a)^2+(s/q.N-b)^2

private theorem rate (x a b y p s : ℝ) :
    2*(x-q.left)*(-(p*a)) + 2*a*(p*x-g*a-K*b) + 2*b*(K*a-g*b-s*y) +
    2*y*(s*b) + 4*g/q.N*(s*b) =
      2*g/q.M^2*p^2 + 2*g/q.N^2*s^2 - 2*g*q.err a b p s := by
  have hm := q.hm
  have hn := q.hn
  unfold left err
  field_simp
  ring

private theorem denergy (hz : Motion g K p s l r z) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun t => q.energy (z.x t) (z.a t) (z.b t) (z.y t))
      (2*g/q.M^2*(p t)^2 + 2*g/q.N^2*(s t)^2 - 2*g*q.err (z.a t) (z.b t) (p t) (s t))
      (Icc l r) t := by
  have h := hz.output t ht
  refine (((((((hz.input t ht).sub_const q.left).pow 2).add ((hz.first t ht).pow 2)).add
    ((hz.second t ht).pow 2)).add (h.pow 2)).add (h.const_mul (4*g/q.N))).congr_deriv ?_
  rw [← q.rate]
  ring

private theorem losses (hz : Motion g K p s l r z) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (population z) (-2*g*((z.a t)^2+(z.b t)^2)) (Icc l r) t := by
  refine (((((hz.input t ht).pow 2).add ((hz.first t ht).pow 2)).add
    ((hz.second t ht).pow 2)).add ((hz.output t ht).pow 2)).congr_deriv ?_
  ring

private theorem meter (hp : Continuous p) (l t : ℝ) :
    HasDerivAt (fluence p l) ((p t)^2) t :=
  intervalIntegral.integral_hasDerivAt_right ((hp.pow 2).intervalIntegrable _ _)
    (hp.pow 2).aestronglyMeasurable.stronglyMeasurableAtFilter (hp.pow 2).continuousAt

/-- A test for a necessary endpoint inequality. Only its restriction
to actual trajectories needs to be differentiated. -/
def Test (J : ℝ → ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}, Motion g K p s l r z → Prepared z l →
    ∀ t ∈ Icc l r, ∃ d : ℝ,
      HasDerivWithinAt (fun u => J (z.x u) (z.a u) (z.b u) (z.y u)) d (Icc l r) t ∧
      ∀ j : ℝ, 0 ≤ j → 2*j*d ≤ j^2*C*((z.a t)^2+(z.b t)^2)+q.err (z.a t) (z.b t) (p t) (s t)

private theorem paid {J : ℝ → ℝ → ℝ → ℝ → ℝ} {C j : ℝ} (hC : 0 ≤ C) (hj : 0 ≤ j)
    (hJ : q.Test J C) (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l)
    (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    q.energy (z.x r) (z.a r) (z.b r) (z.y r) +
      4*g*j*(J (z.x r) (z.a r) (z.b r) (z.y r)-J 1 0 0 0) ≤ q.full+j^2*C := by
  let V := fun t => q.energy (z.x t) (z.a t) (z.b t) (z.y t) +
    4*g*j*J (z.x t) (z.a t) (z.b t) (z.y t) + j^2*C*population z t -
    2*g/q.M^2*fluence p l t - 2*g/q.N^2*fluence s l t
  have H (t : ℝ) (ht : t ∈ Icc l r) : ∃ d ≤ 0, HasDerivWithinAt V d (Icc l r) t := by
    obtain ⟨d,hd,h⟩ := hJ hz iz t ht
    refine ⟨_,?_,(((((q.denergy hz t ht).add (hd.const_mul (4*g*j))).add
      ((losses hz t ht).const_mul (j^2*C))).sub
      ((meter hp l t).hasDerivWithinAt.const_mul (2*g/q.M^2))).sub
      ((meter hs l t).hasDerivWithinAt.const_mul (2*g/q.N^2)))⟩
    have hg := q.hg
    linear_combination 2*g*(h j hj)
  have he : V r ≤ V l := by
    choose! d hd hd' using H
    exact (Shoot.decreasing hd' hd) (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  have base : V l = q.energy 1 0 0 0 + 4*g*j*J 1 0 0 0 + j^2*C := by
    simp [V,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2,population,fluence]
  rw [base] at he
  unfold V at he
  have h : 0 ≤ population z r := by unfold population; positivity
  have hg := q.hg
  rw [← q.available]
  linear_combination he + 2*g/q.M^2*bp + 2*g/q.N^2*bs + j^2*C*h

theorem necessary {J : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (sharp : IsLUB (joint g K P S) (envelope g K P S))
    (hC : 0 ≤ C) (hJ : q.Test J C)
    (hc : Continuous (fun v : Rigidity.Vector => J (v 0) (v 1) (v 2) (v 3))) :
    J q.left 0 0 q.A ≤ J 1 0 0 0 := by
  by_contra! h
  let j := g*(J q.left 0 0 q.A-J 1 0 0 0)/(C+1)
  have hg := q.hg
  have hj : 0 < j := div_pos (mul_pos hg (sub_pos.mpr h)) (by positivity)
  have hj' : j*(C+1) = g*(J q.left 0 0 q.A-J 1 0 0 0) := div_mul_cancel₀ _ (by positivity)
  let f := fun v : Rigidity.Vector =>
    let e := q.energy (v 0) (v 1) (v 2) (v 3)-q.full
    max e (e+4*g*j*(J (v 0) (v 1) (v 2) (v 3)-J 1 0 0 0)-j^2*C)
  have hf : Continuous f := by
    have he : Continuous (fun v : Rigidity.Vector => q.energy (v 0) (v 1) (v 2) (v 3)-q.full) := by
      unfold energy
      fun_prop
    exact he.max ((he.add (continuous_const.mul (hc.sub continuous_const))).sub continuous_const)
  suffices ∃ U < envelope g K P S, ∀ z ∈ joint g K P S, z ≤ U by
    obtain ⟨U,hu,hU⟩ := this
    exact hu.not_ge (sharp.2 fun _ hz => hU _ hz)
  apply Rigidity.compact_gap hg f hf
  · intro l r p s z hlr hp hs hz iz bp bs _
    have a := q.paid hC le_rfl hJ hlr hp hs hz iz bp bs
    have b := q.paid hC hj.le hJ hlr hp hs hz iz bp bs
    refine max_le ?_ ?_ <;> change _ ≤ (0:ℝ) <;> norm_num at a <;> linarith! only [a,b]
  intro v hy h
  obtain ⟨hr,hh⟩ := max_le_iff.mp h
  by_contra! hbad
  rw [← q.aim] at hbad
  have he := sq_le_sq.mp hbad
  rw [abs_of_pos q.ha,abs_of_nonneg hy] at he
  obtain ⟨e,a,b,y⟩ := q.forced he (sub_nonpos.mp hr)
  change q.energy (v 0) (v 1) (v 2) (v 3)-q.full+4*g*j*
    (J (v 0) (v 1) (v 2) (v 3)-J 1 0 0 0)-j^2*C ≤ 0 at hh
  rw [e,a,b,y,show q.energy q.left 0 0 q.A = q.full by simp [energy,full]] at hh
  linarith only [hh,congrArg (j * ·) hj',mul_nonneg (sq_nonneg j) hC,sq_pos_of_pos hj]

end
end Chain.Band.Scale
