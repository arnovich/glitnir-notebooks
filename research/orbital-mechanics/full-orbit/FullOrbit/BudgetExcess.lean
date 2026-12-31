import FullOrbit.BudgetCost
import FullOrbit.BudgetRadius

/-! To bound the integrated excess, charge the climb to the maximum
radius exactly, then estimate the remaining budget at that maximum. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real MeasureTheory

variable {L a p s b : ℝ} {X Y : Arc L}

private def rad (X : Arc L) (s : ℝ) := 1/X.x s

private lemma cr (X : Arc L) : ContinuousOn (rad X) (Icc 0 L) :=
  continuousOn_const.div X.cx (fun s hs => (X.pos s hs).ne')

private lemma rpos (X : Arc L) (hs : s ∈ Icc 0 L) : 1 ≤ rad X s := by
  rw [rad,le_div_iff₀ (X.pos s hs),one_mul]
  exact X.one s hs

private lemma dr (X : Arc L) (hs : s ∈ Ioo 0 L) :
    HasDerivAt (rad X) (X.p s*rad X s^2) s := by
  have hx := X.pos s (Ioo_subset_Icc_self hs)
  convert (hasDerivAt_const s (1:ℝ)).div (X.dx s hs) hx.ne' using 1
  · rfl
  simp [rad,div_eq_mul_inv]

theorem radius_cost (X : Arc L) (hs : s ∈ Icc 0 L) :
    cost (1/X.x s) ≤ X.t s-s := by
  let G := fun t => X.t t-t-(rad X t+X.x t-2)
  have hc : ContinuousOn G (Icc 0 L) :=
    (X.ct.sub continuousOn_id).sub (((cr X).add X.cx).sub continuousOn_const)
  have hm : MonotoneOn G (Icc 0 L) := by
    apply OrbitLoss.rising (g := fun t => (1/X.x t^2-1)*(1-X.p t)) hc
    · intro t ht
      convert ((X.dt t ht).sub (hasDerivAt_id' t)).sub
        (((dr X ht).add (X.dx t ht)).sub_const 2) using 1
      simp only [rad,div_pow,one_pow]
      ring
    intro t ht
    have hu := Ioo_subset_Icc_self ht
    have hx := X.pos t hu
    apply mul_nonneg _ (sub_nonneg.mpr (speed X hu))
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    nlinarith [X.one t hu]
  have hh := hm (left_mem_Icc.mpr X.ht) hs hs.1
  simp only [G,rad,X.t0,X.x0] at hh
  rw [cost,one_div_one_div]
  linarith

theorem radius_ceiling (hx : X.t L ≤ 2*π) (hp : p ∈ Icc 0 L) (hs : s ∈ Icc 0 p)
    (hb : 1 ≤ b) (he : 2*π-p ≤ b+1/b-2) : 1/X.x s ≤ b := by
  have hu : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hp.2⟩
  have hd := X.delay hu (right_mem_Icc.mpr X.ht) hu.2
  dsimp at hd
  apply (cost_strict.le_iff_le (show 1/X.x s ∈ Ici 1 from rpos X hu) hb).mp
  exact (radius_cost X hu).trans (hd.trans (le_trans (by linarith [hp.2]) he))

theorem floor_ceiling (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π)
    (hp : p ∈ Icc 0 L) (hs : s ∈ Icc 0 p)
    (hb : 1 ≤ b) (he : 2*π-p ≤ b+1/b-2) : 1/b ≤ rho X Y s := by
  have hu : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hp.2⟩
  have h₁ := (div_le_iff₀ (X.pos s hu)).mp (radius_ceiling hx hp hs hb he)
  have h₂ := (div_le_iff₀ (Y.pos s hu)).mp (radius_ceiling hy hp hs hb he)
  rw [div_le_iff₀ (by linarith),rho]
  linarith

private def remnant (X : Arc L) (b s : ℝ) :=
  coeff b*(rad X s^2-1)-(rad X s^3-1)

private lemma crem (X : Arc L) (b : ℝ) : ContinuousOn (remnant X b) (Icc 0 L) :=
  (((cr X).pow 2).sub continuousOn_const |>.const_mul _).sub
    (((cr X).pow 3).sub continuousOn_const)

private def climb (X : Arc L) (b s : ℝ) :=
  coeff b * (rad X s + X.x s - 2) - (rad X s^2/2 + X.x s - 3/2)

private lemma climb_deriv (X : Arc L) (b : ℝ) (hs : s ∈ Ioo 0 L) :
    HasDerivAt (climb X b) (X.p s * remnant X b s) s := by
  have hd := dr X hs
  convert (((hd.add (X.dx s hs)).sub_const 2).const_mul (coeff b)).sub
    ((((hd.pow 2).div_const 2).add (X.dx s hs)).sub_const (3/2)) using 1
  · rfl
  unfold remnant
  ring

private lemma climb_bound (X : Arc L) (ha : a ∈ Icc 0 L)
    (hb : ∀ s ∈ Icc 0 a, rad X s ≤ rad X a) :
    coeff (rad X a) * cost (rad X a) - cubic (rad X a) ≤
      ∫ s in (0:ℝ)..a, remnant X (rad X a) s := by
  let b := rad X a
  have sub : Icc 0 a ⊆ Icc 0 L := Icc_subset_Icc_right ha.2
  have hr := cr X
  have hx := X.cx
  have hc : ContinuousOn (climb X b) (Icc 0 L) := by
    unfold climb
    fun_prop
  have hi : IntervalIntegrable (fun s => X.p s * remnant X b s) volume 0 a :=
    ((X.cp.mul (crem X b)).mono sub).intervalIntegrable_of_Icc ha.1
  have hj := ((crem X b).mono sub).intervalIntegrable_of_Icc (μ := volume) ha.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1 (hc.mono sub)
    (fun s hs => climb_deriv X b ⟨hs.1,hs.2.trans_le ha.2⟩) hi
  have hm := intervalIntegral.integral_mono_on ha.1 hi hj
    (fun s hs => mul_le_of_le_one_left (slack (rpos X (sub hs)) (hb s hs)) (speed X (sub hs)))
  rw [he] at hm
  have h₀ : climb X b 0 = 0 := by unfold climb rad; rw [X.x0]; ring
  have hh : climb X b a = coeff b * cost (rad X a) - cubic (rad X a) := by
    unfold climb cost cubic
    rw [show 1/rad X a = X.x a by simp [rad]]
  rwa [h₀,sub_zero,hh] at hm

private lemma integrated (hx : X.t L ≤ 2*π) (hp : p ∈ Icc 0 L)
    (hb : 1 ≤ b) (he : 2*π-p ≤ cost b) :
    (∫ s in (0:ℝ)..p, rad X s^3-1) ≤ cubic b := by
  have sub : Icc 0 p ⊆ Icc 0 L := Icc_subset_Icc_right hp.2
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.1) ((cr X).mono sub)
  have hc := climb_bound X (sub ha) (fun s hs => hm (Icc_subset_Icc_right ha.2 hs))
  have hk := coeff_pos (rpos X (sub ha))
  have hr := (crem X (rad X a)).mono sub
  have h₁ := (hr.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc (μ := volume) ha.1
  have h₂ := (hr.mono (Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc (μ := volume) ha.2
  have h₃ : 0 ≤ ∫ s in a..p, remnant X (rad X a) s :=
    intervalIntegral.integral_nonneg ha.2 (fun s hs =>
      slack (rpos X (sub (Icc_subset_Icc_left ha.1 hs))) (hm (Icc_subset_Icc_left ha.1 hs)))
  have ht := (X.strict.monotoneOn hp (right_mem_Icc.mpr X.ht) hp.2).trans hx
  have hv : (∫ s in (0:ℝ)..p, rad X s^2-1) ≤ cost b := by
    simp only [rad,div_pow,one_pow]
    have hi : IntervalIntegrable (fun s => 1/X.x s^2) volume 0 p :=
      (continuousOn_const.div ((X.cx.mono sub).pow 2)
        (fun s hs => pow_ne_zero _ (X.pos s (sub hs)).ne')).intervalIntegrable_of_Icc hp.1
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      elapsed X hp (left_mem_Icc.mpr hp.1),X.t0,
      intervalIntegral.integral_const,smul_eq_mul]
    linarith
  have hi (n : ℕ) : IntervalIntegrable (fun s => rad X s^n-1) volume 0 p :=
    ((((cr X).mono sub).pow n).sub continuousOn_const).intervalIntegrable_of_Icc hp.1
  have hh := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  unfold remnant at hh hc h₃
  rw [intervalIntegral.integral_sub ((hi 2).const_mul _) (hi 3),
      intervalIntegral.integral_const_mul] at hh
  linarith only [support (rpos X (sub ha)) hb,
    mul_le_mul_of_nonneg_left hv hk.le,hh,hc,h₃]

private lemma combine {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x+y)/(x^2*y^2)-2 ≤ ((1/x)^3-1)+((1/y)^3-1) := by
  field_simp
  linarith only [mul_nonneg (add_pos hx hy).le (sq_nonneg (x-y))]

theorem excess (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L)
    (hb : 1 ≤ b) (he : 2*π-p ≤ b+1/b-2) :
    (∫ s in (0:ℝ)..p, D X Y s-2) ≤ 2*(1+b/2)*(b+1/b-2) := by
  have sub : Icc 0 p ⊆ Icc 0 L := Icc_subset_Icc_right hp.2
  have hi (Z : Arc L) : IntervalIntegrable (fun s => rad Z s^3-1) volume 0 p :=
    (((cr Z).mono sub).pow 3 |>.sub continuousOn_const).intervalIntegrable_of_Icc hp.1
  have hd : IntervalIntegrable (fun s => D X Y s-2) volume 0 p :=
    (((cD X Y).mono sub).sub continuousOn_const).intervalIntegrable_of_Icc hp.1
  have hh := intervalIntegral.integral_mono_on hp.1 hd ((hi X).add (hi Y)) (fun s hs =>
    combine (X.pos s (sub hs)) (Y.pos s (sub hs)))
  rw [intervalIntegral.integral_add (hi X) (hi Y)] at hh
  have h := hh.trans (add_le_add (integrated hx hp hb he) (integrated hy hp hb he))
  rw [cost_eq hb,cost] at h
  linarith only [h]

theorem excess_simple (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, D X Y s-2) ≤ 2*(2+(2*π-p)/2)*(2*π-p) := by
  have hv := sub_nonneg.mpr (hp.2.trans (X.duration.trans hx))
  obtain ⟨b,hb,he⟩ := cost_root hv
  unfold cost at he
  have hh := excess hx hy hp hb.1 he.ge
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [hb.2]) hv)

end FullOrbit.Budget
