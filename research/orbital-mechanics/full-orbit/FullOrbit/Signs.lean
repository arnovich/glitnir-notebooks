import Mathlib.Analysis.Calculus.LocalExtr.Basic
import FullOrbit.Interpolate

/-! A test with alternating signs. Fill unused switch positions by
repeating the terminal angle to impose the needed zero conditions. -/
noncomputable section
namespace FullOrbit
open Set Filter

variable {L x y z s u : ℝ} {A : Field L}

structure Knots (L x y z : ℝ) : Prop where
  start : 0 < x
  left : x ≤ y
  right : y ≤ z
  finish : z ≤ L
  xy : x = y → x = L
  yz : y = z → y = L

structure Pattern (K : Test A) (x y z : ℝ) : Prop where
  zero : K.k 0 = 1
  end₁ : z = L → K.k L = 0
  end₂ : y = L → K.v L = 0
  end₃ : x = L → K.j L = 0
  first : ∀ t ∈ Ioo 0 x, 0 < K.k t
  second : ∀ t ∈ Ioo x y, K.k t < 0
  third : ∀ t ∈ Ioo y z, 0 < K.k t
  fourth : ∀ t ∈ Ioo z L, K.k t < 0

private lemma cross {f : ℝ → ℝ} (pos : ∀ t ∈ Ioo x y, 0 < f t)
    (b : x < y) (c : y < z) (cf : ContinuousOn f (Icc y z))
    (hf : HasDerivAt f u y) (hu : u ≠ 0) (hy : f y = 0)
    (ne : ∀ t ∈ Ioo y z, f t ≠ 0) : ∀ t ∈ Ioo y z, f t < 0 := by
  intro t ht
  by_contra! h
  have hm : IsLocalMin f y := by
    filter_upwards [Ioo_mem_nhds b ht.1] with s hs
    rw [hy]
    rcases lt_trichotomy s y with h₁|rfl|h₁
    · exact (pos s ⟨hs.1,h₁⟩).le
    · exact hy.ge
    by_contra! hn
    obtain ⟨a,ha,e⟩ := intermediate_value_Icc hs.2.le
      (cf.mono (Icc_subset_Icc h₁.le ht.2.le)) (show (0:ℝ) ∈ Icc (f s) (f t) from ⟨hn.le,h⟩)
    exact ne a ⟨h₁.trans_le ha.1,ha.2.trans_lt ht.2⟩ e
  exact hu (hm.hasDerivAt_eq_zero hf)

theorem Separated.signs (h : Separated A) (d : Knots L x y z) :
    ∃ K : Test A, Pattern K x y z := by
  obtain ⟨a,b,c,l,q,r⟩ := d
  have xl := b.trans (c.trans l)
  have yl := c.trans l
  obtain ⟨B⟩ := h.basis (a.le.trans xl)
  obtain ⟨K,e,hx,hy,hz,hxy,hyz,hxz⟩ := h.interpolate a b c l
  have nz : K.k 0 ≠ 0 := by rw [e]; exact one_ne_zero
  have p : ∀ t ∈ Ioo 0 x, 0 < K.k t := by
    intro t ht
    by_contra! hf
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' ht.1.le
      (K.ck.mono (Icc_subset_Icc_right (ht.2.le.trans xl)))
      (show (0:ℝ) ∈ Icc (K.k t) (K.k 0) from ⟨hf,by linarith⟩)
    have sp : 0 < s := lt_of_le_of_ne hs.1 (fun he => nz (he.symm ▸ eq))
    have sx := hs.2.trans_lt ht.2
    exact nz (B.count K sp sx.le b c l (sx.trans_le (b.trans c)) eq hx hy hz
      (fun he => (sx.ne he).elim) hxy hyz (fun he => ((sx.trans_le b).ne he).elim) hxz)
  have m : ∀ t ∈ Ioo x y, K.k t < 0 := by
    rcases b.eq_or_lt with he|bl
    · exact fun _ ht => (he.ge.not_gt (ht.1.trans ht.2)).elim
    have vl : K.v x ≠ 0 := fun hv => nz (B.count K a le_rfl b c l
      (bl.trans_le c) hx hx hy hz (fun _ => hv) hxy hyz (fun he => (bl.ne he).elim) hxz)
    apply cross p a bl (K.ck.mono (Icc_subset_Icc a.le yl)) (K.dk x ⟨a,bl.trans_le yl⟩) vl hx
    intro t ht ht'
    exact nz (B.count K a ht.1.le ht.2.le c l (bl.trans_le c) hx ht' hy hz
      (fun he => (ht.1.ne he).elim) (fun he => (ht.2.ne he).elim) hyz
      (fun he => (bl.ne he).elim) (fun he => ((ht.2.trans_le c).ne he).elim))
  have n : ∀ t ∈ Ioo y z, 0 < K.k t := by
    rcases c.eq_or_lt with he|cl
    · exact fun _ ht => (he.ge.not_gt (ht.1.trans ht.2)).elim
    have bl := lt_of_le_of_ne b (fun he => (cl.trans_le l).ne (he.symm.trans (q he)))
    have vl : K.v y ≠ 0 := fun hv => nz (B.count K a b le_rfl c l
      (bl.trans cl) hx hy hy hz hxy (fun _ => hv) hyz
      (fun he => (bl.ne he).elim) (fun he => (cl.ne he).elim))
    have py := a.trans bl
    have mn := cross (f := fun t => -K.k t) (fun t ht => neg_pos.mpr (m t ht)) bl cl
      (K.ck.neg.mono (Icc_subset_Icc py.le l)) (K.dk y ⟨py,cl.trans_le l⟩).neg
      (neg_ne_zero.mpr vl) (neg_eq_zero.mpr hy)
    intro t ht
    apply neg_neg_iff_pos.mp (mn _ t ht)
    intro s hs
    exact neg_ne_zero.mpr fun hs' => nz (h.four K a bl hs.1 hs.2 l hx hy hs' hz)
  have f : ∀ t ∈ Ioo z L, K.k t < 0 := by
    rcases l.eq_or_lt with he|ll
    · exact fun _ ht => (he.ge.not_gt (ht.1.trans ht.2)).elim
    have cl := lt_of_le_of_ne c (fun he => ll.ne (he.symm.trans (r he)))
    have bl := lt_of_le_of_ne b (fun he => (cl.trans ll).ne (he.symm.trans (q he)))
    have vl : K.v z ≠ 0 := fun hv => nz (B.count K a b c le_rfl l
      (bl.trans cl) hx hy hz hz hxy hyz (fun _ => hv)
      (fun he => ((bl.trans cl).ne he).elim) (fun he => (cl.ne he).elim))
    have pz := a.trans (bl.trans cl)
    apply cross n cl ll (K.ck.mono (Icc_subset_Icc_left pz.le)) (K.dk z ⟨pz,ll⟩) vl hz
    intro t ht ht'
    exact nz (h.four K a bl cl ht.1 ht.2.le hx hy hz ht')
  refine ⟨K,e,fun he => he ▸ hz,?_,?_,p,m,n,f⟩
  · intro he
    exact (congrArg K.v he.symm).trans (hyz (by linarith))
  intro he
  exact (congrArg K.j he.symm).trans (hxz (by linarith))

end FullOrbit
