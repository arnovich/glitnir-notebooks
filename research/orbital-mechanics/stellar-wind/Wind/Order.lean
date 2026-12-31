import Wind.Model

/-! The comparison estimate gives monotone radius, rigidity at equal
radius and continuity of both terminal coordinates. -/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F δ : ℝ} {z u a r p q R P f : ℝ → ℝ}

lemma Difference.order (d : Difference T 0 z u a)
    (ht : T ∈ Icc 0 (π/2)) (hz : z 0 = 0) (hu : 0 ≤ u 0) :
    0 ≤ z T ∧ (z T ≤ 0 → ∀ t ∈ Icc 0 T, z t = 0) := by
  have hy (t : ℝ) (h : t ∈ Icc 0 T) : 0 ≤ Y z u t := by
    simpa using ((d.restrict h.2).barrier (in_window ht h) le_rfl hz hu).2
  have hm := rising (d.cx ht) (d.dx ht) (fun t h =>
    div_nonneg (hy t (Ioo_subset_Icc_self h)) (sq_nonneg _))
  have h₀ : X z 0 = 0 := by simp [X,hz]
  have hx (t : ℝ) (h : t ∈ Icc 0 T) : 0 ≤ X z t :=
    h₀.ge.trans (hm (left_mem_Icc.mpr ht.1) h h.1)
  have he := right_mem_Icc.mpr ht.1
  refine ⟨by simpa using (le_div_iff₀ (weight_pos ht)).mp (hx T he),?_⟩
  intro hn t h
  have hh : X z T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn (weight_pos ht).le
  have hh' : X z t = 0 := ((hm h he h.2).trans hh).antisymm (hx t h)
  exact (div_eq_zero_iff.mp hh').resolve_right (weight_pos (in_window ht h)).ne'

lemma Track.defect (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hδ : 0 ≤ δ)
    (hl : ∀ t ∈ Icc 0 T, f t ≤ q t + δ) :
    Difference T δ (fun t => r t - R t) (fun t => p t - P t)
      (fun t => force (q t) (r t) - force (f t) (R t)) := by
  obtain ⟨_,m⟩ := n.physical
  obtain ⟨_,k⟩ := b.physical
  refine ⟨m.cr.sub k.cr,m.cp.sub k.cp,fun t h => (m.dr t h).sub (k.dr t h),
    fun t h => (m.dp t h).sub (k.dp t h),?_⟩
  intro t h
  have hu := Ioo_subset_Icc_self h
  have hw := in_window ht hu
  exact controlled_force ((b.restrict hu).mass hu.1) ((n.restrict hu).outside hw)
    ((b.restrict hu).outside hw) (weight_pos hw) (weight_bounds hw).2.1 hδ (hl t hu)

lemma Track.order (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hl : ∀ t ∈ Icc 0 T, f t ≤ q t) :
    R T ≤ r T ∧ (r T ≤ R T → EqOn r R (Icc 0 T)) := by
  obtain ⟨_,m⟩ := n.physical
  obtain ⟨_,k⟩ := b.physical
  have d := n.defect b ht (δ := 0) le_rfl (fun t h => by simpa using hl t h)
  have h := d.order ht (by simp [m.r0,k.r0]) (by simp [m.p0,k.p0])
  exact ⟨sub_nonneg.mp h.1,fun he _ hu => sub_eq_zero.mp (h.2 (sub_nonpos.mpr he) _ hu)⟩

lemma Track.backwards (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hl : ∀ t ∈ Icc s T, f t ≤ q t) (hr : r T = R T) (hp : p T ≤ P T) :
    R s ≤ r s ∧ (r s ≤ R s → EqOn r R (Icc s T)) := by
  obtain ⟨_,m⟩ := n.physical
  obtain ⟨_,k⟩ := b.physical
  let L := T - s
  let Z := fun t => r (T-t) - R (T-t)
  let U := fun t => P (T-t) - p (T-t)
  let A := fun t => force (q (T-t)) (r (T-t)) - force (f (T-t)) (R (T-t))
  have hw : L ∈ Icc 0 (π/2) := ⟨sub_nonneg.mpr hs.2,(sub_le_self T hs.1).trans ht.2⟩
  have hc : ContinuousOn (fun t => T-t) (Icc 0 L) := continuousOn_const.sub continuousOn_id
  have maps : MapsTo (fun t => T-t) (Icc 0 L) (Icc 0 T) := by
    intro t h
    have hh : t ≤ T-s := h.2
    exact ⟨by linarith [hs.1],sub_le_self _ h.1⟩
  have inside {t : ℝ} (h : t ∈ Ioo 0 L) : T-t ∈ Ioo 0 T := by
    have hh : t < T-s := h.2
    exact ⟨by linarith [hs.1],sub_lt_self _ h.1⟩
  have d : Difference L 0 Z U A := by
    refine ⟨(m.cr.sub k.cr).comp hc maps,(k.cp.sub m.cp).comp hc maps,?_,?_,?_⟩
    · intro t h
      convert ((m.dr _ (inside h)).sub (k.dr _ (inside h))).comp t
        ((hasDerivAt_id' t).const_sub T) using 1
      · rfl
      unfold U
      ring
    · intro t h
      convert ((k.dp _ (inside h)).sub (m.dp _ (inside h))).comp t
        ((hasDerivAt_id' t).const_sub T) using 1
      · rfl
      unfold A force
      ring
    · intro t h
      have hh : t < T-s := h.2
      have hu := Ioo_subset_Icc_self (inside h)
      have hi := in_window ht hu
      have ht' := in_window hw (Ioo_subset_Icc_self h)
      have hb := hl (T-t) ⟨by linarith,hu.2⟩
      exact controlled_force ((b.restrict hu).mass hu.1) ((n.restrict hu).outside hi)
        ((b.restrict hu).outside hi) (weight_pos ht') (weight_bounds ht').2.1 le_rfl
        (by simpa using hb)
  have h := d.order hw (by simp [Z,hr]) (by simpa [U] using hp)
  have he : Z L = r s - R s := by simp [L,Z]
  refine ⟨sub_nonneg.mp (he ▸ h.1),?_⟩
  intro hh t hu
  have hi : T-t ∈ Icc 0 L := ⟨sub_nonneg.mpr hu.2,sub_le_sub_left hu.1 T⟩
  have hz : Z L ≤ 0 := he.trans_le (sub_nonpos.mpr hh)
  simpa [Z,sub_eq_zero] using h.2 hz _ hi

lemma Track.transformed_bound (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hδ : 0 ≤ δ)
    (hl : ∀ t ∈ Icc 0 T, f t ≤ q t + δ) :
    -(exp (132*T)*δ) ≤ (r T-R T)/weight T ∧
    -(exp (132*T)*δ) ≤ weight T*(p T-P T) - rate T*(r T-R T) := by
  obtain ⟨_,m⟩ := n.physical
  obtain ⟨_,k⟩ := b.physical
  exact (n.defect b ht hδ hl).barrier ht hδ (by simp [m.r0,k.r0]) (by simp [m.p0,k.p0])

/-- A coarse global estimate is enough to get continuity of the terminal
state as a function of the two pulse parameters. -/
theorem Track.stability (n : Track T F q r p) (b : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hδ : 0 ≤ δ)
    (hl : ∀ t ∈ Icc 0 T, |q t - f t| ≤ δ) :
    max |r T-R T| |p T-P T| ≤ (64*exp (132*T)) * δ := by
  let B := exp (132*T)*δ
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨ha,hc⟩ := n.transformed_bound b ht hδ
    (fun t h => by linarith [(abs_le.mp (hl t h)).1])
  obtain ⟨hd,he⟩ := b.transformed_bound n ht hδ
    (fun t h => by linarith [(abs_le.mp (hl t h)).2])
  have hw := weight_pos ht
  have hv := weight_bounds ht
  have hr : |r T - R T| ≤ B := by
    have hh := mul_le_mul_of_nonneg_right hv.2.1 hb
    change -B ≤ _ at ha hd
    rw [le_div_iff₀ hw] at ha hd
    rw [abs_le]
    constructor <;> linarith
  have hy : |rate T * (r T - R T)| ≤ 3 * B := by
    rw [abs_mul]
    exact mul_le_mul hv.2.2 hr (abs_nonneg _) (by norm_num)
  have hp : |weight T*(p T-P T)| ≤ 4*B := by
    change -B ≤ _ at hc he
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  rw [abs_mul,abs_of_pos hw] at hp
  have h₀ := mul_le_mul_of_nonneg_right hv.1 (abs_nonneg (p T-P T))
  rw [mul_assoc]
  exact max_le (by change _ ≤ 64*B; linarith) (by change _ ≤ 64*B; linarith)

end Wind
