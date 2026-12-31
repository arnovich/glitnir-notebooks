import Population.Signal

/-! # Exact feasibility of an in-band fraction from a noisy mean

The pass readings fill [A,B], while the fail readings fill (B,D].
Here A, B and D are the readings at the latest change, the change
giving the free threshold, and the earliest change, respectively.
The open endpoint on the fail side affects exact feasibility.
-/

namespace Population
open Set
noncomputable section

/-- Mean when the passing group has weight p. -/
def blend (p x y : ℝ) := p*x+(1-p)*y

/-- Compatibility inequalities for candidate fraction p, observation M
and absolute error budget e. -/
structure Fits (A B D p M e : ℝ) : Prop where
  low : blend p A B ≤ M+e
  strict : p < 1 → blend p A B < M+e
  high : M-e ≤ blend p B D

/-- The measured population mean and the proposed true fraction. -/
def Explains (l T k p M e : ℝ) (q : Mix) : Prop :=
  q.Supported (Icc l T) ∧ q.mean (tracking T) = p ∧ |q.mean (report (1+k) T)-M| ≤ e

theorem Mix.blend_mean (q : Mix) (f : Probe) (x y : ℝ) :
    q.mean (fun u => blend (f u) x y) = blend (q.mean f) x y := by
  calc
    _ = q.mean (fun u => (x-y)*f u+y) := q.congr fun i => by unfold blend; ring
    _ = _ := by rw [q.affine]; unfold blend; ring

variable {l c T k A B D p M e : ℝ}

private theorem interpolate (ab : A < B) (bd : B < D) (hp : p ∈ Icc (0:ℝ) 1)
    (en : 0 ≤ e) (h : Fits A B D p M e) :
    ∃ x ∈ Icc A B, ∃ y ∈ Icc B D, (p < 1 → B < y) ∧ |blend p x y-M| ≤ e := by
  let L := blend p A B
  let U := blend p B D
  let m := min U (M+e)
  have diff : 0 < U-L := by
    have d := sub_pos.mpr ab
    have g := sub_pos.mpr bd
    unfold U L blend
    rcases hp.1.eq_or_lt with rfl | pos
    · linarith only [g]
    linarith only [mul_pos pos d,mul_nonneg (sub_nonneg.mpr hp.2) g.le]
  have low : L ≤ m := le_min (sub_pos.mp diff).le h.low
  have high : m ≤ U := min_le_left _ _
  let t := (m-L)/(U-L)
  have tn : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) diff.le
  have ts : t ≤ 1 := (div_le_iff₀ diff).mpr (by linarith only [high])
  have mul : t*(U-L) = m-L := div_mul_cancel₀ _ diff.ne'
  refine ⟨A+t*(B-A),⟨le_add_of_nonneg_right (mul_nonneg tn (sub_nonneg.mpr ab.le)),
    by linarith only [mul_le_mul_of_nonneg_right ts (sub_nonneg.mpr ab.le)]⟩,
    B+t*(D-B),⟨le_add_of_nonneg_right (mul_nonneg tn (sub_nonneg.mpr bd.le)),
    by linarith only [mul_le_mul_of_nonneg_right ts (sub_nonneg.mpr bd.le)]⟩,?_,?_⟩
  · intro hm
    have tp : 0 < t := div_pos
      (sub_pos.mpr (lt_min (sub_pos.mp diff) (h.strict hm))) diff
    exact lt_add_of_pos_right _ (mul_pos tp (sub_pos.mpr bd))
  have eq : blend p (A+t*(B-A)) (B+t*(D-B)) = m := by
    unfold U L blend at mul
    unfold blend
    linarith only [mul]
  rw [eq]
  have up : m ≤ M+e := min_le_right _ _
  have down : M-e ≤ m := le_min h.high (by linarith only [en])
  exact abs_le.mpr ⟨by linarith only [down], by linarith only [up]⟩

private theorem weighted_pair {a b : ℝ} (ha : a ∈ Icc l T) (hb : b ∈ Icc l T)
    (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ q : Mix, q.size ≤ 2 ∧ q.Supported (Icc l T) ∧ ∀ f, q.mean f = blend p (f a) (f b) := by
  rcases hp.1.eq_or_lt with rfl | pos
  · refine ⟨grouped b b 1 0 (by decide), by change 1 + 0 ≤ 2; decide, fun i => ?_, fun f => ?_⟩
    · have eq := (grouped_times b b 1 0 (by decide) i).elim id id
      exact eq.symm ▸ hb
    rw [grouped_mean]
    simp [blend]
  rcases hp.2.eq_or_lt with rfl | small
  · refine ⟨grouped a a 1 0 (by decide), by change 1 + 0 ≤ 2; decide, fun i => ?_, fun f => ?_⟩
    · have eq := (grouped_times a a 1 0 (by decide) i).elim id id
      exact eq.symm ▸ ha
    rw [grouped_mean]
    simp [blend]
  let q : Mix := ⟨2, ![a,b], ![p,1-p], by
    intro i
    fin_cases i
    · exact pos
    exact sub_pos.mpr small, by simp [Fin.sum_univ_two]⟩
  refine ⟨q, le_rfl, ?_, ?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ha
    exact hb
  intro f
  simp [Mix.mean,q,Fin.sum_univ_two,blend]

private theorem equal_pair {a b : ℝ} (ha : a ∈ Icc l T) (hb : b ∈ Icc l T)
    {i j : ℕ} (count : 0 < i+j) :
    ∃ q : Mix, Empirical (i+j) q ∧ q.Supported (Icc l T) ∧ ∀ f,
      q.mean f = blend (i/((i+j:ℕ):ℝ)) (f a) (f b) := by
  refine ⟨grouped a b i j count,grouped_equal _ _ _ _ _,?_,?_⟩
  · intro u
    exact (grouped_times a b i j count u).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  intro f
  rw [grouped_mean]
  unfold blend
  have pos : 0 < ((i+j:ℕ):ℝ) := by exact_mod_cast count
  field_simp
  rw [Nat.cast_add]
  ring

namespace Crossing
variable (w : Crossing l c T)
include w

private theorem levels (kn : 0 ≤ k) :
    report (1+k) T T < report (1+k) T c ∧ report (1+k) T c < report (1+k) T l := by
  have lt := (w.left.trans w.right).le
  have early := w.score_order kn (left_mem_Icc.mpr lt) w.cut w.left
  have late := w.score_order kn w.cut (right_mem_Icc.mpr lt) w.right
  unfold score at early late
  exact ⟨by linarith only [late], by linarith only [early]⟩

private theorem one_level (kn : 0 ≤ k) {a : ℝ} (ha : a ∈ Icc l T) :
    blend (tracking T a) (report (1+k) T T) (report (1+k) T c) ≤ report (1+k) T a ∧
    (tracking T a ≠ 1 →
      blend (tracking T a) (report (1+k) T T) (report (1+k) T c) < report (1+k) T a) ∧
    report (1+k) T a ≤ blend (tracking T a) (report (1+k) T c) (report (1+k) T l) := by
  have lt := (w.left.trans w.right).le
  have order := (w.score_order kn).monotoneOn
  have early := order (left_mem_Icc.mpr lt) ha ha.1
  have late := order ha (right_mem_Icc.mpr lt) ha.2
  unfold score at early late
  rw [w.score_label kn ha]
  split
  next h =>
    unfold score at h
    simp only [blend,one_mul,sub_self,zero_mul,add_zero,ne_eq,not_true_eq_false,
      false_implies,true_and]
    exact ⟨by linarith only [late], by linarith only [h]⟩
  next h =>
    unfold score at h
    simp only [blend,zero_mul,sub_zero,one_mul,zero_add]
    exact ⟨by linarith only [h],fun _ => by linarith only [h], by linarith only [early]⟩

/-- All feasible explanations respect three inequalities. The
lower one is strict whenever some mass is out of band. -/
theorem necessary (kn : 0 ≤ k) {q : Mix} (record : Explains l T k p M e q) :
    Fits (report (1+k) T T) (report (1+k) T c) (report (1+k) T l) p M e := by
  obtain ⟨off,rfl,err⟩ := record
  let S := report (1+k) T
  have lo : q.mean (fun u => blend (tracking T u) (S T) (S c)) ≤ q.mean S :=
    q.mono fun i => (w.one_level kn (off i)).1
  have hi : q.mean S ≤ q.mean (fun u => blend (tracking T u) (S c) (S l)) :=
    q.mono fun i => (w.one_level kn (off i)).2.2
  rw [q.blend_mean] at lo hi
  have low : M-e ≤ q.mean S := by unfold S; linarith only [(abs_le.mp err).1]
  have high : q.mean S ≤ M+e := by unfold S; linarith only [(abs_le.mp err).2]
  refine ⟨lo.trans high, ?_, low.trans hi⟩
  intro small
  have some : ∃ i, tracking T (q.time i) ≠ 1 := by
    by_contra! h
    have eq := q.congr (f := tracking T) (g := fun _ => 1) h
    rw [q.const] at eq
    exact small.ne eq
  obtain ⟨i,out⟩ := some
  apply lt_of_lt_of_le _ high
  rw [← q.blend_mean]
  exact Finset.sum_lt_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (w.one_level kn (off j)).1 (q.positive j).le)
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left ((w.one_level kn (off i)).2.1 out) (q.positive i)⟩

private theorem sufficient (kn : 0 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) (en : 0 ≤ e)
    (h : Fits (report (1+k) T T) (report (1+k) T c) (report (1+k) T l) p M e)
    (P : Mix → Prop)
    (build : ∀ a b, a ∈ Icc l T → b ∈ Icc l T → ∃ q : Mix, P q ∧ q.Supported (Icc l T) ∧
      ∀ f, q.mean f = blend p (f a) (f b)) :
    ∃ q : Mix, P q ∧ Explains l T k p M e q := by
  obtain ⟨ab,bd⟩ := w.levels kn
  obtain ⟨x,hx,y,hy,strict,err⟩ := interpolate ab bd hp en h
  have ivt := intermediate_value_Icc' (w.left.trans w.right).le (w.reading (1+k) w.endpt)
  obtain ⟨a,ha,ex⟩ := ivt (show x ∈ Icc _ _ from ⟨hx.1,hx.2.trans bd.le⟩)
  obtain ⟨b,hb,ey⟩ := ivt (show y ∈ Icc _ _ from ⟨ab.le.trans hy.1,hy.2⟩)
  have pass : tracking T a = 1 := by
    have nonneg : 0 ≤ score k c T a := sub_nonneg.mpr (ex.le.trans hx.2)
    rw [w.score_label kn ha, ite_eq_left nonneg]
  obtain ⟨q,hq,off,mean⟩ := build a b ha hb
  refine ⟨q,hq,off,?_,?_⟩
  · rw [mean,pass]
    rcases hp.2.eq_or_lt with rfl | small
    · simp [blend]
    have neg : score k c T b < 0 := sub_neg.mpr ((strict small).trans_le ey.ge)
    rw [w.score_label kn hb,ite_eq_right neg.not_ge]
    simp [blend]
  rwa [mean,ex,ey]

/-- Every feasible fraction and noisy mean can be realized using
at most two switch times. No cleared region around the edge is assumed. -/
theorem possible_mean (kn : 0 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) (en : 0 ≤ e) :
    Fits (report (1+k) T T) (report (1+k) T c) (report (1+k) T l) p M e ↔
      ∃ q : Mix, q.size ≤ 2 ∧ Explains l T k p M e q := by
  constructor
  · intro h
    exact w.sufficient kn hp en h (fun q => q.size ≤ 2)
      (fun _ _ ha hb => weighted_pair ha hb hp)
  rintro ⟨q,_,record⟩
  exact w.necessary kn record

/-- For i passes and j failures the same test is exact using i+j
equally weighted trajectories, including the two extreme counts. -/
theorem possible_count (kn : 0 ≤ k) {i j : ℕ} (count : 0 < i+j) (en : 0 ≤ e) :
    Fits (report (1+k) T T) (report (1+k) T c) (report (1+k) T l)
      (i/((i+j:ℕ):ℝ)) M e ↔ ∃ q : Mix, Empirical (i+j) q ∧
        Explains l T k (i/((i+j:ℕ):ℝ)) M e q := by
  constructor
  · intro h
    have pos : 0 < ((i+j:ℕ):ℝ) := by exact_mod_cast count
    have hp : (i/((i+j:ℕ):ℝ)) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ pos).mpr (by rw [one_mul]; exact_mod_cast Nat.le_add_right i j)⟩
    exact w.sufficient kn hp en h (Empirical (i+j)) (fun _ _ ha hb => equal_pair ha hb count)
  rintro ⟨q,_,record⟩
  exact w.necessary kn record

/-- At the exact threshold mean every positive fraction is possible,
whereas zero is impossible because the boundary itself is in band. -/
theorem at_threshold (kn : 0 ≤ k) (hp : p ∈ Icc (0:ℝ) 1) :
    (∃ q : Mix, Explains l T k p (report (1+k) T c) 0 q) ↔ 0 < p := by
  constructor
  · rintro ⟨q,record⟩
    have h := w.necessary kn record
    rcases hp.1.eq_or_lt with rfl | pos
    · have impossible := h.strict zero_lt_one
      simp [blend] at impossible
    exact pos
  intro pos
  obtain ⟨ab, bd⟩ := w.levels kn
  have low : blend p (report (1+k) T T) (report (1+k) T c) < report (1+k) T c := by
    unfold blend
    linarith only [mul_lt_mul_of_pos_left ab pos]
  have hi : report (1+k) T c ≤ blend p (report (1+k) T c) (report (1+k) T l) := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left bd.le (sub_nonneg.mpr hp.2)]
  have fit : Fits (report (1+k) T T) (report (1+k) T c) (report (1+k) T l)
      p (report (1+k) T c) 0 :=
    ⟨by simpa using low.le,fun _ => by simpa using low,by simpa using hi⟩
  obtain ⟨q,_,record⟩ := (w.possible_mean kn hp le_rfl).mp fit
  exact ⟨q,record⟩

end Crossing
end
end Population
