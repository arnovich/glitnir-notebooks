import Transfer.Chain

/-! # A two-dimensional intermediate-value argument

This elementary grid proof of the planar Poincaré–Miranda theorem
uses only sign indicators. On every small cell where either indicator
is constant, summing X times the change in Y around the boundary
gives zero. On the outer boundary the sum must equal one. -/
namespace Chain.Grid
open Set Finset
noncomputable section

private def flat (X : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  X (i+1) j = X i j ∧ X i (j+1) = X i j ∧ X (i+1) (j+1) = X i j

private theorem grid {n : ℕ} (X Y : ℕ → ℕ → ℝ)
    (left : ∀ j ≤ n, X 0 j = 0) (right : ∀ j ≤ n, X n j = 1)
    (bottom : ∀ i ≤ n, Y i 0 = 0) (top : ∀ i ≤ n, Y i n = 1)
    (small : ∀ i < n, ∀ j < n, flat X i j ∨ flat Y i j) : False := by
  let V := fun i j => X i j*(Y i (j+1)-Y i j)
  let H := fun i j => X i j*(Y (i+1) j-Y i j)
  let W := fun i => ∑ j ∈ Finset.range n, V i j
  have step (i : ℕ) (hi : i < n) : W (i+1)-W i = 0 := by
    have h : W (i+1)-W i = H i n-H i 0 := by
      unfold W
      rw [← sum_sub_distrib,← sum_range_sub (H i)]
      apply sum_congr rfl
      intro j hj
      unfold V H
      rcases small i hi j (mem_range.mp hj) with ⟨a,b,c⟩ | ⟨a,b,c⟩
      · rw [a,b]
        ring
      · rw [c,a,b]
        ring
    rw [h]
    unfold H
    rw [top i hi.le,top _ hi,bottom i hi.le,bottom _ hi]
    ring
  have zer : W 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    unfold V
    rw [left j (mem_range.mp hj).le,zero_mul]
  have one : W n = 1 := by
    calc
      W n = ∑ j ∈ Finset.range n, (Y n (j+1)-Y n j) := by
        apply sum_congr rfl
        intro j hj
        unfold V
        rw [right j (mem_range.mp hj).le,one_mul]
      _ = 1 := by rw [sum_range_sub,top n le_rfl,bottom n le_rfl,sub_zero]
  have h : W n-W 0 = 0 := by
    rw [← sum_range_sub]
    exact sum_eq_zero (fun i hi => step i (mem_range.mp hi))
  linarith only [h,one,zer]

abbrev Plane := ℝ × ℝ

def box (a b : ℝ) : Set Plane := Icc (0,-b) (a,b)

def flag (x : ℝ) : ℝ := if 0 < x then 1 else 0

private theorem same {x y m : ℝ} (hm : 0 < m) (h : m ≤ |x|) (hxy : dist x y < m) :
    flag y = flag x := by
  rw [Real.dist_eq,abs_lt] at hxy
  unfold flag
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    rw [ite_eq_left (by linarith),ite_eq_left (by linarith)]
  · rw [abs_of_nonpos hx] at h
    rw [ite_eq_right (by linarith),ite_eq_right (by linarith)]

private def node (a b : ℝ) (n i j : ℕ) : Plane :=
  (a*i/n,2*b*j/n-b)

variable {a b : ℝ} {n i j : ℕ}

private theorem inside (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    node a b n i j ∈ box a b := by
  have ht : 0 < (n:ℝ) := by positivity
  have l : (i:ℝ) ≤ n := by exact_mod_cast hi
  have r : (j:ℝ) ≤ n := by exact_mod_cast hj
  refine ⟨⟨by change 0 ≤ a*i/n; positivity,?_⟩,⟨?_,?_⟩⟩
  · change -b ≤ 2*b*j/n-b
    linarith only [show 0 ≤ 2*b*j/n by positivity]
  · change a*i/n ≤ a
    exact (div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left l ha.le)
  · change 2*b*j/n-b ≤ b
    rw [sub_le_iff_le_add,div_le_iff₀ ht]
    linear_combination 2*b*r

private theorem close {δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 1) (hb' : 2*b ≤ 1) (hn : 0 < n) (h : 1/(n:ℝ) < δ)
    (i j : ℕ) {u v : ℕ} (hu : i ≤ u ∧ u ≤ i+1) (hv : j ≤ v ∧ v ≤ j+1) :
    dist (node a b n i j) (node a b n u v) < δ := by
  have ht : 0 < (n:ℝ) := by positivity
  have u₁ : (i:ℝ) ≤ u := by exact_mod_cast hu.1
  have u₂ : (u:ℝ) ≤ i+1 := by exact_mod_cast hu.2
  have v₁ : (j:ℝ) ≤ v := by exact_mod_cast hv.1
  have v₂ : (v:ℝ) ≤ j+1 := by exact_mod_cast hv.2
  rw [Prod.dist_eq]
  apply lt_of_le_of_lt _ h
  apply max_le
  · change dist (a*i/(n:ℝ)) (a*u/n) ≤ _
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos ht,div_le_div_iff_of_pos_right ht,abs_le]
    constructor <;> nlinarith only [ha,ha',u₁,u₂]
  · change dist (2*b*j/n-b) (2*b*v/n-b) ≤ _
    rw [Real.dist_eq,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos ht,
      div_le_div_iff_of_pos_right ht,abs_le]
    constructor <;> nlinarith only [hb,hb',v₁,v₂]

private theorem same_cell {m δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ 1) (hb' : 2*b ≤ 1) (hn : 0 < n) (h : 1/(n:ℝ) < δ)
    (hi : i < n) (hj : j < n) (hm : 0 < m) (F : Plane → ℝ)
    (hc : ∀ x ∈ box a b, ∀ y ∈ box a b, dist x y < δ → dist (F x) (F y) < m)
    (big : m ≤ |F (node a b n i j)|) :
    flat (fun i j => flag (F (node a b n i j))) i j := by
  have H (u v : ℕ) (hu : i ≤ u ∧ u ≤ i+1) (hv : j ≤ v ∧ v ≤ j+1) :
      flag (F (node a b n u v)) = flag (F (node a b n i j)) :=
    same hm big (hc _ (inside ha hb hn hi.le hj.le)
      _ (inside ha hb hn (hu.2.trans hi) (hv.2.trans hj)) (close ha hb ha' hb' hn h i j hu hv))
  exact ⟨H _ _ ⟨Nat.le_succ _,le_rfl⟩ ⟨le_rfl,Nat.le_succ _⟩,
    H _ _ ⟨le_rfl,Nat.le_succ _⟩ ⟨Nat.le_succ _,le_rfl⟩,
    H _ _ ⟨Nat.le_succ _,le_rfl⟩ ⟨Nat.le_succ _,le_rfl⟩⟩

/-- Two simultaneous sign changes on opposing sides of a rectangle. -/
theorem rectangle (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : 2*b ≤ 1)
    {F G : Plane → ℝ} (hf : ContinuousOn F (box a b)) (hg : ContinuousOn G (box a b))
    (left : ∀ x ∈ box a b, x.1 = 0 → F x < 0)
    (right : ∀ x ∈ box a b, x.1 = a → 0 < F x)
    (bottom : ∀ x ∈ box a b, x.2 = -b → G x < 0)
    (top : ∀ x ∈ box a b, x.2 = b → 0 < G x) :
    ∃ x ∈ box a b, F x = 0 ∧ G x = 0 := by
  by_contra bad
  have hc : IsCompact (box a b) := isCompact_Icc
  have ne : (box a b).Nonempty :=
    ⟨_,left_mem_Icc.mpr (show ((0,-b):Plane) ≤ (a,b) from ⟨ha.le,neg_le_self hb.le⟩)⟩
  let m := fun x => max |F x| |G x|
  have hm : ContinuousOn m (box a b) := by unfold m; fun_prop
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ne hm
  have hp : 0 < m x := by
    by_contra! h
    obtain ⟨f,g⟩ := max_le_iff.mp h
    exact bad ⟨x,hx,abs_nonpos_iff.mp f,abs_nonpos_iff.mp g⟩
  obtain ⟨d,hd,hf'⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf)
    (m x) hp
  obtain ⟨e,he,hg'⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hg)
    (m x) hp
  obtain ⟨n,hn⟩ := exists_nat_gt (1/min d e)
  have hh : 0 < min d e := lt_min hd he
  have ht : 0 < (n:ℝ) := (by positivity : 0 < 1/min d e).trans hn
  have hN : 0 < n := by exact_mod_cast ht
  have hs : 1/(n:ℝ) < min d e :=
    (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh).mp hn)
  apply grid (n := n) (fun i j => flag (F (node a b n i j)))
    (fun i j => flag (G (node a b n i j)))
  · intro j hj
    exact ite_eq_right (not_lt.mpr (left _ (inside ha hb hN (Nat.zero_le n) hj)
      (by simp [node])).le)
  · intro j hj
    exact ite_eq_left (right _ (inside ha hb hN le_rfl hj)
      (by simp [node,mul_div_cancel_right₀ _ ht.ne']))
  · intro i hi
    exact ite_eq_right (not_lt.mpr (bottom _ (inside ha hb hN hi (Nat.zero_le n))
      (by simp [node])).le)
  · intro i hi
    exact ite_eq_left (top _ (inside ha hb hN hi le_rfl) (by
      simp [node,mul_div_cancel_right₀ _ ht.ne']; ring))
  intro i hi j hj
  have H : m x ≤ m (node a b n i j) := hmin (inside ha hb hN hi.le hj.le)
  unfold m at H
  rcases le_max_iff.mp H with f | g
  · exact Or.inl (same_cell ha hb ha' hb' hN (hs.trans_le (min_le_left _ _)) hi hj hp F
      hf' f)
  · exact Or.inr (same_cell ha hb ha' hb' hN (hs.trans_le (min_le_right _ _)) hi hj hp G
      hg' g)

end
end Chain.Grid
