import Population.Reference

/-! # Compatibility and an attainable case near the decision boundary -/

namespace Population
open SAIF Sampling Set
noncomputable section

variable {l T a k : ℝ}

/-- A measured population mean too far below the unloaded reference
contradicts the model, support or error assumptions. -/
theorem consistent (w : Window l T) {p : Mix} (off : p.Supported (Icc l T)) (kn : 0 ≤ k)
    {F S : ℝ} (er : |F-base T| ≤ 1/5000) (es : |S-p.mean (report (1+k) T)| ≤ 1/5000) :
    -(1/2500) ≤ S-F := by
  have cmp : p.mean (fun _ => base T) ≤ p.mean (report (1+k) T) := by
    apply p.mono
    intro i
    have ha := off i
    have ht := right_mem_Icc.mpr (ha.1.trans ha.2)
    have bound := (w.compare ha ht ha.2 kn).1
    rw [unloaded (w.sub ht)] at bound
    have pos := sub_nonneg.mpr (w.strict.monotoneOn ha ht ha.2)
    apply sub_nonneg.mp
    apply le_trans _ bound
    unfold cost
    positivity
  rw [p.const] at cmp
  linarith only [cmp, (abs_le.mp er).2, (abs_le.mp es).1]

/-- Shorter windows give a tighter ratio of signal to free change. -/
private theorem short_ratio (w : Window l T) (small : T-l = 1/100) (ha : a ∈ Icc l T) :
    4909/5000 * occupied T a ≤ base T - free T a ∧
    report (3/2) T a - base T ≤ 529/1000 * (base T - free T a) := by
  have ht := right_mem_Icc.mpr (ha.1.trans ha.2)
  have r := w.pair ha ht ha.2
  have last := right_mem_Icc.mpr ha.2
  have cap := r.upper (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r.cPos last))
    (fun _ hu => r.history hu) T last
  have pos := r.cPos last
  have bound : Q (path a) (path T) T ≤ 91/5000 * C (path a) (path T) T := by
    linarith only [cap,mul_le_mul_of_nonneg_left (show T-a ≤ 1/100 by
      linarith only [ha.1,small]) pos]
  have lastToZero := right_mem_Icc.mpr (w.sub ht).1
  have zero : path T T 4 = 0 := le_antisymm (r.hy.before T lastToZero 4).2
    (r.hy.before T lastToZero 4).1
  unfold base report free occupied
  unfold Q Readout.total C at bound
  unfold C at pos
  constructor <;> linarith only [zero, bound, pos]

theorem unloaded_change (ht : T ∈ Icc (0 : ℝ) 100) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    base T - free s T ≤ 16/5*(T-s) := by
  have r := path_valid ht
  have sub : Icc s T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs.1 le_rfl
  have bound : ∀ t ∈ Icc s T, path T t 1 - path T s 1 - 16/5*(t-s) ≤ 0 := by
    refine ceiling (d := fun t => field 0 (path T t) 1 - 16/5*1) (by simp) ?_ ?_
    · intro t h
      exact (((hasDerivWithinAt_pi.mp (r.run.left t (sub h)) 1).mono sub).sub_const
        (path T s 1)).sub (((hasDerivWithinAt_id t (Icc s T)).sub_const s).const_mul (16/5))
    intro t h _
    have box := r.before t (sub h)
    have zero : path T t 4 = 0 := le_antisymm (box 4).2 (box 4).1
    have top : path T t 0 ≤ alpha := (box 0).2
    change path T t 0 - path T t 1 - (path T t 1 * (0-path T t 4) - path T t 4) - _ ≤ _
    rw [zero]
    unfold alpha at top
    linarith only [top,(box 1).1]
  exact sub_nonpos.mp (bound T (right_mem_Icc.mpr hs.2))

/-- With the unloaded level 1.8298, the earliest allowed change in
a window of length 0.01 takes the free level below 1.7999. -/
private theorem short_drop (w : Window l T) (small : T-l = 1/100)
    (level : base T = 9149/5000) : free T l ≤ 17999/10000 := by
  have lt : l ≤ T := by linarith only [small]
  have first := left_mem_Icc.mpr lt
  have last := right_mem_Icc.mpr lt
  have ht := w.sub last
  have r := w.pair first last lt
  have sub : Icc l T ⊆ Icc l (100 : ℝ) := Icc_subset_Icc le_rfl ht.2
  have start : path l l 4 = 0 := le_antisymm
    (r.hx.before l (right_mem_Icc.mpr w.start) 4).2
    (r.hx.before l (right_mem_Icc.mpr w.start) 4).1
  have bound : ∀ t ∈ Icc l T, 16/5*(t-l) - path l t 4 ≤ 0 := by
    refine ceiling (d := fun t => 16/5*1 - field 2 (path l t) 4) (by simp [start]) ?_ ?_
    · intro t h
      exact (((hasDerivWithinAt_id t (Icc l T)).sub_const l).const_mul (16/5)).sub
        ((hasDerivWithinAt_pi.mp (r.hx.run.right t (sub h)) 4).mono sub)
    intro t h _
    have good : t ∈ Icc (0 : ℝ) T := ⟨w.start.trans h.1,h.2⟩
    have occ : occupied t T = 0 :=
      le_antisymm (r.hy.before t good 4).2 (r.hy.before t good 4).1
    have cmp := w.order good first last lt
    have low : 17/10 ≤ free t l := by
      linarith only [unloaded_change ht good,level,h.1,small,cmp.1.2]
    have hi : occupied t l ≤ 13/250 := by linarith only [occ,cmp.2.2,small]
    have prod := mul_le_mul low
      (show 487/250 ≤ 2-occupied t l by linarith only [hi]) (by norm_num)
      (by linarith only [low])
    change 16/5*1 - (free t l * (2-occupied t l) - occupied t l - occupied t l/5) ≤ _
    linarith only [hi,prod]
  have minOcc : 16/5*(T-l) - occupied T l ≤ 0 := bound T last
  linarith only [minOcc,small,level,(short_ratio w small first).1]

private theorem short_window :
    ∃ l T : ℝ, Window l T ∧ T-l = 1/100 ∧ base T = 9149/5000 ∧
      ∃ a ∈ Icc l T, free T a = 17999/10000 := by
  obtain ⟨X,r⟩ := resources_at 100 (by norm_num)
  obtain ⟨T, tp, small, hit, _⟩ := Readout.crossing r
    (show (9149/5000 : ℝ) ∈ Ioc 0 (46/25) by norm_num)
  have ht : T ∈ Icc (0 : ℝ) 100 := ⟨tp.le,by linarith only [small]⟩
  have pair : Pair T 100 (path T) X :=
    ⟨ht,by norm_num, path_valid ht,r,ht.2⟩
  have level : base T = 9149/5000 := by
    unfold base free
    rw [pair.sharedStart (right_mem_Icc.mpr tp.le)]
    exact hit
  have start : free 0 T = 0 := by simp [free,pair.hx.run.start]
  let l := T-1/100
  have width : T-l = 1/100 := by unfold l; ring
  have w : Window l T := ⟨by
    linarith only [width, level, start, unloaded_change ht (left_mem_Icc.mpr tp.le)],
    ht.2,by linarith only [width]⟩
  refine ⟨l,T,w,width,level,?_⟩
  apply intermediate_value_Icc (show l ≤ T by linarith only [width])
    (w.continuous (right_mem_Icc.mpr tp.le)).1
  exact ⟨short_drop w width level,show _ ≤ base T by linarith only [level]⟩

/-- At response ratio 1.5 a population with only 91.2% in band
can pass the 90% test. These errors have favorable opposite signs. -/
theorem near_cutoff :
    ∃ (l T : ℝ) (p : Mix) (F M : ℝ), Window l T ∧ T-l = 1/100 ∧
      Empirical 125 p ∧ p.Supported (Icc l T) ∧ p.mean (tracking T) = 114/125 ∧
      base T = 9149/5000 ∧ F = 183/100 ∧ F-base T = 1/5000 ∧
      M-p.mean (report (3/2) T) = -(1/5000) ∧ M-F ≤ 1/1000 := by
  obtain ⟨l,T,w,width,level,a,ha,low⟩ := short_window
  have ht := right_mem_Icc.mpr (ha.1.trans ha.2)
  let p := grouped a T 11 114 (by decide)
  refine ⟨l,T,p,183/100,p.mean (report (3/2) T)-1/5000,w,width,grouped_equal _ _ _ _ _,
    ?_,?_,level,rfl,by linarith only [level],by ring,?_⟩
  · intro i
    exact (grouped_times a T 11 114 (by decide) i).elim
      (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ht)
  · have high : free T T = 9149/5000 := level
    unfold p
    rw [grouped_mean]
    norm_num [tracking, inBand, low, high]
  unfold p
  rw [grouped_mean,unloaded (w.sub ht)]
  norm_num only [Nat.cast_add, Nat.cast_ofNat]
  linarith only [(short_ratio w width ha).2,level,low]

end
end Population
