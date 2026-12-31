import FullOrbit.GlobalPath

/-! A two-pulse representative through one original period, conditional
on the boundary comparison and successive angular prefix injectivity. -/

noncomputable section
namespace FullOrbit
open Set Real Wind OrbitLoss Chart Global

variable {T F Q : ℝ} {q θ r p : ℝ → ℝ}

private theorem zero_output (ht : 0 ≤ T) (hf : 0 < F)
    (d : Capped T F id q) (e : q T = 0) (n : Newton T θ q r p) :
    shot T 0 θ r p ∈ outputs F := by
  let z : Choice := (0,0,0)
  have hz : z ∈ parameters T F 0 := by
    refine ⟨⟨le_rfl,ht⟩,⟨le_rfl,le_rfl⟩,le_rfl,?_⟩
    simpa [z] using mul_nonneg hf.le ht
  have zero {a : ℝ → ℝ} (h : Capped T F id a) (ha : a T = 0)
      {t : ℝ} (hs : t ∈ Icc 0 T) : a t = 0 :=
    le_antisymm ((sub_nonneg.mp (h.change hs.1 hs.2 le_rfl).1).trans ha.le)
      (((h.restrict hs.2).total (unit_sweep t) hs.1).1)
  have eq : EqOn q (pulse F 0 z) (Icc 0 T) :=
    fun _ hs => (zero d e hs).trans (zero (cap hf hz) (HalfOrbit.finish hz) hs).symm
  exact shot_mem.mpr ⟨z,hz,_,_,_,congr_newton n eq,rfl,rfl,rfl⟩

private theorem positive_output (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F) (hq : Q ∈ Ioo 0 1)
    (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q) (n : Newton T θ q r p)
    (pr : PrefixRule F) (br : BoundaryRule F) : shot T Q θ r p ∈ outputs F := by
  obtain ⟨z,hz,hm⟩ := seed hf hq hc
  let a := pulse F (mass F z) (choice F z)
  have ht' : 0 < T := by linarith [hz.time]
  have zT := hz.longer (show T/2 ≤ T by linarith)
  have da : Capped T F id a := zT.cap hf
  have ea : a T ≤ Q := (zT.total hf).trans_le hm
  let M := fun v => mix a q v (instant T v)
  have caps (v : ℝ) (hv : v ∈ Icc 0 1) : Capped T F id (mix a q v) := mix_cap da d hv
  have mass_bound (v : ℝ) (hv : v ∈ Icc 0 1) : mix a q v T ≤ Q := by
    unfold mix
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hv.2)]
  have below (v : ℝ) (hv : v ∈ Icc 0 1) : mix a q v T ≤ 1 :=
    (mass_bound v hv).trans hq.2.le
  have times : MapsTo (instant T) (Icc 0 1) (Icc 0 T) := fun _ hv =>
    Icc_subset_Icc_left (by positivity) (instant_mem ht.1 hv)
  have bounds (v : ℝ) (hv : v ∈ Icc 0 1) : M v ∈ Icc 0 Q := by
    have hu := times hv
    exact ⟨(((caps v hv).restrict hu.2).total (unit_sweep _) hu.1).1,
      (sub_nonneg.mp ((caps v hv).change hu.1 hu.2 le_rfl).1).trans (mass_bound v hv)⟩
  have runs (v : ℝ) (hv : v ∈ Icc 0 1) : ∃ φ R P, Newton T φ (mix a q v) R P :=
    LongWind.exists_motion ht.1 (LongWind.of_cap hf.le (caps v hv) (below v hv))
  choose! φ R P run using runs
  let G := fun v => shot (instant T v) (M v) (φ v) (R v) (P v)
  have cg : ContinuousOn G (Icc 0 1) := by
    have ct : ContinuousOn (instant T) (Icc 0 1) := by unfold instant; fun_prop
    have cm : ContinuousOn M (Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).mul ((da.continuous hf.le).comp ct times)).add
        (continuousOn_id.mul ((d.continuous hf.le).comp ct times))
    refine continuous_shot hf caps below run times ct cm ?_
    intro u _
    exact ⟨fun v => |v-u|,by fun_prop,by simp,
      fun v _ s hs => mix_spread hf da d (ea.trans hq.2.le) (e.trans_le hq.2.le) v u s hs⟩
  have start : G 0 ∈ outputs F := by
    have nn := (run 0 (left_mem_Icc.mpr zero_le_one)).restrict (show T/2 ≤ T by linarith)
    have ne : Newton (T/2) (φ 0) a (R 0) (P 0) :=
      congr_newton nn (fun t _ => by simp [mix])
    have me : M 0 = mass F z := by simpa [M,mix,instant,a] using hz.total hf
    unfold G
    rw [me,show instant T 0 = T/2 by simp [instant]]
    exact shot_mem.mpr ⟨_,hz.parameters hf,_,_,_,ne,rfl,rfl,rfl⟩
  have step (v : ℝ) (hv : v ∈ Ico 0 1) (hy : G v ∈ outputs F) :
      G v ∈ bounded T F Q ∧ G v ∈ interior (outputs F) := by
    have h := Ico_subset_Icc_self hv
    have hu := times h
    have hq' := bounds v h
    have early : instant T v < 2*π := by
      unfold instant
      linarith [mul_lt_mul_of_pos_right hv.2 ht',ht.2]
    exact ⟨⟨hy,hu,hq'⟩,mix_interior hf pr br early (hz.longer (instant_mem ht.1 h).1)
      (d.restrict hu.2) hv ⟨hq'.1,hq'.2.trans_lt hq.2⟩ rfl ((run v h).restrict hu.2) hy⟩
  have last := propagate ht.1 hf hq.2 cg start step
  have end_time : instant T 1 = T := by unfold instant; ring
  have end_mass : M 1 = Q := by simp [M,mix,end_time,e]
  have nn : Newton T (φ 1) q (R 1) (P 1) :=
    congr_newton (run 1 (right_mem_Icc.mpr zero_le_one)) (fun t _ => by simp [mix])
  obtain ⟨ha,hr,hp⟩ := LongWind.unique ht.1 (LongWind.of_cap hf.le d (e.trans_le hq.2.le)) nn n
  have he := right_mem_Icc.mpr ht.1
  simpa only [G,shot,end_time,end_mass,ha he,hr he,hp he] using last

theorem global_exists (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) (pr : PrefixRule F) (br : BoundaryRule F) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) := by
  have h : shot T Q θ r p ∈ outputs F := by
    rcases hq.1.eq_or_lt with he|he
    · rw [← he]
      exact zero_output ht.1 hf d (e.trans he.symm) n
    exact positive_output ht hf ⟨he,hq.2⟩ hc d e n pr br
  obtain ⟨z,hz,rest⟩ := shot_mem.mp h
  exact ⟨z,hz,cap hf hz,HalfOrbit.finish hz,rest⟩

end FullOrbit
