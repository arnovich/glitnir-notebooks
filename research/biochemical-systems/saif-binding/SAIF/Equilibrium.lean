import SAIF.Model

/-! # Static response to binding capacity

At a physical equilibrium the second controller pool z determines every
other state variable. Balancing the precursor supply against loss leaves
one scalar equation. It orders the equilibrium outputs at different
capacities, without assuming that any trajectory approaches equilibrium.
-/

namespace SAIF
open Set
noncomputable section

private def firstPool (z : ℝ) : ℝ := 2 / (8 * z + 0.03)
private def output (z : ℝ) : ℝ := 2 + 0.03 * (z - firstPool z)
private def supply (z : ℝ) : ℝ := alpha * kappa / (kappa + z)
private def fraction (y : ℝ) : ℝ := y / (y + 1.2)

private def balance (L z : ℝ) : ℝ :=
  output z + L * fraction (output z) / 5 - supply z

private def settled (L z : ℝ) : State :=
  ![supply z, output z, firstPool z, z, L * fraction (output z)]

private theorem output_strict : StrictMonoOn output (Ici 0) := by
  intro a ha b _ ab
  have pos : 0 < 8 * a + 0.03 := by linarith [mem_Ici.mp ha]
  have drop : firstPool b < firstPool a :=
    div_lt_div_of_pos_left (by norm_num) pos (by linarith)
  unfold output
  linarith

private theorem output_zero : output 0 = 0 := by
  norm_num [output, firstPool]

private theorem output_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ output z :=
  output_zero.symm.trans_le (output_strict.monotoneOn (mem_Ici.mpr le_rfl) hz hz)

private theorem output_range {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 0.2) :
    output z ∈ Ioo (0 : ℝ) 2 := by
  have up : output 0.2 < 2 := by norm_num [output, firstPool]
  exact ⟨output_zero.symm.trans_lt (output_strict (mem_Ici.mpr le_rfl) hz.1.le hz.1),
    (output_strict hz.1.le (hz.1.trans hz.2).le hz.2).trans up⟩

private theorem supply_strict : StrictAntiOn supply (Ici 0) := by
  intro a ha b _ ab
  exact div_lt_div_of_pos_left (mul_pos alpha_pos kappa_pos)
    (add_pos_of_pos_of_nonneg kappa_pos ha) (by linarith)

private theorem fraction_mono {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    fraction a ≤ fraction b := by
  apply (div_le_div_iff₀ (by linarith : 0 < a + 1.2) (by linarith : 0 < b + 1.2)).mpr
  linarith

private theorem balance_strict {L : ℝ} (hL : 0 ≤ L) : StrictMonoOn (balance L) (Ici 0) := by
  intro a ha b hb ab
  have step := output_strict ha hb ab
  have more := mul_le_mul_of_nonneg_left (fraction_mono (output_nonneg ha) step.le) hL
  unfold balance
  linarith [supply_strict ha hb ab]

private theorem output_cont : ContinuousOn output (Ici 0) := by
  have pool : ContinuousOn firstPool (Ici 0) :=
    continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      (fun z hz => by change 8 * z + (0.03 : ℝ) ≠ 0; linarith [mem_Ici.mp hz])
  exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub pool))

private theorem balance_cont (L : ℝ) : ContinuousOn (balance L) (Ici 0) := by
  have part : ContinuousOn (fun z => fraction (output z)) (Ici 0) :=
    output_cont.div (output_cont.add continuousOn_const)
      (fun z hz => by linarith [output_nonneg hz])
  have feed : ContinuousOn supply (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hz => (add_pos_of_pos_of_nonneg kappa_pos hz).ne')
  exact (output_cont.add ((continuousOn_const.mul part).div_const 5)).sub feed

/-- At z = 0 the supply exceeds all losses. By z = 0.2 even the free
output alone exceeds the supply for every nonnegative capacity. -/
private theorem root_exists {L : ℝ} (hL : 0 ≤ L) :
    ∃ z ∈ Ioo (0 : ℝ) 0.2, balance L z = 0 := by
  have left : balance L 0 < 0 := by
    norm_num [balance, output_zero, fraction, supply, alpha, kappa]
  have right : 0 < balance L 0.2 := by
    have low : supply 0.2 < output 0.2 := by
      norm_num [supply, output, firstPool, alpha, kappa]
    have share : 0 ≤ fraction (output 0.2) := by norm_num [fraction, output, firstPool]
    unfold balance
    linarith [mul_nonneg hL share]
  exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 0.2)
    ((balance_cont L).mono Icc_subset_Ici_self) ⟨left,right⟩

/-- The state reconstructed from a scalar root satisfies all five
stationary equations and lies inside the same physical box as a run. -/
private theorem root_equilibrium {L z : ℝ} (hL : 0 ≤ L)
    (hz : z ∈ Ioo (0 : ℝ) 0.2) (root : balance L z = 0) :
    physical L (settled L z) ∧ field L (settled L z) = 0 := by
  obtain ⟨pos,top⟩ := output_range hz
  have den : 0 < 8 * z + 0.03 := by linarith [hz.1]
  have gate : 0 < output z + 1.2 := by linarith
  have pool : firstPool z * (8 * z + 0.03) = 2 := div_mul_cancel₀ _ den.ne'
  have ratio : fraction (output z) * (output z + 1.2) = output z :=
    div_mul_cancel₀ _ gate.ne'
  have bound : fraction (output z) ≤ 1 := (div_le_iff₀ gate).mpr (by linarith)
  have nonneg : 0 ≤ fraction (output z) := div_nonneg pos.le gate.le
  have flow : flux L (settled L z) = L * fraction (output z) / 5 := by
    change output z * (L - L * fraction (output z)) - L * fraction (output z) = _
    linarith only [congrArg (fun r : ℝ => L * r) ratio]
  constructor
  · intro i
    fin_cases i
    · exact control_range (p := settled L z) hz.1.le
    · change output z ∈ Icc 0 (alpha + L)
      exact ⟨pos.le, by unfold alpha; linarith⟩
    · change firstPool z ∈ Icc 0 (2 / (3 / 100))
      exact ⟨div_nonneg (by norm_num) den.le,
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hz.1])⟩
    · change z ∈ Icc 0 ((alpha + L) / (3 / 100))
      exact ⟨hz.1.le, by unfold alpha; linarith [hz.2]⟩
    · change L * fraction (output z) ∈ Icc 0 L
      exact ⟨mul_nonneg hL nonneg, mul_le_of_le_one_right hL bound⟩
  · funext i
    fin_cases i
    · exact sub_self _
    · change supply z - output z - flux L (settled L z) = 0
      unfold balance at root
      linarith
    · change 2 - 8 * firstPool z * z - 3 / 100 * firstPool z = 0
      linarith only [pool]
    · change output z - 8 * firstPool z * z - 3 / 100 * z = 0
      unfold output
      linarith only [pool]
    · exact sub_eq_zero.mpr flow

/-- Conversely no physical equilibrium can escape the scalar reduction. -/
private theorem equilibrium_root {L : ℝ} {p : State} (hp : physical L p)
    (ep : field L p = 0) : p = settled L (p 3) ∧ balance L (p 3) = 0 := by
  have x : supply (p 3) - p 0 = 0 := congrFun ep 0
  have y : p 0 - p 1 - flux L p = 0 := congrFun ep 1
  have f : 2 - 8 * p 2 * p 3 - 3 / 100 * p 2 = 0 := congrFun ep 2
  have g : p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3 = 0 := congrFun ep 3
  have h : flux L p - p 4 / 5 = 0 := congrFun ep 4
  have a : p 2 = firstPool (p 3) := by
    apply (eq_div_iff (by linarith [(hp 3).1] : 8 * p 3 + 0.03 ≠ 0)).mpr
    linarith only [f]
  have b : p 1 = output (p 3) := by
    unfold output
    rw [← a]
    linarith only [f,g]
  have c : p 4 = L * fraction (output (p 3)) := by
    rw [← b, fraction, ← mul_div_assoc]
    apply (eq_div_iff (by linarith [(hp 1).1] : p 1 + 1.2 ≠ 0)).mpr
    unfold flux at h
    linarith only [h]
  constructor
  · funext i
    fin_cases i
    · exact (sub_eq_zero.mp x).symm
    · exact b
    · exact a
    · rfl
    · exact c
  · unfold balance
    rw [← c, ← b]
    linarith only [x,y,h]

/-- Exactly one physical equilibrium exists at each nonnegative capacity. -/
theorem equilibrium_unique {L : ℝ} (hL : 0 ≤ L) :
    ∃! p, physical L p ∧ field L p = 0 := by
  obtain ⟨z,hz,root⟩ := root_exists hL
  refine ⟨settled L z, root_equilibrium hL hz root, ?_⟩
  rintro p ⟨hp,ep⟩
  obtain ⟨state,zero⟩ := equilibrium_root hp ep
  have same := (balance_strict hL).injOn (hp 3).1 hz.1.le (zero.trans root.symm)
  exact state.trans (congrArg (settled L) same)

/-- The equilibrium output lies below the nominal target, even without
any binding sites. -/
theorem equilibrium_range {L : ℝ} {p : State} (hL : 0 ≤ L)
    (hp : physical L p) (ep : field L p = 0) : p 1 ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨z,hz,root⟩ := root_exists hL
  rw [(equilibrium_unique hL).unique ⟨hp,ep⟩ (root_equilibrium hL hz root)]
  exact output_range hz

/-- Larger capacity strictly lowers the equilibrium free output. -/
theorem equilibrium_antitone {L M : ℝ} {p q : State} (hL : 0 ≤ L) (hLM : L < M)
    (hp : physical L p) (ep : field L p = 0)
    (hq : physical M q) (eq : field M q = 0) : q 1 < p 1 := by
  obtain ⟨a,pa⟩ := equilibrium_root hp ep
  obtain ⟨b,qb⟩ := equilibrium_root hq eq
  have yp : p 1 = output (p 3) := congrFun a 1
  have yq : q 1 = output (q 3) := congrFun b 1
  have pos := (equilibrium_range hL hp ep).1.trans_eq yp
  have part : 0 < fraction (output (p 3)) := div_pos pos (by linarith)
  have excess : 0 < balance M (p 3) := by
    unfold balance at pa ⊢
    linarith only [pa,mul_lt_mul_of_pos_right hLM part]
  have pre := ((balance_strict (hL.trans hLM.le)).lt_iff_lt (hq 3).1 (hp 3).1).mp
    (qb.trans_lt excess)
  rw [yp,yq]
  exact output_strict (hq 3).1 (hp 3).1 pre

/-- The sensor value at the lower edge is independent of capacity.
Direct rational substitution brackets it in an interval of width 10⁻⁹. -/
private theorem sensor_at_edge :
    ∃ z ∈ Ioo (0.033562158 : ℝ) 0.033562159, output z = 1.8 := by
  have sub : Icc (0.033562158 : ℝ) 0.033562159 ⊆ Ici 0 :=
    fun z hz => mem_Ici.mpr (by linarith [hz.1])
  exact intermediate_value_Ioo (by norm_num : (0.033562158 : ℝ) ≤ 0.033562159)
    (output_cont.mono sub)
    ⟨by norm_num [output, firstPool], by norm_num [output, firstPool]⟩

/-- At y = 1.8 exactly three fifths of the sites are occupied.
The equilibrium loss to occupancy is therefore 0.12 L. -/
private theorem equilibrium_edge :
    ∃ E ∈ Ioo (6.454420 : ℝ) 6.454421,
      ∃ q, physical E q ∧ field E q = 0 ∧ q 1 = 1.8 := by
  obtain ⟨z,hz,edge⟩ := sensor_at_edge
  have small : z ∈ Ioo (0 : ℝ) 0.2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let E := 25 / 3 * (supply z - 1.8)
  have lower : 6.454420 < E := by
    have low := supply_strict (mem_Ici.mpr small.1.le) (mem_Ici.mpr (by norm_num)) hz.2
    have bound : 6.454420 < 25 / 3 * (supply 0.033562159 - 1.8) := by
      norm_num [supply, alpha, kappa]
    unfold E
    linarith only [low,bound]
  have upper : E < 6.454421 := by
    have high := supply_strict (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr small.1.le) hz.1
    have bound : 25 / 3 * (supply 0.033562158 - 1.8) < 6.454421 := by
      norm_num [supply, alpha, kappa]
    unfold E
    linarith only [high,bound]
  have root : balance E z = 0 := by
    rw [balance,edge]
    norm_num [fraction,E]
    ring
  obtain ⟨phys,stat⟩ := root_equilibrium (by linarith : 0 ≤ E) small root
  exact ⟨E, ⟨lower,upper⟩, settled E z, phys, stat, edge⟩

/-- The capacity at which the stationary output reaches 1.8. This
classifies equilibria only. No convergence or transient bound is asserted. -/
theorem equilibrium_threshold :
    ∃ E ∈ Ioo (6.454420 : ℝ) 6.454421,
      ∀ L ≥ 0, ∀ p : State, physical L p → field L p = 0 →
        p 1 ∈ Ioo (0 : ℝ) 2 ∧ (1.8 < p 1 ↔ L < E) ∧
        (p 1 = 1.8 ↔ L = E) ∧ (p 1 < 1.8 ↔ E < L) := by
  obtain ⟨E,hE,q,hq,eq,edge⟩ := equilibrium_edge
  refine ⟨E,hE,?_⟩
  intro L hL p hp ep
  refine ⟨equilibrium_range hL hp ep,?_⟩
  rcases lt_trichotomy L E with lt | same | gt
  · have above := equilibrium_antitone hL lt hp ep hq eq
    rw [edge] at above
    exact ⟨iff_of_true above lt, iff_of_false above.ne' lt.ne,
      iff_of_false above.not_gt lt.not_gt⟩
  · subst L
    have same := (equilibrium_unique hL).unique ⟨hp,ep⟩ ⟨hq,eq⟩
    simp [same,edge]
  · have below := equilibrium_antitone (by linarith [hE.1]) gt hq eq hp ep
    rw [edge] at below
    exact ⟨iff_of_false below.not_gt gt.not_gt, iff_of_false below.ne gt.ne',
      iff_of_true below gt⟩

/-- Across this entire capacity interval the stationary free output
varies by less than 0.00005. The interval can be compared directly with
a separate finite-time test for a dip below 1.8. -/
theorem equilibrium_near_transition {L : ℝ} {p : State}
    (hL : L ∈ Icc (0.3435 : ℝ) 0.3468)
    (hp : physical L p) (ep : field L p = 0) : p 1 ∈ Ioo (1.92238 : ℝ) 1.92243 := by
  obtain ⟨state,zero⟩ := equilibrium_root hp ep
  have pos : 0 ≤ L := by linarith [hL.1]
  have low : balance L 0.08964 < 0 := by
    norm_num [balance, supply, alpha, kappa, fraction, output, firstPool]
    linarith only [hL.2]
  have high : 0 < balance L 0.08969 := by
    norm_num [balance, supply, alpha, kappa, fraction, output, firstPool]
    linarith only [hL.1]
  have a : (0.08964 : ℝ) ∈ Ici 0 := by norm_num
  have b : (0.08969 : ℝ) ∈ Ici 0 := by norm_num
  have left := ((balance_strict pos).lt_iff_lt a (hp 3).1).mp (low.trans_eq zero.symm)
  have right := ((balance_strict pos).lt_iff_lt (hp 3).1 b).mp (zero.trans_lt high)
  rw [show p 1 = output (p 3) from congrFun state 1]
  exact ⟨lt_trans (by norm_num [output, firstPool]) (output_strict a (hp 3).1 left),
    lt_trans (output_strict (hp 3).1 b right) (by norm_num [output, firstPool])⟩

end
end SAIF
