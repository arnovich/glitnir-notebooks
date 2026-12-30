import PeriodicFlow.TriadChainCost
import PeriodicFlow.TriadScaleDuration
import PeriodicFlow.TriadStairLaw

/-! Small positive amplitudes allow near-optimal positive exchanges over
a common physical time interval. No uniform lower bound on the magnitude
of the transfers is imposed. -/
namespace PeriodicFlow
open Finset Set

private theorem efficient (rule : TriadComparableRule) {V : Spectrum} (data : PhysicalData V)
    {k q : RefGrid} {a K : ℝ} (high : durationSharp a K k q V) :
    a < triadEfficiency K V k q := by
  have work := high.1
  have up := triad_comparable_bound rule data K k q (δ := 0)
    le_rfl zero_le_one (by rw [zero_mul]; exact sq_nonneg _)
  rw [abs_of_pos work,zero_div,sub_zero,one_mul] at up
  have den : 0 < triadDenominator V k q := (mul_pos (by norm_num) work).trans_le up
  rw [triadEfficiency,abs_of_pos work,lt_div_iff₀ den]
  exact high.2

theorem triad_stair_time_mass (rule : TriadComparableRule) {n : ℕ} (hn : 0 < n)
    {M : ℝ} (posM : 0 < M) (small : M ≤ 1) {T : ℝ} (ht : 0 < T) (fit : T < window 1) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    0 < frequency (q 0) ∧ K = 2*frequency (q 0) ∧
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • triadStairData n) ∧ mass (α • triadStairData n) ≤ M ∧
    ∃ v p, LogSlab (field (α • triadStairData n)) (window M) v p ∧
      (∀ H : ℝ, 1 ≤ H → packCost v H 0 T ≤ (M+1)^2 * M^2 * (1+2*T)) ∧
      ∀ t ∈ Icc (0:ℝ) T,
        let V := coefficient (v t)
        (∀ j < 2*n,
          let k := q (j+1)
          let l := q j
          0 < (signedWeight K k - signedWeight K l)*triExchange V k l ∧
          1-2/(2*(n:ℝ))^2 < triadEfficiency K V k l) ∧
        (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
          Icc (1/(128*(2*(n:ℝ)))) (2/(2*(n:ℝ))) := by
  let q := triadStairMode n
  let K := frequency (q (2*n))
  let a := 1 - 2/(2*(n:ℝ))^2
  let b := 1 - (3/2)/(2*(n:ℝ))^2
  obtain ⟨data,base,start,cross,forward⟩ := triad_stair_at hn
  have first : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have lo : 2 ≤ 2*(n:ℝ) := by linarith only [first]
  have den := sq_pos_of_pos (show 0 < 2*(n:ℝ) by linarith only [lo])
  have ha : 0 ≤ a := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ den]
    linarith only [pow_le_pow_left₀ (by norm_num) lo 2]
  have ab : a < b :=
    sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) den) _
  have hb : b ≤ 1 := sub_le_self _ (by positivity)
  have hk : 0 < K := lt_of_lt_of_le (mul_pos (by norm_num) start) cross.ge
  have radius (j : ℕ) (hj : j ≤ 2*n) : 1 ≤ frequency (q j) := by
    induction j with
    | zero => exact first.trans base
    | succ i ih => exact (ih (Nat.le_of_succ_le hj)).trans (forward i hj).2.2.1.le
  have links (j : ℕ) (hj : j < 2*n) :
      let k := q (j+1)
      let l := q j
      let Z := triadStairData n
      frequency (k-l) = 1 ∧ 1 ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖Z k‖ = 1 ∧ ‖Z (k-l)‖ = 1 ∧ ‖Z l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange Z k l ∧ b < triadEfficiency K Z k l := by
    obtain ⟨unit,_,inc,fitK,work,high⟩ := forward j hj
    obtain ⟨vk,vp,vl⟩ := triad_stair_units hn hj
    have margin : b < 1 - 1/(2*(n:ℝ))^2 :=
      sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) den) _
    exact ⟨unit,radius j hj.le,inc,fitK,vk,vp,vl,work,margin.trans_le high⟩
  obtain ⟨α,pos,physical,cap,v,p,slab,hold⟩ :=
    triad_scale_duration_mass (q := q) data ha ab hb hk ht fit posM small links
  have hw : window 1 ≤ window M := by unfold window; gcongr
  have within := fit.trans_le hw
  refine ⟨start,cross,α,pos,physical,cap,v,p,slab,?_,fun t ht' => ?_⟩
  · intro H hh
    simpa only [one_pow,div_one] using triad_window_cost physical cap slab
      zero_lt_one ht (by simpa only [one_pow,div_one] using within) hh
  obtain ⟨u,seg,init,eq⟩ := slab.recover physical ht within
  have phys : PhysicalData (coefficient (v t)) := by
    rw [← eq t ht']
    exact log_physical_data physical seg init t ht'
  exact ⟨fun j hj => ⟨(hold t ht' j hj).1,efficient rule phys (hold t ht' j hj)⟩,
    triad_stair_range rule hn phys (fun j hj => (efficient rule phys (hold t ht' j hj)).le)⟩

theorem triad_stair_time (rule : TriadComparableRule) {n : ℕ} (hn : 0 < n) {T : ℝ} (ht : 0 < T) (fit : T < window 1) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    0 < frequency (q 0) ∧ K = 2*frequency (q 0) ∧
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • triadStairData n) ∧ mass (α • triadStairData n) ≤ 1 ∧
    ∃ v p, LogSlab (field (α • triadStairData n)) (window 1) v p ∧
      ∀ t ∈ Icc (0:ℝ) T,
        let V := coefficient (v t)
        (∀ j < 2*n,
          let k := q (j+1)
          let l := q j
          0 < (signedWeight K k - signedWeight K l)*triExchange V k l ∧
          1-2/(2*(n:ℝ))^2 < triadEfficiency K V k l) ∧
        (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
          Icc (1/(128*(2*(n:ℝ)))) (2/(2*(n:ℝ))) := by
  obtain ⟨start,cross,α,pos,physical,cap,v,p,slab,_,hold⟩ :=
    triad_stair_time_mass rule hn zero_lt_one le_rfl ht fit
  exact ⟨start,cross,α,pos,physical,cap,v,p,slab,hold⟩

end PeriodicFlow
