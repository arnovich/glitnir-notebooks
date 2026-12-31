module

public import Bridge.Model
public import Mathlib.Tactic.FinCases

/-! Regularity of the downstream reaction rates. The bounds on production
of additional particles are linear in the participating enzyme. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species

theorem smooth_coord (i : Species) (x : X) :
    ContDiffAt ℝ 1 (fun y : X => y i) x :=
  contDiffAt_apply ℝ (fun _ => ℝ) i x

theorem stock_nonneg {x : X} (hx : 0 ≤ x) : 0 ≤ stock x :=
  Finset.sum_nonneg fun i _ => hx (pl i)

theorem mass_action (i : Species) (k : ℝ) (hk : 0 ≤ k) :
    Rate [i] (fun y => k * y i) := by
  refine ⟨fun x _ => contDiffAt_const.mul (smooth_coord i x),
    fun _ hx => mul_nonneg hk (hx i), ?_⟩
  intro x _ j hj h
  obtain rfl := List.mem_singleton.mp hj
  rw [h, mul_zero]

theorem bind_regular {d : ℝ} (hd : 0 ≤ d) (s : Site) (hs : 0 ≤ s.onRate)
    (free occ : Species) : Regular (bind s free occ d) := by
  have ha : Rate (free :: s.src.substrates) (fun x => association s d x * x free) := by
    constructor
    · intro x _
      apply ContDiffAt.mul _ (smooth_coord free x)
      apply ContDiffAt.mul contDiffAt_const
      cases s.src <;> first | exact contDiffAt_const | exact smooth_coord _ _
    · intro x hx
      apply mul_nonneg _ (hx free)
      apply mul_nonneg hs
      cases s.src with
      | carried a => exact hx a
      | external => exact hd
      | absent => exact le_rfl
    · intro x _ i hi hz
      rcases List.mem_cons.mp hi with rfl | h
      · rw [hz, mul_zero]
      · unfold association
        cases hh : s.src <;> simp [hh, Origin.substrates] at h
        rw [← h]
        simp [Origin.level, hz]
  exact (ha.transfer [occ] (by simp)).add
    ((mass_action occ 100 (by norm_num)).release _ occ (k := 100)
      (by norm_num) (fun _ _ => le_rfl))

theorem B_regular (i : Fin 6) : Regular (transferB i) := by
  have hv : Rate [b i] (fun x => feedback x * x (b i)) := by
    constructor
    · intro x hx
      apply ContDiffAt.mul _ (smooth_coord (b i) x)
      have hs : ContDiffAt ℝ 1 stock x := ContDiffAt.sum fun j _ => smooth_coord (pl j) x
      exact contDiffAt_const.fun_div (contDiffAt_const.add hs)
        (add_pos_of_pos_of_nonneg (by norm_num [ki]) (stock_nonneg hx)).ne'
    · intro x hx
      exact mul_nonneg (div_nonneg (by norm_num [kB, ki])
        (add_nonneg (by norm_num [ki]) (stock_nonneg hx))) (hx _)
    · intro x _ j hj h
      obtain rfl := List.mem_singleton.mp hj
      rw [h, mul_zero]
  apply hv.release _ (b i) (k := kB) (by norm_num [kB])
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (hx _)
  unfold feedback
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (by norm_num [ki]) (stock_nonneg hx))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (stock_nonneg hx)) (by norm_num [kB])

theorem C_regular (i : Fin 7) (j : Fin 4) : Regular (transferC i j) := by
  have hv : Rate [c i, lpa j] (fun x => conversion x j * x (c i)) := by
    constructor
    · intro x hx
      have hl := smooth_coord (lpa j) x
      have hp : 0 < km + x (lpa j) := add_pos_of_pos_of_nonneg (by norm_num [km]) (hx _)
      exact (contDiffAt_const.mul (hl.fun_div (contDiffAt_const.add hl) hp.ne')).mul
        (smooth_coord (c i) x)
    · intro x hx
      exact mul_nonneg (mul_nonneg (by norm_num [kC])
        (div_nonneg (hx _) (add_nonneg (by norm_num [km]) (hx _)))) (hx _)
    · intro x _ k hk h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [conversion, h]
  apply hv.release _ (c i) (k := kC) (by norm_num [kC])
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (hx _)
  apply mul_le_of_le_one_right (by norm_num [kC])
  exact (div_le_one (add_pos_of_pos_of_nonneg (by norm_num [km]) (hx _))).mpr
    (le_add_of_nonneg_left (by norm_num [km]))

theorem PL_regular (i : Fin 16) : Regular (makePL i) := by
  have hv : Rate [pa i] (fun x => synthesis x i) := by
    constructor
    · intro x hx
      have hp := smooth_coord (pa i) x
      have hn : 0 < 10 + x (pa i) := add_pos_of_pos_of_nonneg (by norm_num) (hx _)
      exact contDiffAt_const.mul (hp.fun_div (contDiffAt_const.add hp) hn.ne')
    · intro x hx
      exact mul_nonneg (by norm_num [vmax]) (div_nonneg (hx _) (add_nonneg (by norm_num) (hx _)))
    · intro x _ j hj h
      obtain rfl := List.mem_singleton.mp hj
      simp [synthesis, h]
  exact hv.transfer [pl i] le_rfl

theorem downstream_regular {d : ℝ} (hd : 0 ≤ d) : Regular (downstream d) := by
  have hB (i : Fin 6) := bind_regular hd (siteB i)
    (by fin_cases i <;> norm_num [siteB]) freeB (b i)
  have hC (i : Fin 7) := bind_regular hd (siteC i)
    (by fin_cases i <;> norm_num [siteC, kon]) freeC (c i)
  have hD (i : Fin 16) : Regular (dilute i) :=
    (mass_action (pl i) growth (by norm_num [growth])).transfer [] (by simp)
  exact (((((Regular.sum hB).add (Regular.sum hC)).add (Regular.sum B_regular)).add
    (Regular.sum fun i => Regular.sum (C_regular i))).add (Regular.sum PL_regular)).add
      (Regular.sum hD)

end Bridge
