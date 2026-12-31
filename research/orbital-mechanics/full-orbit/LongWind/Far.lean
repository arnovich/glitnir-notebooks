import LongWind.Coast
import LongWind.FarGeometry
import LongWind.Near

/-! The circular advantage of one third units of active time exceeds
both drift errors together by more than a quarter unit. -/

noncomputable section
namespace LongWind.Far
open OrbitLoss Set Real

structure Window (T F : ℝ) : Prop where
  long : 4*π ≤ T
  rate : 0 < F
  small : F*T ≤ 1/10000

def base (T F : ℝ) := program F 0 (edge T) (3*π/2) (5*π/2) (7*π/2)
def target (T F : ℝ) := coast (stop T) (base T F)

variable {T F : ℝ} {θ φ q r p R P : ℝ → ℝ}

lemma Window.duration (w : Window T F) : 0 ≤ T := by linarith [w.long,pi_pos]

lemma Window.feasible (w : Window T F) : budget F ≤ 1 := by
  unfold budget
  linarith [mul_le_mul_of_nonneg_left w.long w.rate.le,w.small]

lemma Window.noise (w : Window T F) : 4*(budget F)^2*T < F/50 := by
  have hp : π^2 ≤ 10 := by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  have hv := mul_le_mul hp w.small (mul_nonneg w.rate.le w.duration) (by norm_num)
  unfold budget
  linarith [mul_le_mul_of_nonneg_left hv w.rate.le,w.rate]

lemma timing (T : ℝ) : Times (stop T) (edge T) (3*π/2) (5*π/2) (7*π/2) := by
  unfold stop edge advance
  split <;> constructor <;> linarith [pi_pos]

lemma Window.stops (w : Window T F) : stop T ∈ Icc 0 T := by
  unfold stop advance threshold
  split <;> constructor <;> linarith [pi_pos,w.long]

lemma spends (T F : ℝ) : base T F (stop T) = budget F := by
  rw [base,(timing T).finish]
  unfold budget stop edge
  ring

lemma Window.spends (w : Window T F) : target T F T = budget F := by
  rw [target,coast,min_eq_right w.stops.2,Far.spends]

lemma Window.cap (w : Window T F) : Capped T F id (target T F) :=
  coast_cap w.stops w.rate.le
    ((timing T).cap (right_mem_Icc.mpr w.rate.le) (left_mem_Icc.mpr w.rate.le))

lemma target_response (w : Window T F) (z : Newton T θ (target T F) r p) :
    F*reward T - F/50 < score 0 (target T F) r p T := by
  have h := of_cap w.rate.le w.cap (w.spends.trans_le w.feasible)
  have he := (timing T).followed w.stops h z
  have hv : program F 0 (edge T) (3*π/2) (5*π/2) (7*π/2) (stop T) = budget F := spends T F
  rw [hv] at he
  unfold target base reward
  linarith [(abs_lt.mp (he.trans_lt w.noise)).1]

theorem separation (w : Window T F) (z : Newton T θ (target T F) r p)
    (k : Pulses T F q) (e : q T = budget F) (m : Newton T φ q R P) :
    F/4 < |r T-R T| + |p T-P T| := by
  have hl := of_cap w.rate.le w.cap (w.spends.trans_le w.feasible)
  have hr := of_cap w.rate.le (k.bound w.duration w.rate.le) (e.trans_le w.feasible)
  have hg := projected_gap (β := 0) m z hr hl w.duration (e.trans w.spends.symm)
  obtain ⟨a,b,c,d,t,_,hh⟩ := k.cost w.duration w.rate e w.feasible m 0
  simp only [sub_zero] at hh
  rw [abs_sub_comm (R T),abs_sub_comm (P T)] at hg
  linarith [target_response w z,mul_le_mul_of_nonneg_left (advantage t) w.rate.le,
    (abs_lt.mp (hh.trans_lt w.noise)).2,w.rate]

theorem no_two (w : Window T F) :
    Capped T F id (target T F) ∧ target T F T = budget F ∧
    ∃ θ r p, Newton T θ (target T F) r p ∧
    ∀ q φ R P, Pulses T F q → q T = budget F → Newton T φ q R P →
      F/4 < |r T-R T| + |p T-P T| := by
  obtain ⟨_,_,_,n⟩ := exists_motion w.duration (of_cap w.rate.le w.cap (w.spends.trans_le w.feasible))
  exact ⟨w.cap,w.spends,_,_,_,n,fun _ _ _ _ k e m => separation w n k e m⟩

end LongWind.Far
