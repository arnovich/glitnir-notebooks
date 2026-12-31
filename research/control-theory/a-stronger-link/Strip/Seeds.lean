import Strip.Grid
import Tilt.Family

/-! # A two-parameter patch of initial values on a specified shell

The horizontal parameter chooses R−2 and the vertical parameter
chooses E. The positive solution of one quadratic equation fixes C. -/
namespace Chain.Strip
open Set Tilt Grid
noncomputable section

def patch : Set Plane := box (1/100) (1/2000)

def init (d Q : ℝ) (x : Plane) : Point :=
  let v := d*x.2/2
  ![2+x.1,0,Real.sqrt (Q-(2+x.1)^2-x.2^2+v^2)+v,x.2]

def near (Q : ℝ) : Prop := |Q-5| ≤ 9/100000

variable {d Q : ℝ} {x : Plane}

theorem init_cont (d Q : ℝ) : Continuous (init d Q) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [init] <;> fun_prop

theorem coords (hx : x ∈ patch) :
    0 ≤ x.1 ∧ x.1 ≤ 1/100 ∧ -(1/2000) ≤ x.2 ∧ x.2 ≤ 1/2000 :=
  ⟨hx.1.1,hx.2.1,hx.1.2,hx.2.2⟩

theorem solve (hd : Small d) (hq : near Q) (hx : x ∈ patch) :
    let z := init d Q x
    9/10 ≤ z 2 ∧ z 2 ≤ 2 ∧ radius z = Q+d*marker z := by
  let v := d*x.2/2
  let a := Q-(2+x.1)^2-x.2^2+v^2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coords hx
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have hv : -1/1000 ≤ v ∧ v ≤ 1/1000 := by
    unfold v
    constructor <;> nlinarith only [h₃,h₄,hd₁,hd₂]
  have ha : 9/10 ≤ a ∧ a ≤ 11/10 := by
    unfold a
    constructor <;> nlinarith only [h₁,h₂,h₃,h₄,hq₁,hq₂,hv.1,hv.2,
      sq_nonneg x.2,sq_nonneg v]
  have h := Real.sq_sqrt (show 0 ≤ a by linarith only [ha.1])
  have hs := Real.sqrt_nonneg a
  refine ⟨?_,?_,?_⟩
  · change 9/10 ≤ Real.sqrt a+v
    nlinarith only [h,hs,ha.1,hv.1]
  · change Real.sqrt a+v ≤ 2
    nlinarith only [h,hs,ha.2,hv.2]
  · simp [radius,marker,init]
    unfold a v at h
    linear_combination h

theorem mark_init (d Q : ℝ) (x : Plane) : marker (init d Q x) = init d Q x 2*x.2 := by
  simp [marker,init]

theorem magnitude (hd : Small d) (hq : near Q) (hx : x ∈ patch) :
    |marker (init d Q x)| ≤ 1/1000 := by
  obtain ⟨_,_,a,b⟩ := coords hx
  obtain ⟨l,u,_⟩ := solve hd hq hx
  rw [mark_init,abs_le]
  constructor <;> nlinarith only [a,b,l,u]

theorem pen (d Q : ℝ) (x : Plane) : penalty (init d Q x) = x.1^2+2*x.2^2 := by
  simp [penalty,init]

theorem pen_le (d Q : ℝ) (hx : x ∈ patch) : penalty (init d Q x) ≤ 101/1000000 := by
  obtain ⟨a,b,c,h⟩ := coords hx
  rw [pen]
  nlinarith only [a,b,c,h]

theorem init_good (hd : Small d) (hq : near Q) (hx : x ∈ patch) :
    init d Q x ∈ good := by
  refine ⟨rfl,?_,?_,by linarith only [pen_le d Q hx]⟩
  all_goals
    obtain ⟨a,b⟩ := abs_le.mp (magnitude hd hq hx)
    obtain ⟨l,r⟩ := abs_le.mp hd
    obtain ⟨c,f⟩ := abs_le.mp hq
    rw [(solve hd hq hx).2.2]
    nlinarith only [a,b,l,r,c,f]

theorem init_shell (hd : Small d) (hq : near Q) (hx : x ∈ patch) :
    shell d (init d Q x) = 4*Q := by
  have h := (solve hd hq hx).2.2
  unfold radius marker at h
  unfold shell U V p s
  rw [show init d Q x 1 = 0 from rfl] at h ⊢
  linear_combination 4*h

end
end Chain.Strip
