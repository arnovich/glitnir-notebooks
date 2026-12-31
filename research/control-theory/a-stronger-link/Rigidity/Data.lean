import Pair

/-! # Parameters of the equality conditions

In the region (P+2g)(S+2g)≥4K², three distinct integrated squares
would all need to vanish at the previously derived envelope. Record
their coefficients and the endpoint forced by equality. -/
namespace Chain.Rigidity
noncomputable section

structure Parameters (g K P S : ℝ) where
  m : ℝ
  M : ℝ
  N : ℝ
  H : ℝ
  u : ℝ
  c : ℝ
  d : ℝ
  w : ℝ
  A : ℝ
  mpos : 0 < m
  mpos' : 0 < M
  npos : 0 < N
  upos : 0 < u
  cpos : 0 < c
  dpos : 0 < d
  wnonneg : 0 ≤ w
  gpos : 0 < g
  apos : 0 < A
  left : c+w = 2*g
  right : d+w*m^2 = 2*g*u
  middle : w*m = K*(u-1)
  tune : H*m = K*(1+m^2)
  beginShift : M-H = (P-S)/2
  pump : M = P+c
  readout : N*A = S
  target : A^2 = envelope g K P S
  fits : M*(u+d/S)*A^2 = P
  aux : Assist.Tuning g K S
  agree : aux.m = m
  edge : (c/M)^2+(aux.u+aux.d/S)*A^2 = 1

variable {g K P S : ℝ}

theorem parameters (hg : 0 < g) (hk : 0 < K) (hp : 0 < P) (hs : 0 < S)
    (left : (P-2*g)*(S+2*g) < 4*K^2) (right : (S-2*g)*(P+2*g) < 4*K^2)
    (cs : S^2 < 4*(g^2+K^2))
    (above : 4*K^2 ≤ (P+2*g)*(S+2*g)) : Nonempty (Parameters g K P S) := by
  let m := (S+2*g)/(2*K)
  let M := ((P+2*g)*(S+2*g)+4*K^2)/(2*(S+2*g))
  let u := (P+2*g)*(S+2*g)/(4*K^2)
  let c := (4*K^2-(P-2*g)*(S+2*g))/(2*(S+2*g))
  let d := (S+2*g)*(4*K^2-(S-2*g)*(P+2*g))/(8*K^2)
  let w := K*(u-1)/m
  let H := M-(P-S)/2
  let A := Real.sqrt (envelope g K P S)
  have he : 0 < envelope g K P S := by rw [envelope,ite_eq_left above]; positivity
  have ha : 0 < A := Real.sqrt_pos.mpr he
  have hsq : A^2 = envelope g K P S := Real.sq_sqrt he.le
  have hC := sub_pos.mpr left
  have hD := sub_pos.mpr right
  have hu : 1 ≤ u := (one_le_div₀ (by positivity)).mpr above
  have hm : 0 < m := by unfold m; positivity
  have β := critical_slope_pos hg hs cs
  obtain ⟨aux,_⟩ := Assist.tuning hg hk hs cs (half_pos β) (half_lt_self β)
  refine ⟨⟨m,M,S/A,H,u,c,d,w,A,hm,by unfold M; positivity,by positivity,zero_lt_one.trans_le hu,
    by unfold c; positivity,by unfold d; positivity,
    div_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hu)) hm.le,hg,ha,?_,?_,div_mul_cancel₀ _ hm.ne',?_,
    by unfold H; ring,?_,div_mul_cancel₀ _ ha.ne',hsq,?_,aux,?_,?_⟩⟩
  · unfold w u c m
    field_simp
    ring
  · unfold d w u m
    field_simp
    ring
  · unfold H M m
    field_simp
    ring
  · unfold M c
    field_simp
    ring
  · rw [hsq,envelope,ite_eq_left above]
    unfold M u d
    field_simp
    ring

  · unfold m
    apply (eq_div_iff (by positivity)).mpr
    linarith only [aux.match_eq]
  · have hl : 0 < limit g K S := by unfold limit; positivity
    have H : aux.u+aux.d/S = 1/limit g K S :=
      (eq_div_iff hl.ne').mpr ((mul_comm _ _).trans aux.norm)
    rw [H,hsq,envelope,ite_eq_left above]
    unfold M c limit
    field_simp
    ring

namespace Parameters

variable (b : Parameters g K P S)

def leftover : ℝ := b.c/b.M

def root (x a y z : ℝ) : ℝ :=
  (x-b.leftover)^2 + a^2 + b.u*y^2 + b.u*z^2 + (2*b.d/b.N)*z

def cap : ℝ := b.u*b.A^2+(2*b.d/b.N)*b.A

def delta : ℝ := b.N^2-b.M^2*b.m^2

def level (x z : ℝ) : ℝ := b.M*x+b.N*z-b.H

/-- At the prepared input the level is (P−S)/2. At the endpoint
forced by equality, its sign reverses. -/
theorem ends :
    b.level 1 0 = (P-S)/2 ∧ b.level b.leftover b.A = (S-P)/2 := by
  refine ⟨by simpa [level] using b.beginShift,?_⟩
  unfold level leftover
  rw [mul_div_cancel₀ _ b.mpos'.ne',b.readout]
  linarith only [b.beginShift,b.pump]

theorem calibrated (hs : 0 < S) :
    (1-b.leftover)^2+b.c/b.M^2*P+b.d/b.N^2*S = b.cap := by
  have hM := b.mpos'
  have hn := b.npos
  have he : (1-b.leftover)^2+b.c/b.M^2*P = P/b.M := by
    unfold leftover
    have hc := b.cpos
    have h : 0 < P+b.c := by rw [← b.pump]; exact hM
    rw [b.pump]
    field_simp
    ring
  have ha : b.A = S/b.N := (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans b.readout)
  have hf : P/b.M = (b.u+b.d/S)*b.A^2 := ((eq_div_iff hM.ne').mpr ((mul_comm _ _).trans (by simpa [mul_assoc] using b.fits))).symm
  rw [he,hf,cap,ha]
  field_simp
  ring

end Parameters
end
end Chain.Rigidity
