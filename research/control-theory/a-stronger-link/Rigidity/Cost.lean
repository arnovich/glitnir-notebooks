import Rigidity.Data

/-! # Exact loss of efficiency in three squares

Keep the remainder terms of the two-budget bound. They measure three
independent failures of proportionality, including the two mismatches
between a drive and its adjacent lossy amplitude. -/
namespace Chain.Rigidity
open Set
noncomputable section

variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem rescale {M : ℝ} (hm : 0 < M) (c A U B : ℝ) :
    c/M^2*(1^2*U+M^2*A-2*1*M*B) = c/M^2*U+c*A-2*(c/M)*B := by
  field_simp

namespace Parameters

variable (q : Parameters g K P S)

def cost (e f h : ℝ) : ℝ := (q.w+2*g)*e^2 + q.c/q.M^2*f^2 + q.d/q.N^2*h^2

def primary (p s : ℝ → ℝ) (z : Amplitudes) (l r : ℝ) : ℝ :=
  q.w*fluence (fun t => z.a t-q.m*z.b t) l r +
  q.c/q.M^2*fluence (fun t => p t-q.M*z.a t) l r +
  q.d/q.N^2*fluence (fun t => s t-q.N*z.b t) l r

private theorem score (hlr : l ≤ r) (hz : Motion g K p s l r z) (iz : Prepared z l) :
    (z.x r)^2 + (z.a r)^2 + q.u*(z.b r)^2 + q.u*(z.y r)^2 +
    q.c*fluence z.a l r + q.d*fluence z.b l r +
    q.w*fluence (fun t => z.a t-q.m*z.b t) l r = 1 := by
  have loss := hz.loss hlr
  have flow := hz.flow hlr
  have exactSq := integrated_residual hlr hz.a_cont hz.b_cont 1 q.m
  rcases iz with ⟨hx,ha,hb,hy⟩
  simp only [population,Chain.right,hx,ha,hb,hy] at loss flow
  simp only [one_mul] at exactSq
  linear_combination loss + (q.u-1)*flow + q.w * exactSq +
    fluence z.a l r * q.left + fluence z.b l r * q.right -
    2*cross z.a z.b l r * q.middle

theorem primary_budget (hS : 0 < S) (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l)
    (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    q.root (z.x r) (z.a r) (z.b r) (z.y r) + q.primary p s z l r ≤ q.cap := by
  have hf := integrated_residual hlr hp.continuousOn hz.a_cont 1 q.M
  have hh := integrated_residual hlr hs.continuousOn hz.b_cont 1 q.N
  simp only [one_mul,hz.source hlr hp,iz.1] at hf
  simp only [one_mul,hz.signal hlr hs,iz.2.2.2] at hh
  have hf' := rescale q.mpos' q.c (fluence z.a l r) (fluence p l r) (1-z.x r)
  have hh' := rescale q.npos q.d (fluence z.b l r) (fluence s l r) (z.y r-0)
  have hc := q.cpos
  have hd := q.dpos
  unfold root primary
  rw [← q.calibrated hS,hf,hh,hf',hh']
  unfold leftover
  linear_combination q.score hlr hz iz + q.c/q.M^2 * bp + q.d/q.N^2 * bs

/-- The extra square from the one-side storage removes the degeneracy
at u=1, where the direct cost puts no weight on the middle mismatch. -/
def waste (p s : ℝ → ℝ) (z : Amplitudes) (l r : ℝ) : ℝ :=
  (q.w+2*g)*fluence (fun t => z.a t-q.m*z.b t) l r +
  q.c/q.M^2*fluence (fun t => p t-q.M*z.a t) l r +
  q.d/q.N^2*fluence (fun t => s t-q.N*z.b t) l r

def boundary (x y : ℝ) : ℝ := 1-(x^2+(q.aux.u+q.aux.d/S)*y^2)

theorem measured (hS : 0 < S) (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l)
    (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    q.root (z.x r) (z.a r) (z.b r) (z.y r) ≤ q.cap ∧
    q.waste p s z l r ≤ q.cap-q.root (z.x r) (z.a r) (z.b r) (z.y r)+q.boundary (z.x r) (z.y r) := by
  have H := q.primary_budget hS hlr hp hs hz iz bp bs
  have hn (f : ℝ → ℝ) : 0 ≤ fluence f l r :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  constructor
  · have a := mul_nonneg q.wnonneg (hn (fun t => z.a t-q.m*z.b t))
    have b := mul_nonneg (div_nonneg q.cpos.le (sq_nonneg q.M)) (hn (fun t => p t-q.M*z.a t))
    have c := mul_nonneg (div_nonneg q.dpos.le (sq_nonneg q.N)) (hn (fun t => s t-q.N*z.b t))
    exact (le_add_of_nonneg_right (add_nonneg (add_nonneg a b) c)).trans H
  have A := q.aux.ledger hlr hS hs hz iz bs
  have B := mul_nonneg (div_nonneg q.aux.cost.le (sq_nonneg (q.aux.m*S)))
    (hn (q.aux.last s z (z.y r)))
  have hb := mul_nonneg (zero_le_one.trans q.aux.high) (sq_nonneg (z.b r))
  unfold Assist.Tuning.first Assist.Tuning.remainder at A
  rw [q.agree] at A B
  unfold primary at H
  unfold waste boundary
  linear_combination H+A+B+hb+sq_nonneg (z.a r)

end Parameters
end
end Chain.Rigidity
