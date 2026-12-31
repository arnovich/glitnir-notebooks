import Population.Family

/-! # A mixture of uniform intervals with no point masses

Replace location t by the interval from t halfway toward c.
The whole interval stays strictly on the original side of c.
A continuous probe remains continuous at c after this averaging.
-/

namespace Population
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def half (c t : ℝ) := (c+t)/2

def average (c : ℝ) (f : Probe) (t : ℝ) :=
  if t = c then f c else (∫ x in half c t..t, f x)/(t - half c t)

def spread (c : ℝ) (p : Mix) (f : Probe) := p.mean (average c f)

def singletonTest (x t : ℝ) : ℝ := if t = x then 1 else 0

def Atomless (E : Reader) : Prop := ∀ x, E (singletonTest x) = 0

variable {l c t T : ℝ}

theorem half_ne (ne : t ≠ c) : t - half c t ≠ 0 := by
  unfold half
  exact fun eq => ne (by linarith only [eq])

theorem average_const {f : Probe} {b : ℝ} (ne : t ≠ c)
    (eq : ∀ x ∈ uIcc (half c t) t, f x = b) : average c f t = b := by
  have same : EqOn f (fun _ => b) (uIcc (half c t) t) := fun x hx => eq x hx
  simp only [average, ne, ↓reduceIte]
  rw [intervalIntegral.integral_congr same, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm, mul_div_cancel_right₀ _ (half_ne ne)]

theorem spread_unit (p : Mix) : spread c p (fun _ => 1) = 1 := by
  refine (p.congr (g := fun _ => 1) (fun i => ?_)).trans (p.const 1)
  by_cases ne : p.time i = c
  · simp [average, ne]
  exact average_const ne (fun _ _ => rfl)

theorem spread_atomless {p : Mix} (off : p.Supported (sides l c T)) :
    Atomless (spread c p) := by
  intro x
  refine (p.congr (g := fun _ => 0) (fun i => ?_)).trans (p.const 0)
  have ne : p.time i ≠ c := (off i).elim (fun h => h.2.ne) (fun h => h.1.ne')
  have avoid : ∀ᵐ t : ℝ, t ≠ x := by
    rw [ae_iff]
    simp
  have eq : (∫ t in half c (p.time i)..p.time i, singletonTest x t) =
      ∫ _ in half c (p.time i)..p.time i, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [avoid] with t ht
    exact fun _ => by simp [singletonTest, ht]
  simp [average, ne, eq]

theorem same_side (ht : t ∈ sides l c T) {x : ℝ} (hx : x ∈ uIcc (half c t) t) :
    x ∈ sides l c T ∧ above c x = above c t := by
  unfold half at hx
  rcases ht with left | right
  · have h : x ∈ Ioo l c := by
      rcases mem_uIcc.mp hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith [left.1,left.2]
    exact ⟨Or.inl h, by simp [above, h.2.not_gt, left.2.not_gt]⟩
  have h : x ∈ Ioo c T := by
    rcases mem_uIcc.mp hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith [right.1,right.2]
  exact ⟨Or.inr h, by simp [above, h.1, right.1]⟩

theorem spread_tracking (w : Crossing l c T) {p : Mix} (off : p.Supported (sides l c T)) :
    spread c p (tracking T) = p.mean (above c) := by
  apply p.congr
  intro i
  have ne : p.time i ≠ c := (off i).elim (fun h => h.2.ne) (fun h => h.1.ne')
  apply average_const ne
  intro x hx
  obtain ⟨side, same⟩ := same_side (off i) hx
  exact (w.label side).1.trans same

theorem average_at (lc : l < c) (ct : c < T) {f : Probe} (hf : ContinuousOn f (Icc l T)) :
    ContinuousAt (average c f) c := by
  rw [Metric.continuousAt_iff]
  intro ε ep
  obtain ⟨δ, dp, bound⟩ := Metric.continuousOn_iff.mp hf c ⟨lc.le, ct.le⟩ (ε/2) (by positivity)
  refine ⟨min δ (min (c-l) (T-c)), by exact lt_min dp (lt_min (sub_pos.mpr lc)
    (sub_pos.mpr ct)), ?_⟩
  intro t close
  by_cases ne : t = c
  · simpa [ne] using ep
  have dist : |t-c| < δ := by rw [Real.dist_eq] at close; exact (lt_min_iff.mp close).1
  have ht : t ∈ Icc l T := by
    rw [Real.dist_eq] at close
    obtain ⟨left,right⟩ := lt_min_iff.mp (lt_min_iff.mp close).2
    exact ⟨by linarith only [(abs_lt.mp left).1], by linarith only [(abs_lt.mp right).2]⟩
  have mid : half c t ∈ Icc l T := by
    unfold half
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sub := uIcc_subset_Icc mid ht
  have near (x : ℝ) (hx : x ∈ uIoc (half c t) t) : ‖f x - f c‖ ≤ ε/2 := by
    have mem := uIoc_subset_uIcc hx
    have d : |x-c| < δ := by
      unfold half at mem
      rcases mem_uIcc.mp mem with ⟨a,b⟩ | ⟨a,b⟩ <;> apply abs_lt.mpr <;>
        constructor <;> linarith only [a,b,(abs_lt.mp dist).1,(abs_lt.mp dist).2,dp]
    simpa only [Real.norm_eq_abs, Real.dist_eq] using
      (bound x (sub mem) (by rwa [Real.dist_eq])).le
  have diff := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - f c) near
  rw [intervalIntegral.integral_sub (hf.mono sub).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at diff
  simp only [Real.dist_eq, average, ne, ↓reduceIte]
  rw [div_sub' (half_ne ne), abs_div]
  exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr (half_ne ne))).mpr
    diff) (by linarith only [ep])

namespace Survey

def Admissible (s : Set ℝ) {n : ℕ} (a : Survey n) :=
  a.Each (fun f => ContinuousOn f s)

theorem admissible_ask {n : ℕ} (s : Set ℝ) (f : Probe) (next : ℝ → Survey n) :
    (ask f next).Admissible s = (ContinuousOn f s ∧ ∀ x, (next x).Admissible s) := rfl

def localMeans (c : ℝ) {n : ℕ} : Survey n → Survey n :=
  Nat.rec (motive := fun m => Survey m → Survey m) (fun _ => done)
    (fun m prev (a : Probe × (ℝ → Survey m)) =>
      ask (average c a.1) (fun x => prev (a.2 x))) n

theorem local_ask {n : ℕ} (c : ℝ) (f : Probe) (next : ℝ → Survey n) :
    (ask f next).localMeans c = ask (average c f) (fun x => (next x).localMeans c) := rfl

theorem local_regular {n : ℕ} (a : Survey n) (w : Crossing l c T)
    (h : a.Admissible (Icc l T)) : (a.localMeans c).Regular c := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨f,next,rfl⟩ := a.unpack
    rw [admissible_ask] at h
    rw [local_ask, regular_ask]
    exact ⟨average_at w.left w.right h.1, fun x => ih (next x) (h.2 x)⟩

theorem local_answers {n : ℕ} (a : Survey n) (p : Mix) :
    (a.localMeans c).answers p.mean = a.answers (spread c p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨f,next,rfl⟩ := a.unpack
    rw [local_ask, answers_ask, answers_ask, ih]
    rfl

end Survey

/-- Each component is a genuine uniform law on an interval of
positive length. The two mixtures need not share the intervals. -/
theorem continuous_populations (w : Crossing l c T) {n : ℕ} (a : Survey n)
    (h : a.Admissible (Icc l T)) {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T n p q ∧
      Atomless (spread c p) ∧ Atomless (spread c q) ∧
      a.answers (spread c p) = a.answers (spread c q) ∧
      1-ε < spread c q (tracking T) - spread c p (tracking T) := by
  obtain ⟨p, q, off, same, gap⟩ :=
    adaptive w.left w.right (a.localMeans c) (a.local_regular w h) ep
  rw [Survey.local_answers, Survey.local_answers] at same
  refine ⟨p, q, off, spread_atomless off.left, spread_atomless off.right, same, ?_⟩
  rwa [spread_tracking w off.right, spread_tracking w off.left]

end
end Population
