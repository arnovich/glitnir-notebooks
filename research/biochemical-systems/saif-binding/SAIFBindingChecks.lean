import SAIFBindingNotebook

/-! # Boundary and scope checks for the load-response comparison -/

open SAIF Set

example (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Ioc (boundary τ) (36/100))
    {X : ℝ → State} (hx : LoadBounds τ L X) : Onset τ L X :=
  onset hτ hL hx

example : boundary 87 < 345/1000 ∧ 345/1000 < boundary 14 :=
  ⟨by linarith [endpoint_brackets.2.2], by linarith [endpoint_brackets.1.1]⟩

example : ∃ X, LoadBounds 14 0 X ∧ ∀ t ∈ Icc (14:ℝ) 100, X t 1 ∈ Ioo (9/5:ℝ) (11/5) := by
  have tau : (14:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  obtain ⟨X,hx⟩ := load_exists 14 0 tau le_rfl
  exact ⟨X,hx, ((boundary_spec tau).2 0 le_rfl X hx).1 (by linarith [endpoint_brackets.1.1])⟩

example : ∃ X, LoadBounds 87 (21/10) X ∧ X 100 1 ∈ Ioo (188/100:ℝ) (192/100) := by
  have tau : (87:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  obtain ⟨X,hx⟩ := load_exists 87 (21/10) tau (by norm_num)
  exact ⟨X,hx,(five_percent tau (by norm_num) hx).2.2.2.1 100 (by norm_num)⟩

example : ∃ t ∈ Ioo (156/10:ℝ) (158/10), boundary t = 345/1000 :=
  last_switch.exists

example (τ : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) {X : ℝ → State}
    (hx : LoadBounds τ (36/100) X) :
    StrictMonoOn (fun t => X t 1 + X t 4) (Icc (τ+3/10) (τ+9/10)) :=
  (rising_total hτ (by norm_num) hx).1

/-- The upper edge of the small-load proof is also the lower edge of the
large-load argument. The same run satisfies both conclusions. -/
example : ∃ X, LoadBounds (75/2) (36/100) X ∧
    (∃ t ∈ Icc (75/2:ℝ) (75/2+56/100), X t 1 < 9/5) ∧
    (∀ t ∈ Icc (75/2:ℝ) 100, X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5)) := by
  have tau : (75/2:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  obtain ⟨X,hx⟩ := load_exists (75/2) (36/100) tau (by norm_num)
  refine ⟨X,hx,?_,total_small tau (by norm_num) hx⟩
  simpa only [show (0.56:ℝ) = 56/100 by norm_num, show (1.8:ℝ) = 9/5 by norm_num] using
    large_load tau (by norm_num) hx

/-- At the boundary, contact with 1.8 is allowed. -/
example : ∃ X, LoadBounds 14 (boundary 14) X ∧
    (∀ t ∈ Icc (14:ℝ) 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ∧
    ∃ m ∈ Ioo (14+1/2:ℝ) (14+3/5), X m 1 = 9/5 := by
  obtain ⟨X,hx,_,_,ok,at_edge,_⟩ := Notebook.capacity_limit 14 (boundary 14)
    (by norm_num) (by linarith [endpoint_brackets.1.1])
  obtain ⟨m,hm,hit,_⟩ := at_edge rfl
  exact ⟨X,hx,ok.mpr le_rfl,m,hm,hit⟩

/-- Capacity at the left endpoint of the five-percent interval. -/
example : ∃ X, LoadBounds 14 (19/10) X ∧ Opposed 14 X (29/100) (6/100) := by
  obtain ⟨X,hx,_,opp⟩ := Notebook.five_percent_load 14 (19/10) (by norm_num) (by norm_num)
  exact ⟨X,hx,opp⟩

/-- For an excess of 0.001 the two-sided bounds imply strictly more
than 0.05 and strictly less than 0.16 time units below the floor. -/
example (τ : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) :
    ∃ X, LoadBounds τ (boundary τ+1/1000) X ∧
      ∃ a b, b-a ∈ Ioo (5/100:ℝ) (16/100) ∧
        ∀ t ∈ Icc τ 100, X t 1 < 9/5 ↔ t ∈ Ioo a b := by
  have hL : boundary τ+1/1000 ∈ Ioc (boundary τ) (36/100) :=
    ⟨by linarith, by linarith [(boundary_spec hτ).1.2]⟩
  obtain ⟨X,hx,_,_,_,_,_,a,ha,b,hb,_,_,gap,_,width⟩ := Notebook.near_onset τ _ hτ hL
  have positive := sub_pos.mpr (ha.2.trans hb.1)
  refine ⟨X,hx,a,b,⟨?_,?_⟩,gap⟩
  · by_contra! h
    linarith only [width.1,pow_le_pow_left₀ positive.le h 2]
  · by_contra! h
    linarith only [width.2,pow_le_pow_left₀ (by norm_num) h 2]

/-- Reject a denominator interval whose lower endpoint is zero. -/
example : (⟨1,0,1⟩ : Ball).pos = false := by decide +kernel

/-- A false claim about the near-threshold stationary region is rejected. -/
example : (Tube.Strip.Family.mk false 3300 3600 [⟨11500,100000,.output,2000,2100⟩]).check
    11500 101000 false Tube.Strip.narrowTail Tube.Strip.narrowTail = false := by
  decide +kernel

/-- The unloaded startup is over by time three. -/
example (τ L : ℝ) (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L)
    {X : ℝ → State} (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc (3:ℝ) 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary τ :=
  from_three hτ hL hx

example : ∀ τ ∈ Icc (14:ℝ) 87, ∃ X, LoadBounds τ (3435/10000) X ∧
    ∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5:ℝ) (11/5) :=
  (Notebook.all_load_times (3435/10000) (by norm_num)).mpr endpoint_brackets.2.1.le

example : ∀ L ∈ Icc (0.3435:ℝ) 0.3468, ∃ p, physical L p ∧ field L p = 0 ∧
    p 1 ∈ Ioo (1.92238:ℝ) 1.92243 := by
  intro L hL
  obtain ⟨p,⟨hp,ep⟩,_⟩ := equilibrium_unique (L := L) (by linarith [hL.1])
  exact ⟨p,hp,ep,equilibrium_near_transition hL hp ep⟩

example : ∃ E ∈ Ioo (6.454420:ℝ) 6.454421,
    ∀ τ ∈ Icc (14:ℝ) 87, 18.6*boundary τ < E ∧ E < 18.8*boundary τ := by
  obtain ⟨E,hE,ratio,_⟩ := Notebook.stationary_capacity
  exact ⟨E,hE,ratio⟩

/-- Both readings on the very same run, even for the latest allowed switch. -/
example : ∃ X, LoadBounds 87 2 X ∧
    ∃ m ∈ Ioo (87+1/2:ℝ) (87+3/5),
      31.25/100 < (X 87 1 - X m 1) / X 87 1 ∧
      1.06 * (X 87 1 + X 87 4) < X m 1 + X m 4 := by
  have tau : (87:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  obtain ⟨X,hx⟩ := load_exists 87 2 tau (by norm_num)
  obtain ⟨m,hm,_,_,_,loss,total⟩ := Notebook.opposed_at_two 87 tau hx
  exact ⟨X,hx,m,hm,by linarith only [loss.1],by linarith only [total]⟩

/-- For a switch at time 14, time 15 lies strictly inside the deficit.
Membership at the return itself follows from the inclusive band. -/
example : ∃ X, LoadBounds 14 2 X ∧ ∃ r ∈ Ioo (16.7:ℝ) 16.9,
    IsLeast (stays 14 X) r ∧ X r 1 ∈ Icc (9/5:ℝ) (11/5) ∧ X 15 1 < 9/5 := by
  have tau : (14:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  obtain ⟨X,hx⟩ := load_exists 14 2 tau (by norm_num)
  obtain ⟨_,hd,r,hr,_,_,_,first,gap⟩ := Notebook.fixed_recovery 14 tau hx
  refine ⟨X,hx,r,⟨by linarith [hr.1],by linarith [hr.2]⟩,first,?_,?_⟩
  · exact first.1.2 r ⟨le_rfl,first.1.1.2⟩
  · exact (gap 15 (by norm_num)).mpr ⟨by linarith [hd.2],by linarith [hr.1]⟩
