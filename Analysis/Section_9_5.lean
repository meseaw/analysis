import Mathlib.Tactic
import Mathlib.Data.Real.Sign
import Analysis.Section_9_3
import Analysis.Section_9_4

/-!
# Analysis I, Section 9.5: Left and right limits

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Left and right limits.
-/

namespace Chapter9

/-- Definition 9.5.1.  We give left and right limits the "junk" value of 0 if the limit does not exist. -/
abbrev RightLimitExists (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop := ∃ L, (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L)

open Classical in
noncomputable abbrev right_limit (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : ℝ := if h : RightLimitExists X f x₀ then h.choose else 0

abbrev LeftLimitExists (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop := ∃ L, (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds L)

open Classical in
noncomputable abbrev left_limit (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : ℝ := if h: LeftLimitExists X f x₀ then h.choose else 0

theorem right_limit.eq {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} {L:ℝ} (had: AdherentPt x₀ (X ∩ .Ioi x₀))
  (h: (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L)) : RightLimitExists X f x₀ ∧ right_limit X f x₀ = L := by
  have h' : RightLimitExists X f x₀ := by use L
  simp [right_limit, h']
  have hne : (nhdsWithin x₀ (X ∩ .Ioi x₀)).NeBot := by
    rwa [←mem_closure_iff_nhdsWithin_neBot, closure_def']
  exact tendsto_nhds_unique h'.choose_spec h

theorem left_limit.eq {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} {L:ℝ} (had: AdherentPt x₀ (X ∩ .Iio x₀))
  (h: (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds L)) : LeftLimitExists X f x₀ ∧ left_limit X f x₀ = L := by
  have h' : LeftLimitExists X f x₀ := by use L
  simp [left_limit, h']
  have hne : (nhdsWithin x₀ (X ∩ .Iio x₀)).NeBot := by
    rwa [←mem_closure_iff_nhdsWithin_neBot, closure_def']
  exact tendsto_nhds_unique h'.choose_spec h

theorem right_limit.eq' {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: RightLimitExists X f x₀) :
  (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds (right_limit X f x₀)) := by
  simp [right_limit, h]; exact h.choose_spec

theorem left_limit.eq' {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: LeftLimitExists X f x₀) :
  (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds (left_limit X f x₀)) := by
  simp [left_limit, h]; exact h.choose_spec

/-- Example 9.5.2.  The second part of this example is no longer operative as we assign "junk" values to our functions instead of leaving them undefined. -/
theorem right_limit.sign : right_limit .univ Real.sign 0 = 1 := by
  apply right_limit.eq _ _ |>.2
  . simp
    intro ε hε
    refine ⟨ε/2,by simp [hε],?_⟩
    simp
    rw [abs_of_nonneg (by linarith)]
    linarith
  simp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx _
  simp at hx
  simp [dist,Real.sign]
  grind

theorem left_limit.sign : left_limit .univ Real.sign 0 = -1 := by
  apply left_limit.eq _ _ |>.2
  . simp
    intro ε hε
    refine ⟨-(ε/2),by simp [hε],?_⟩
    simp
    rw [abs_of_nonneg (by linarith)]
    linarith
  simp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx _
  simp at hx
  simp [dist,Real.sign]
  grind

theorem right_limit.conv {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (had: AdherentPt x₀ (X ∩ .Ioi x₀))
  (h: RightLimitExists X f x₀)
  (a:ℕ → ℝ) (ha: ∀ n, a n ∈ X ∩ .Ioi x₀)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (right_limit X f x₀)) := by
  choose L hL using h
  apply Convergesto.comp _ ha hconv
  rwa [Convergesto.iff, (eq had hL).2]

theorem left_limit.conv {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (had: AdherentPt x₀ (X ∩ .Iio x₀))
  (h: LeftLimitExists X f x₀)
  (a:ℕ → ℝ) (ha: ∀ n, a n ∈ X ∩ .Iio x₀)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (left_limit X f x₀)) := by
  choose L hL using h
  apply Convergesto.comp _ ha hconv
  rwa [Convergesto.iff, (eq had hL).2]

/-- Proposition 9.5.3 -/
theorem ContinuousAt.iff_eq_left_right_limit {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: x₀ ∈ X)
  (had_left: AdherentPt x₀ (X ∩ .Iio x₀)) (had_right: AdherentPt x₀ (X ∩ .Ioi x₀)) :
  ContinuousWithinAt f X x₀ ↔ (RightLimitExists X f x₀ ∧ right_limit X f x₀ = f x₀) ∧ (LeftLimitExists X f x₀ ∧ left_limit X f x₀ = f x₀) := by
  -- This proof is written to follow the structure of the original text.
  constructor
  . intro hcon
    rw [ContinuousWithinAt.iff] at hcon
    constructor
    . apply right_limit.eq
      . exact had_right
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      specialize hcon ε hε
      obtain ⟨δ,hδ,hcon⟩:=hcon
      refine ⟨δ,hδ,?_⟩
      intro x hx hxx₀
      simp [dist,abs_lt] at hx hxx₀
      specialize hcon x (by simp [hx]; split_ands <;> try linarith)
      exact hcon
    apply left_limit.eq
    . exact had_left
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    specialize hcon ε hε
    obtain ⟨δ,hδ,hcon⟩:=hcon
    refine ⟨δ,hδ,?_⟩
    intro x hx hxx₀
    simp [dist,abs_lt] at hx hxx₀
    specialize hcon x (by simp [hx]; split_ands <;> try linarith)
    exact hcon
  intro ⟨ ⟨ hre, hright⟩, ⟨ hle, lheft ⟩ ⟩
  set L := f x₀
  have := (ContinuousWithinAt.tfae X f x₀).out 0 2
  rw [this]
  intro ε hε
  apply right_limit.eq' at hre
  apply left_limit.eq' at hle
  rw [hright, ←Convergesto.iff] at hre
  rw [lheft, ←Convergesto.iff] at hle
  simp [Convergesto, Real.CloseNear, Real.CloseFn] at hre hle
  choose δ_plus hδ_plus hre using hre ε hε
  choose δ_minus hδ_minus hle using hle ε hε
  use min δ_plus δ_minus, (by positivity)
  intro x hx hxx₀
  simp [abs_lt] at hxx₀
  obtain hlt | rfl | hgt := lt_trichotomy x x₀
  . exact hle x hx hlt (by linarith) (by linarith)
  . simp [hε]
  exact hre x hx hgt (by linarith) (by linarith)

abbrev HasJumpDiscontinuity (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  RightLimitExists X f x₀ ∧ LeftLimitExists X f x₀ ∧ right_limit X f x₀ ≠ left_limit X f x₀

example : HasJumpDiscontinuity .univ Real.sign 0 := by
  have hr:=right_limit.sign
  have hl:=left_limit.sign
  constructor
  . contrapose hr
    apply ne_of_eq_of_ne _ (show (0:ℝ)≠1 by simp)
    simp [hr]
  constructor
  . contrapose hl
    apply ne_of_eq_of_ne _ (show (0:ℝ)≠-1 by simp)
    simp [hl]
  rw [hr,hl]
  norm_num

abbrev HasRemovableDiscontinuity (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  RightLimitExists X f x₀ ∧ LeftLimitExists X f x₀ ∧ right_limit X f x₀ = left_limit X f x₀
  ∧ right_limit X f x₀ ≠ f x₀

example : HasRemovableDiscontinuity .univ f_9_3_17 0 := by
  have hr:=right_limit.eq (X:=.univ) (f:=f_9_3_17) (x₀:=0) (L:=0) (by
    simp
    rw [←closure_def',closure_of_Ioi]
    simp
  ) (by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨1,by simp,?_⟩
    intro x hx _
    simp at hx
    simp [f_9_3_17]
    grind
  )
  have hl:=left_limit.eq (X:=.univ) (f:=f_9_3_17) (x₀:=0) (L:=0) (by
    simp
    rw [←closure_def',closure_of_Iio]
    simp
  ) (by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨1,by simp,?_⟩
    intro x hx _
    simp at hx
    simp [f_9_3_17]
    grind
  )
  simp only [HasRemovableDiscontinuity]
  simp [hr,hl]

lemma right_limit.inv:¬RightLimitExists Set.univ (fun x ↦ 1 / x) 0:=by
  intro hr
  obtain ⟨L,hL⟩:=hr
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  specialize hL 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=hL
  set L':=1/(|L|+1)
  have hL':0<L':=by simp [L']; have:=abs_nonneg L; linarith
  specialize h (x:=min (δ/2) L') (by simp [hδ,hL'])
    (by simp; grind)
  simp only [dist,abs_lt] at h
  obtain ⟨_,h⟩:=h
  rw [lt_iff_not_ge] at h
  apply h
  rw [le_sub_iff_add_le']
  apply le_trans (show L+1≤|L|+1 by simp [le_abs])
  apply le_of_eq_of_le (show |L|+1=1/L' by simp [L'])
  field_simp
  simp
example : ¬ HasRemovableDiscontinuity .univ (fun x ↦ 1/x) 0 := by
  intro h
  apply right_limit.inv
  tauto

example : ¬ HasJumpDiscontinuity .univ (fun x ↦ 1/x) 0 := by
  intro h
  apply right_limit.inv
  tauto

/- Exercise 9.5.1: Write down a definition of what it would mean for a limit of a function to be `+∞` or `-∞`, apply to `fun x ↦ 1/x`, and state and prove a version of Proposition 9.3.9. -/
abbrev Convergesto.toTop(X:Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  ∀L,∃δ>0,∀x∈X∩Set.Ioo (x₀-δ) (x₀+δ),f x>L
abbrev Convergesto.toBot(X:Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  ∀L,∃δ>0,∀x∈X∩Set.Ioo (x₀-δ) (x₀+δ),f x<L
abbrev RightLimitExists' (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  (∃ L, (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L))∨
  Convergesto.toTop (X∩.Ioi x₀) f x₀∨
  Convergesto.toBot (X∩.Ioi x₀) f x₀
abbrev LeftLimitExists' (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  (∃ L, (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds L))∨
  Convergesto.toTop (X∩.Iio x₀) f x₀∨
  Convergesto.toBot (X∩.Iio x₀) f x₀
example:RightLimitExists' .univ (fun x↦1/x) 0:=by
  simp only [RightLimitExists']
  right
  left
  intro L
  let L':=1/(|L|+1)
  have hL':0<L':=by simp [L']; have:=abs_nonneg L; linarith
  refine ⟨L',hL',?_⟩
  intro x hx
  simp at hx
  apply lt_of_le_of_lt _ (show 1/L'<1/x by field_simp; rw [lt_div_iff₀ hx.1]; simp [hx])
  simp [L']
  grind
example:LeftLimitExists' .univ (fun x↦1/x) 0:=by
  simp only [LeftLimitExists']
  right
  right
  intro L
  let L':=1/(|L|+1)
  have hL':0<L':=by simp [L']; have:=abs_nonneg L; linarith
  refine ⟨L',hL',?_⟩
  intro x hx
  simp at hx
  apply lt_of_lt_of_le (show 1/x< -(1/L') by field_simp; rw [div_lt_iff_of_neg hx.1]; grind)
  simp [L']
  grind
theorem Convergesto.toTop_iff{X:Set ℝ} {f:ℝ→ℝ} {x₀:ℝ}:
  Convergesto.toTop X f x₀↔∀a:ℕ→ℝ,(∀n,a n∈X)→
  Filter.atTop.Tendsto a (nhds x₀)→
  Filter.atTop.Tendsto (fun n↦f (a n)) Filter.atTop:=by
  constructor
  . intro h a haX ha
    rw [Filter.tendsto_atTop]
    intro L
    simp [Filter.eventually_atTop]
    specialize h L
    obtain ⟨δ,hδ,h⟩:=h
    rw [Metric.tendsto_atTop] at ha
    specialize ha δ hδ
    obtain ⟨N,hN⟩:=ha
    use N
    intro n hn
    specialize hN n hn
    simp [dist,abs_lt] at hN
    specialize h (a n) (by simp [haX]; split_ands <;> try linarith)
    exact h.le
  intro h L
  contrapose! h
  replace h(δ:ℝ) (hδ:δ>0):=by
    specialize h δ hδ
    simp at h
    exact h
  use fun n↦(h (1/(n+1)) (by positivity)).choose
  constructor
  . intro n
    exact (h _ (by positivity)).choose_spec.1.1
  constructor
  . rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    use N
    intro n hn
    replace hn:(N:ℝ)≤n:=mod_cast hn
    simp only [dist,abs_lt]
    replace h:=(h (1/(n+1)) (by positivity)).choose_spec
    obtain ⟨⟨_,hl,hr⟩,_⟩:=h
    constructor
    . rw [lt_sub_iff_add_lt]
      apply lt_trans _ hl
      rw [sub_eq_add_neg,add_comm x₀,add_lt_add_iff_right]
      simp
      field_simp at hN ⊢
      apply hN.trans
      field_simp
      linarith
    rw [sub_lt_iff_lt_add']
    apply hr.trans
    simp
    field_simp at hN ⊢
    apply hN.trans
    field_simp
    linarith
  simp only [Filter.tendsto_atTop,not_forall]
  refine ⟨|L|+1,?_⟩
  rw [Filter.eventually_atTop,not_exists]
  intro n
  simp only [not_forall]
  refine ⟨n,by simp,?_⟩
  have:=(h (1/(n+1)) (by positivity)).choose_spec
  simp only [not_le]
  grind
theorem Convergesto.toBot_iff{X:Set ℝ} {f:ℝ→ℝ} {x₀:ℝ}:
  Convergesto.toBot X f x₀↔∀a:ℕ→ℝ,(∀n,a n∈X)→
  Filter.atTop.Tendsto a (nhds x₀)→
  Filter.atTop.Tendsto (fun n↦f (a n)) Filter.atBot:=by
  constructor
  . intro h a haX ha
    rw [Filter.tendsto_atBot]
    intro L
    simp [Filter.eventually_atTop]
    specialize h L
    obtain ⟨δ,hδ,h⟩:=h
    rw [Metric.tendsto_atTop] at ha
    specialize ha δ hδ
    obtain ⟨N,hN⟩:=ha
    use N
    intro n hn
    specialize hN n hn
    simp [dist,abs_lt] at hN
    specialize h (a n) (by simp [haX]; split_ands <;> try linarith)
    exact h.le
  intro h L
  contrapose! h
  replace h(δ:ℝ) (hδ:δ>0):=by
    specialize h δ hδ
    simp at h
    exact h
  use fun n↦(h (1/(n+1)) (by positivity)).choose
  constructor
  . intro n
    exact (h _ (by positivity)).choose_spec.1.1
  constructor
  . rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    use N
    intro n hn
    replace hn:(N:ℝ)≤n:=mod_cast hn
    simp only [dist,abs_lt]
    replace h:=(h (1/(n+1)) (by positivity)).choose_spec
    obtain ⟨⟨_,hl,hr⟩,_⟩:=h
    constructor
    . rw [lt_sub_iff_add_lt]
      apply lt_trans _ hl
      rw [sub_eq_add_neg,add_comm x₀,add_lt_add_iff_right]
      simp
      field_simp at hN ⊢
      apply hN.trans
      field_simp
      linarith
    rw [sub_lt_iff_lt_add']
    apply hr.trans
    simp
    field_simp at hN ⊢
    apply hN.trans
    field_simp
    linarith
  simp only [Filter.tendsto_atBot,not_forall]
  refine ⟨-(|L|+1),?_⟩
  rw [Filter.eventually_atTop,not_exists]
  intro n
  simp only [not_forall]
  refine ⟨n,by simp,?_⟩
  have:=(h (1/(n+1)) (by positivity)).choose_spec
  simp only [not_le]
  grind


end Chapter9
