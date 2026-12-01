import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Analysis.Section_6_4
import Analysis.Section_6_6
import Analysis.Section_6_epilogue
/-!
# Analysis I, Section 9.1: Subsets of the real line

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of Mathlib intervals.
- Adherent points, limit points, isolated points.
- Closed sets and closure.
- The Heine-Borel theorem for the real line.

-/

variable (I : Type*)

/- Definition 9.1.1 (Intervals) -/
#check Set.Icc_def
#check Set.Ico_def
#check Set.Ioc_def
#check Set.Ioo_def
#check Set.Ici_def
#check Set.Ioi_def
#check Set.Iic_def
#check Set.Iio_def

#check EReal.image_coe_Icc
#check EReal.image_coe_Ico
#check EReal.image_coe_Ioc
#check EReal.image_coe_Ioo
#check EReal.image_coe_Ici
#check EReal.image_coe_Ioi
#check EReal.image_coe_Iic
#check EReal.image_coe_Iio

/-- Example 9.1.4 -/
example {a b: EReal} (h: a > b) : Set.Icc a b = ∅ := by
  ext; grind

example {a b: EReal} (h: a ≥ b) : Set.Ico a b = ∅ := by
  ext; grind

example {a b: EReal} (h: a ≥ b) : Set.Ioc a b = ∅ := by
  ext; grind

example {a b: EReal} (h: a ≥ b) : Set.Ioo a b = ∅ := by
  ext; grind

example {a b: EReal} (h: a = b) : Set.Icc a b = {a} := by
  ext; grind

/--
Definition 9.1.5.  Note that a slightly different {name}`Real.Adherent` was defined in
Chapter 6.4
-/
abbrev Real.adherent' (ε:ℝ) (x:ℝ) (X: Set ℝ) := ∃ y ∈ X, |x - y| ≤ ε

/-- Example 9.1.7 -/
example : (0.5:ℝ).adherent' 1.1 (.Ioo 0 1) := by
  use 0.9
  simp
  norm_num

example : ¬ (0.1:ℝ).adherent' 1.1 (.Ioo 0 1) := by
  intro h
  obtain ⟨y,hy,hclose⟩:=h
  simp at hy
  rw [abs_of_nonneg (by linarith)] at hclose
  linarith

example : (0.5:ℝ).adherent' 1.1 {1,2,3} := by
  use 1
  simp
  norm_num


namespace Chapter9

/-- Definition 9.1.8 (Adherent points). -/
abbrev AdherentPt (x:ℝ) (X:Set ℝ) := ∀ ε > (0:ℝ), ε.adherent' x X

example : AdherentPt 1 (.Ioo 0 1) := by
  intro ε hε
  use 1-(min ε 0.1)
  simp
  norm_num
  simp [hε]
  rw [abs_of_nonneg (by simp [hε.le])]
  simp

example : ¬ AdherentPt 2 (.Ioo 0 1) := by
  intro h
  specialize h 1 (by simp)
  obtain ⟨y,hy,hclose⟩:=h
  simp at hy
  rw [abs_of_nonneg (by linarith)] at hclose
  linarith

/-- Definition 9.1.10 (Closure).  Here we identify this definition with the Mathlib version. -/
theorem closure_def (X:Set ℝ) : closure X = { x | AdherentPt x X } := by
  ext; simp [Real.mem_closure_iff, AdherentPt, Real.adherent']
  constructor <;> intro h ε hε
  all_goals choose y hy hxy using h _ (half_pos hε); exact ⟨ _, hy, by rw [abs_sub_comm]; linarith ⟩

theorem closure_def' (X:Set ℝ) (x :ℝ) : x ∈ closure X ↔ AdherentPt x X := by
  simp [closure_def]

/-- identification of {name}`AdherentPt` with Mathlib's {name}`ClusterPt` -/
theorem AdherentPt_def (x:ℝ) (X:Set ℝ) : AdherentPt x X = ClusterPt x (.principal X) := by
  rw [←closure_def', mem_closure_iff_clusterPt]

/-- Lemma 9.1.11 / Exercise 9.1.1 (subset) -/
theorem subset_closure (X:Set ℝ): X ⊆ closure X := by
  intro x hx
  rw [closure_def']
  intro ε hε
  use x
  simp [hx,hε.le]

/-- Lemma 9.1.11 / Exercise 9.1.1 (union) -/
theorem closure_union (X Y:Set ℝ): closure (X ∪ Y) = closure X ∪ closure Y := by
  ext x
  constructor
  . intro h
    rw [closure_def'] at h
    simp [closure_def']
    contrapose! h
    simp at h ⊢
    obtain ⟨ε1,hε1,h1⟩:=h.1
    obtain ⟨ε2,hε2,h2⟩:=h.2
    use min ε1 ε2
    simp [hε1,hε2]
    intro y hy
    rcases hy with hy|hy
    . left
      exact h1 y hy
    right
    exact h2 y hy
  intro h
  simp at h
  rw [closure_def'] at h ⊢
  rw [closure_def'] at h
  intro ε hε
  rcases h with h|h
  . obtain ⟨y,hy,hclose⟩:=h ε hε
    use y
    simp [hy,hclose]
  obtain ⟨y,hy,hclose⟩:=h ε hε
  use y
  simp [hy,hclose]

/-- Lemma 9.1.11 / Exercise 9.1.1 (inter) -/
theorem closure_inter (X Y:Set ℝ): closure (X ∩ Y) ⊆ closure X ∩ closure Y := by
  intro x hx
  simp
  rw [closure_def'] at hx ⊢
  rw [closure_def']
  constructor
  . intro ε hε
    obtain ⟨y,hy,hclose⟩:=hx ε hε
    simp at hy
    use y
    simp [hy,hclose]
  intro ε hε
  obtain ⟨y,hy,hclose⟩:=hx ε hε
  simp at hy
  use y
  simp [hy,hclose]

/-- Lemma 9.1.11 / Exercise 9.1.1 (monotonicity) -/
theorem closure_subset {X Y:Set ℝ} (h: X ⊆ Y): closure X ⊆ closure Y := by
  intro x hx
  rw [closure_def'] at hx ⊢
  intro ε hε
  specialize hx ε hε
  obtain ⟨y,hy,hclose⟩:=hx
  use y
  simp [h hy,hclose]

/-- Lemma 9.1.11 / Exercise 9.1.1 (sandwich) -/
theorem closure_of_subset_closure {X Y:Set ℝ} (h: X ⊆ Y) (h' : Y ⊆ closure X): closure Y = closure X := by
  ext x
  rw [closure_def',closure_def']
  constructor
  . intro h ε hε
    specialize h (ε/2) (by simp [hε])
    obtain ⟨y,hy,hclose⟩:=h
    have:=h' hy
    rw [closure_def'] at this
    specialize this (ε/2) (by simp [hε])
    obtain ⟨z,hz,hclose'⟩:=this
    use z
    simp [hz]
    have:=abs_add_le (x-y) (y-z)
    simp at this
    linarith
  intro h ε hε
  specialize h ε hε
  obtain ⟨y,hy,hclose⟩:=h
  use y
  simp [h hy,hclose]

/-- Lemma 9.1.12 -/
theorem closure_of_Ioo {a b:ℝ} (h:a < b) : closure (.Ioo a b) = .Icc a b := by
  -- This proof is written to follow the structure of the original text.
  ext x; simp [closure_def, AdherentPt, Real.adherent']
  constructor
  . intro h; contrapose! h
    obtain h' | h' := le_or_gt a x
    . specialize h h'
      use x-b, by linarith
      intro y ⟨ _, _ ⟩; observe : x-y ≤ |x-y|; linarith
    use a-x, by linarith
    intro y ⟨ _, _ ⟩; observe : -(x-y) ≤ |x-y|; linarith
  intro ⟨ h1, h2 ⟩
  by_cases ha : x = a
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show a<min b (a+ε) by simp [h,hε])
    use q
    simp at hq
    simp [hq]
    rw [abs_of_nonpos (by simp [hq.1.le])]
    simp
    linarith
  by_cases hb : x = b
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show max a (b-ε)<b by simp [h,hε])
    simp at hq
    use q
    simp [hq]
    rw [abs_of_nonneg (by simp [hq.2.le])]
    linarith
  intro ε _; use x, (by exact ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb⟩); simp; order

theorem closure_of_Ioc {a b:ℝ} (hab:a < b) : closure (.Ioc a b) = .Icc a b := by
  ext x
  simp [closure_def',AdherentPt]
  constructor
  . intro h
    contrapose! h
    by_cases hax:a≤x
    . specialize h hax
      use (x-b)/2
      simp [h]
      intro y hay hyb
      rw [abs_of_nonneg (by simp; order)]
      linarith
    simp at hax
    use (a-x)/2
    simp [hax]
    intro y hay hyb
    rw [abs_of_nonpos (by simp; order)]
    simp
    linarith
  intro ⟨h1,h2⟩
  by_cases ha : x = a
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show a<min b (a+ε) by simp [hab,hε])
    use q
    simp at hq
    simp [hq]
    rw [abs_of_nonpos (by simp [hq.1.le])]
    simp
    grind
  by_cases hb : x = b
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show max a (b-ε)<b by simp [hab,hε])
    simp at hq
    use q
    simp [hq]
    rw [abs_of_nonneg (by simp [hq.2.le])]
    grind
  intro ε hε
  use x
  grind

theorem closure_of_Ico {a b:ℝ} (hab:a < b) : closure (.Ico a b) = .Icc a b := by
  ext x
  simp [closure_def',AdherentPt]
  constructor
  . intro h
    contrapose! h
    by_cases hax:a≤x
    . specialize h hax
      use (x-b)/2
      simp [h]
      intro y hay hyb
      rw [abs_of_nonneg (by simp; order)]
      linarith
    simp at hax
    use (a-x)/2
    simp [hax]
    intro y hay hyb
    rw [abs_of_nonpos (by simp; order)]
    simp
    linarith
  intro ⟨h1,h2⟩
  by_cases ha : x = a
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show a<min b (a+ε) by simp [hab,hε])
    use q
    simp at hq
    simp [hq]
    rw [abs_of_nonpos (by simp [hq.1.le])]
    simp
    grind
  by_cases hb : x = b
  . subst x
    intro ε hε
    obtain ⟨q,hq⟩:=exists_rat_btwn (show max a (b-ε)<b by simp [hab,hε])
    simp at hq
    use q
    simp [hq]
    rw [abs_of_nonneg (by simp [hq.2.le])]
    grind
  intro ε hε
  use x
  grind

theorem closure_of_Icc {a b:ℝ} : closure (.Icc a b) = .Icc a b := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    by_cases hax:a≤x
    . specialize h hax
      use (x-b)/2
      simp [h]
      intro y hay hyb
      rw [abs_of_nonneg (by simp; order)]
      linarith
    simp at hax
    use (a-x)/2
    simp [hax]
    intro y hay hyb
    rw [abs_of_nonpos (by simp; order)]
    simp
    linarith
  intro ⟨h1,h2⟩ ε hε
  use x
  grind

theorem closure_of_Ioi {a:ℝ} : closure (.Ioi a) = .Ici a := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    use (a-x)/2
    simp [h]
    intro y hay
    rw [abs_of_nonpos (by simp; order)]
    linarith
  intro h ε hε
  use x+ε
  constructor
  . linarith
  simp
  rw [abs_of_nonneg hε.le]

theorem closure_of_Ici {a:ℝ} : closure (.Ici a) = .Ici a := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    use (a-x)/2
    simp [h]
    intro y hay
    rw [abs_of_nonpos (by simp; order)]
    linarith
  intro h ε hε
  use x+ε
  constructor
  . linarith
  simp
  rw [abs_of_nonneg hε.le]

theorem closure_of_Iio {a:ℝ} : closure (.Iio a) = .Iic a := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    use (x-a)/2
    simp [h]
    intro y hay
    rw [abs_of_nonneg (by simp; order)]
    linarith
  intro h ε hε
  use x-ε
  constructor
  . linarith
  simp
  rw [abs_of_nonneg hε.le]

theorem closure_of_Iic {a:ℝ} : closure (.Iic a) = .Iic a := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    use (x-a)/2
    simp [h]
    intro y hay
    rw [abs_of_nonneg (by simp; order)]
    linarith
  intro h ε hε
  use x-ε
  constructor
  . linarith
  simp
  rw [abs_of_nonneg hε.le]

theorem closure_of_R : closure (.univ: Set ℝ) = .univ := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  intro ε hε
  use x
  simp [hε.le]

/-- Lemma 9.1.13 / Exercise 9.1.2 (N) -/
theorem closure_of_N :
  closure ((fun n:ℕ ↦ (n:ℝ)) '' .univ) = ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    by_cases hx:x<0
    . use -x/2
      simp [hx]
      intro y
      rw [abs_of_nonpos (by linarith)]
      simp
      linarith
    simp at hx
    have hlr:=Nat.ceil_le_floor_add_one x
    have hl:=Nat.floor_le hx
    set l:=Nat.floor x
    rw [le_iff_eq_or_lt] at hl
    rcases hl with hl|hl
    . exact h l hl |>.elim
    have hr:=Nat.le_ceil x
    set r:=Nat.ceil x
    rw [le_iff_eq_or_lt] at hr
    rcases hr with hr|hr
    . exact h r hr.symm |>.elim
    set d:=min (x-l) (r-x)
    have hd:0<d:=by simp [d,hl,hr]
    use d/2
    simp [hd]
    intro n
    by_cases hn:(n:ℝ)≤l
    . rw [abs_of_nonneg (by simp; order)]
      apply lt_of_lt_of_le (show d/2<d by simp [hd])
      simp [d]
      left
      linarith
    simp at hn
    replace hn:r≤n:=by
      by_contra! h
      replace h:=lt_of_lt_of_le h hlr
      simp at h
      order
    replace hn:(r:ℝ)≤n:=mod_cast hn
    rw [abs_of_nonpos (by simp; order)]
    apply lt_of_lt_of_le (show d/2<d by simp [hd])
    simp [d]
    right
    simp at hn
    exact hn
  intro h ε hε
  obtain ⟨y,hy⟩:=h
  use y
  simp [hy,hε.le]

/-- Lemma 9.1.13 / Exercise 9.1.2 (Z) -/
theorem closure_of_Z :
  closure ((fun n:ℤ ↦ (n:ℝ)) '' .univ) = ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  constructor
  . intro h
    contrapose! h
    have hlr:=Int.ceil_le_floor_add_one x
    have hl:=Int.floor_le x
    set l:=Int.floor x
    rw [le_iff_eq_or_lt] at hl
    rcases hl with hl|hl
    . exact h l hl |>.elim
    have hr:=Int.le_ceil x
    set r:=Int.ceil x
    rw [le_iff_eq_or_lt] at hr
    rcases hr with hr|hr
    . exact h r hr.symm |>.elim
    set d:=min (x-l) (r-x)
    have hd:0<d:=by simp [d,hl,hr]
    use d/2
    simp [hd]
    intro n
    by_cases hn:(n:ℝ)≤l
    . rw [abs_of_nonneg (by simp; order)]
      apply lt_of_lt_of_le (show d/2<d by simp [hd])
      simp [d]
      left
      linarith
    simp at hn
    replace hn:r≤n:=by
      by_contra! h
      replace h:=lt_of_lt_of_le h hlr
      simp at h
      order
    replace hn:(r:ℝ)≤n:=mod_cast hn
    rw [abs_of_nonpos (by simp; order)]
    apply lt_of_lt_of_le (show d/2<d by simp [hd])
    simp [d]
    right
    simp at hn
    exact hn
  intro h ε hε
  obtain ⟨y,hy⟩:=h
  use y
  simp [hy,hε.le]

/-- Lemma 9.1.13 / Exercise 9.1.2 (Q) -/
theorem closure_of_Q :
  closure ((fun n:ℚ ↦ (n:ℝ)) '' .univ) = .univ := by
  ext x
  simp only [closure_def',AdherentPt,Real.adherent']
  simp
  intro ε hε
  obtain ⟨q,hq⟩:=exists_rat_btwn (show x<x+ε by simp [hε])
  use q
  rw [abs_of_nonpos (by simp; order)]
  simp
  linarith

/-- Lemma 9.1.14 / Exercise 9.1.4 -/
theorem limit_of_AdherentPt (X: Set ℝ) (x:ℝ) :
  AdherentPt x X ↔ ∃ a : ℕ → ℝ, (∀ n, a n ∈ X) ∧ Filter.atTop.Tendsto a (nhds x) := by
  constructor
  . intro h
    use fun n↦
      (h (1/(n+1)) (by simp; linarith)).choose
    constructor
    . intro n
      have:=(h (1/(n+1)) (by simp; linarith)).choose_spec
      exact this.1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    use N
    intro n hn
    replace hn:(N:ℝ)≤n:=mod_cast hn
    rw [Real.dist_eq,abs_sub_comm]
    have:=(h (1/(n+1)) (by simp; linarith)).choose_spec
    apply lt_of_le_of_lt this.2
    field_simp at hN ⊢
    apply hN.trans
    field_simp
    linarith
  intro ⟨a,haX,ha⟩ ε hε
  rw [Metric.tendsto_atTop] at ha
  specialize ha ε hε
  obtain ⟨N,hN⟩:=ha
  specialize hN N (by simp)
  simp [dist,abs_sub_comm] at hN
  refine ⟨a N,haX N,hN.le⟩

theorem AdherentPt.of_mem {X: Set ℝ} {x: ℝ} (h: x ∈ X) : AdherentPt x X := by
  rw [limit_of_AdherentPt]; use fun _ ↦ x; simp [h]

/-- Definition 9.1.15.  Here we use the Mathlib definition. -/
theorem isClosed_def (X:Set ℝ): IsClosed X ↔ closure X = X :=
  closure_eq_iff_isClosed.symm

theorem isClosed_def' (X:Set ℝ): IsClosed X ↔ ∀ x, AdherentPt x X → x ∈ X := by
  simp [isClosed_def, subset_antisymm_iff, subset_closure]; simp [closure_def]; rfl

/-- Examples 9.1.16 (Icc) -/
theorem Icc_closed {a b:ℝ} : IsClosed (.Icc a b) := by
  rw [isClosed_def]
  exact closure_of_Icc

/-- Examples 9.1.16 (Ici) -/
theorem Ici_closed (a:ℝ) : IsClosed (.Ici a) := by
  rw [isClosed_def]
  exact closure_of_Ici

/-- Examples 9.1.16 (Iic) -/
theorem Iic_closed (a:ℝ) : IsClosed (.Iic a) := by
  rw [isClosed_def]
  exact closure_of_Iic

/-- Examples 9.1.16 (R) -/
theorem R_closed : IsClosed (.univ : Set ℝ) := by
  rw [isClosed_def]
  exact closure_of_R

/-- Examples 9.1.16 (Ico) -/
theorem Ico_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ico a b) := by
  intro hclose
  rw [isClosed_def'] at hclose
  specialize hclose b (by
    have:b∈Set.Icc a b:=by simp [h.le]
    rw [←closure_of_Ico h,closure_def'] at this
    exact this
  )
  simp at hclose

/-- Examples 9.1.16 (Ioc) -/
theorem Ioc_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ioc a b) := by
  intro hclose
  rw [isClosed_def'] at hclose
  specialize hclose a (by
    have:a∈Set.Icc a b:=by simp [h.le]
    rw [←closure_of_Ioc h,closure_def'] at this
    exact this
  )
  simp at hclose

/-- Examples 9.1.16 (Ioo) -/
theorem Ioo_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ioo a b) := by
  intro hclose
  rw [isClosed_def'] at hclose
  specialize hclose a (by
    have:a∈Set.Icc a b:=by simp [h.le]
    rw [←closure_of_Ioo h,closure_def'] at this
    exact this
  )
  simp at hclose

/-- Examples 9.1.16 (Ioi) -/
theorem Ioi_not_closed (a:ℝ) : ¬ IsClosed (.Ioi a) := by
  intro hclose
  rw [isClosed_def'] at hclose
  specialize hclose a (by
    have:a∈Set.Ici a:=by simp
    rw [←closure_of_Ioi,closure_def'] at this
    exact this
  )
  simp at hclose

/-- Examples 9.1.16 (Iio) -/
theorem Iio_not_closed (a:ℝ) : ¬ IsClosed (.Iio a) := by
  intro hclose
  rw [isClosed_def'] at hclose
  specialize hclose a (by
    have:a∈Set.Iic a:=by simp
    rw [←closure_of_Iio,closure_def'] at this
    exact this
  )
  simp at hclose

/-- Examples 9.1.16 (N) -/
theorem N_closed : IsClosed ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
  rw [isClosed_def]
  exact closure_of_N

/-- Examples 9.1.16 (Z) -/
theorem Z_closed : IsClosed ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
  rw [isClosed_def]
  exact closure_of_Z

/-- Examples 9.1.16 (Q) -/
theorem Q_not_closed : ¬ IsClosed ((fun n:ℚ ↦ (n:ℝ)) '' .univ) := by
  intro hclose
  rw [isClosed_def,closure_of_Q] at hclose
  have:Real.sqrt 2∈Set.univ:=by simp
  rw [hclose] at this
  simp at this
  exact irrational_sqrt_two this

/-- Corollary 9.1.17 -/
theorem isClosed_iff_limits_mem (X: Set ℝ) :
  IsClosed X ↔ ∀ (a:ℕ → ℝ) (L:ℝ), (∀ n, a n ∈ X) → Filter.atTop.Tendsto a (nhds L) → L ∈ X := by
  rw [isClosed_def']
  constructor
  . intro h _ L _ _; apply h L; rw [limit_of_AdherentPt]; solve_by_elim
  intro _ _ hx; rw [limit_of_AdherentPt] at hx; grind

/-- Definition 9.1.18 (Limit points) -/
abbrev LimitPt (x:ℝ) (X: Set ℝ) := AdherentPt x (X \ {x})

/-- Identification with Mathlib's {name}`AccPt` -/
theorem LimitPt.iff_AccPt (x:ℝ) (X: Set ℝ) : LimitPt x X ↔ AccPt x (.principal X) := by
  rw [accPt_principal_iff_clusterPt,←AdherentPt_def]

/-- Definition 9.1.19 (Isolated points). -/
abbrev IsolatedPt (x:ℝ) (X: Set ℝ) := x ∈ X ∧ ∃ ε>0, ∀ y ∈ X \ {x}, |x-y| > ε

/-- Example 9.1.19 -/
example : AdherentPt 3 ((.Ioo 1 2) ∪ {3}) := by
  intro ε hε
  use 3
  simp [hε.le]

example : ¬ LimitPt 3 ((.Ioo 1 2) ∪ {3}) := by
  intro h
  simp [LimitPt] at h
  specialize h 0.5 (by norm_num)
  simp [Real.adherent'] at h
  obtain ⟨y,hy,h⟩:=h
  rw [abs_of_nonneg (by linarith)] at h
  linarith

example : IsolatedPt 3 ((.Ioo 1 2) ∪ {3}) := by
  simp [IsolatedPt]
  refine ⟨0.5,by norm_num,?_⟩
  intro y h1y hy2 hy3
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Remark 9.1.20 -/
theorem LimitPt.iff_limit (x:ℝ) (X: Set ℝ) :
  LimitPt x X ↔ ∃ a : ℕ → ℝ, (∀ n, a n ∈ X \ {x}) ∧ Filter.atTop.Tendsto a (nhds x) := by
  simp [limit_of_AdherentPt]

/-- Lemma 9.1.21 -/
theorem mem_Icc_isLimit {a b x:ℝ} (h: a < b) (hx: x ∈ Set.Icc a b) : LimitPt x (.Icc a b) := by
  -- This proof is written to follow the structure of the original text, with some slight simplifications.
  simp at hx
  rw [LimitPt.iff_limit]
  obtain hxb | hxb := le_iff_lt_or_eq.1 hx.2
  . use (fun n:ℕ ↦ (x + 1/(n+(b-x)⁻¹)))
    constructor
    . intro n; simp
      have : b - x > 0 := by linarith
      have : (b - x)⁻¹ > 0 := by positivity
      have : n + (b - x)⁻¹ > 0 := by linarith
      have : (n+(b - x)⁻¹)⁻¹ > 0 := by positivity
      have : (b-x)⁻¹ ≤ n + (b - x)⁻¹ := by linarith
      have : (n + (b - x)⁻¹)⁻¹ ≤ b-x := by rwa [inv_le_comm₀ ?_ ?_] <;> positivity
      grind
    convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
    convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+(b-x)⁻¹)) ?_ tendsto_natCast_atTop_atTop
    convert tendsto_mul_add_inv_atTop_nhds_zero 1 (b - x)⁻¹ (by norm_num) using 2 with n; simp
  subst x
  use fun n↦
    max a (b-1/(n+1))
  constructor
  . intro n
    simp [h]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
  use N
  intro n hn
  replace hn:(N:ℝ)≤n:=mod_cast hn
  simp only [dist]
  rw [abs_of_nonpos (by simp [h.le]; linarith)]
  simp only [neg_sub]
  apply lt_of_le_of_lt (show b-max a (b-1/(n+1))≤b-(b-1/(n+1)) by grind)
  simp
  field_simp at hN ⊢
  apply hN.trans
  field_simp
  linarith

theorem mem_Ico_isLimit {a b x:ℝ} (hx: x ∈ Set.Ico a b) : LimitPt x (.Ico a b) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n:ℕ ↦ (x + 1/(n+1+(b-x)⁻¹)))
  constructor
  . intro n; simp
    have : b - x > 0 := by linarith
    have : (b - x)⁻¹ > 0 := by positivity
    have : n+1+(b - x)⁻¹ > 0 := by linarith
    have : (n+1+(b - x)⁻¹)⁻¹ > 0 := by positivity
    have : (b-x)⁻¹ < n+1+(b - x)⁻¹ := by linarith
    have : (n+1+(b - x)⁻¹)⁻¹ < b-x := by rwa [inv_lt_comm₀ ?_ ?_] <;> positivity
    split_ands <;> try grind
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1+(b-x)⁻¹)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 (1+(b - x)⁻¹) (by norm_num) using 2 with n; simp
  ring

theorem mem_Ioc_isLimit {a b x:ℝ} (hx: x ∈ Set.Ioc a b) : LimitPt x (.Ioc a b) := by
  simp at hx
  rw [LimitPt.iff_limit]
  obtain hxb | hxb := le_iff_lt_or_eq.1 hx.2
  . use (fun n:ℕ ↦ (x + 1/(n+(b-x)⁻¹)))
    constructor
    . intro n; simp
      have : b - x > 0 := by linarith
      have : (b - x)⁻¹ > 0 := by positivity
      have : n + (b - x)⁻¹ > 0 := by linarith
      have : (n+(b - x)⁻¹)⁻¹ > 0 := by positivity
      have : (b-x)⁻¹ ≤ n + (b - x)⁻¹ := by linarith
      have : (n + (b - x)⁻¹)⁻¹ ≤ b-x := by rwa [inv_le_comm₀ ?_ ?_] <;> positivity
      grind
    convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
    convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+(b-x)⁻¹)) ?_ tendsto_natCast_atTop_atTop
    convert tendsto_mul_add_inv_atTop_nhds_zero 1 (b - x)⁻¹ (by norm_num) using 2 with n; simp
  subst x
  use fun n↦
    max ((a+b)/2) (b-1/(n+1))
  constructor
  . intro n
    simp
    split_ands <;> try grind
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
  use N
  intro n hn
  replace hn:(N:ℝ)≤n:=mod_cast hn
  simp only [dist]
  rw [abs_of_nonpos (by simp; split_ands <;> try linarith)]
  simp only [neg_sub]
  apply lt_of_le_of_lt (show b-max ((a+b)/2) (b-1/(n+1))≤b-(b-1/(n+1)) by grind)
  simp
  field_simp at hN ⊢
  apply hN.trans
  field_simp
  linarith

theorem mem_Ioo_isLimit {a b x:ℝ} (hx: x ∈ Set.Ioo a b) : LimitPt x (.Ioo a b) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n:ℕ ↦ (x + 1/(n+1+(b-x)⁻¹)))
  constructor
  . intro n; simp
    have : b - x > 0 := by linarith
    have : (b - x)⁻¹ > 0 := by positivity
    have : n+1+(b - x)⁻¹ > 0 := by linarith
    have : (n+1+(b - x)⁻¹)⁻¹ > 0 := by positivity
    have : (b-x)⁻¹ < n+1+(b - x)⁻¹ := by linarith
    have : (n+1+(b - x)⁻¹)⁻¹ < b-x := by rwa [inv_lt_comm₀ ?_ ?_] <;> positivity
    split_ands <;> try grind
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1+(b-x)⁻¹)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 (1+(b - x)⁻¹) (by norm_num) using 2 with n; simp
  ring

theorem mem_Ici_isLimit {a x:ℝ} (hx: x ∈ Set.Ici a) : LimitPt x (.Ici a) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n↦x+1/(n+1))
  constructor
  . intro n
    simp
    split_ands <;> try linarith
    apply le_trans hx
    simp
    linarith
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num) using 2 with n; simp

theorem mem_Ioi_isLimit {a x:ℝ} (hx: x ∈ Set.Ioi a) : LimitPt x (.Ioi a) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n↦x+1/(n+1))
  constructor
  . intro n
    simp
    split_ands <;> try linarith
    apply lt_trans hx
    simp
    linarith
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num) using 2 with n; simp

theorem mem_Iic_isLimit {a x:ℝ} (hx: x ∈ Set.Iic a) : LimitPt x (.Iic a) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n↦x-1/(n+1))
  constructor
  . intro n
    simp
    split_ands <;> try linarith
    apply le_trans hx
    simp
    linarith
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert (Filter.Tendsto.neg (f:=fun n:ℕ↦(1:ℝ)/(n+1)) (y:=0) ?_) using 1; . simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num) using 2 with n; simp

theorem mem_Iio_isLimit {a x:ℝ} (hx: x ∈ Set.Iio a) : LimitPt x (.Iio a) := by
  simp at hx
  rw [LimitPt.iff_limit]
  use (fun n↦x-1/(n+1))
  constructor
  . intro n
    simp
    split_ands <;> try linarith
    apply lt_trans _ hx
    simp
    linarith
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert (Filter.Tendsto.neg (f:=fun n:ℕ↦(1:ℝ)/(n+1)) (y:=0) ?_) using 1; . simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num) using 2 with n; simp

theorem mem_R_isLimit {x:ℝ} : LimitPt x (.univ) := by
  rw [LimitPt.iff_limit]
  use (fun n↦x+1/(n+1))
  constructor
  . intro n
    simp
    linarith
  convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
  convert Filter.Tendsto.comp (f := fun (k:ℕ) ↦ (k:ℝ)) (g := fun k ↦ 1/(k+1)) ?_ tendsto_natCast_atTop_atTop
  convert tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num) using 2 with n; simp

/-- Definition 9.1.22.  We use here Mathlib's {name}`Bornology.IsBounded` -/

theorem isBounded_def (X: Set ℝ) : Bornology.IsBounded X ↔ ∃ M > 0, X ⊆ .Icc (-M) M := by
  simp [isBounded_iff_forall_norm_le]
  constructor
  . intro ⟨ C, hC ⟩; use (max C 1)
    refine ⟨ lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_ ⟩
    peel hC with x hx hC; rw [abs_le'] at hC; simp [hC.1]; linarith [le_max_left C 1]
  intro ⟨ M, hM, hXM ⟩; use M; intro x hx; specialize hXM hx; simp_all [abs_le']; linarith [hXM.1]

/-- Example 9.1.23 (Icc) -/
theorem Icc_bounded (a b:ℝ) : Bornology.IsBounded (.Icc a b) := by
  rw [isBounded_def]
  use 1+(max |a| |b|)
  constructor
  . simp
    grind
  intro x hx
  simp at hx ⊢
  grind

/-- Example 9.1.23 (Ici) -/
theorem Ici_unbounded (a: ℝ) : ¬ Bornology.IsBounded (.Ici a) := by
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,h⟩:=h
  have haM:=by
    have:a∈Set.Ici a:=by simp
    replace this:=h this
    simp at this
    exact this
  specialize h (show M+1∈Set.Ici a by simp; linarith)
  simp at h
  linarith

/-- Example 9.1.23 (N) -/
theorem N_unbounded : ¬ Bornology.IsBounded ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,h⟩:=h
  obtain ⟨N,hN⟩:=exists_nat_gt M
  have:(N:ℝ)∈((fun n:ℕ ↦ (n:ℝ)) '' .univ):=by simp
  replace this:=h this
  simp at this
  linarith

/-- Example 9.1.23 (Z) -/
theorem Z_unbounded : ¬ Bornology.IsBounded ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,h⟩:=h
  obtain ⟨N,hN⟩:=exists_int_gt M
  have:(N:ℝ)∈((fun n:ℤ ↦ (n:ℝ)) '' .univ):=by simp
  replace this:=h this
  simp at this
  linarith

/-- Example 9.1.23 (Q) -/
theorem Q_unbounded : ¬ Bornology.IsBounded ((fun n:ℚ ↦ (n:ℝ)) '' .univ) := by
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,h⟩:=h
  obtain ⟨N,hN⟩:=exists_rat_gt M
  have:(N:ℝ)∈((fun n:ℚ ↦ (n:ℝ)) '' .univ):=by simp
  replace this:=h this
  simp at this
  linarith

/-- Example 9.1.23 (R) -/
theorem R_unbounded : ¬ Bornology.IsBounded (.univ: Set ℝ) := by
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,h⟩:=h
  have:M+1∈Set.univ:=by simp
  replace this:=h this
  simp at this
  linarith

open Chapter6 Sequence in
/-- Theorem 9.1.24 / Exercise 9.1.13 (Heine-Borel theorem for the line). -/
theorem Heine_Borel (X: Set ℝ) :
  IsClosed X ∧ Bornology.IsBounded X ↔ ∀ a : ℕ → ℝ, (∀ n, a n ∈ X) →
  (∃ n : ℕ → ℕ, StrictMono n
    ∧ ∃ L ∈ X, Filter.atTop.Tendsto (fun j ↦ a (n j)) (nhds L)) := by
  constructor
  . intro ⟨hclose,hbound⟩ a haX
    rw [isClosed_def'] at hclose
    rw [isBounded_def] at hbound
    obtain ⟨M,hM,hbound⟩:=hbound
    obtain ⟨b,hsub,hb⟩:=convergent_of_subseq_of_bounded (a:=a) (by
      refine ⟨M,hM.le,?_⟩
      intro n
      by_cases hn:0≤n
      . lift n to ℕ using hn
        specialize haX n
        replace haX:=hbound haX
        simp at haX
        simp [abs_le]
        exact haX
      simp [hn]
      exact hM.le
    )
    obtain ⟨f,hmono,hf⟩:=hsub
    obtain ⟨L,hL⟩:=hb
    have h:b=fun i↦a (f i):=by
      ext n
      exact hf _
    subst b
    refine ⟨f,hmono,L,?_⟩
    constructor
    . apply hclose
      intro ε hε
      specialize hL ε hε
      obtain ⟨N,hN,hclose⟩:=hL
      simp at hN
      lift N to ℕ using hN
      specialize hclose N (by simp)
      simp [dist] at hclose
      use a (f N)
      simp [haX]
      rw [abs_sub_comm]
      exact hclose
    rw [tendsto_iff_Tendsto] at hL
    exact hL
  intro h
  constructor
  . rw [isClosed_def']
    intro x hx
    contrapose! h
    let a:ℕ→ℝ:=fun n↦(hx (1/(n+1)) (by positivity)).choose
    have ha:(a:Sequence).TendsTo x:=by
      intro ε hε
      obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
      refine ⟨N,by simp,?_⟩
      intro n hn
      simp at hn
      lift n to ℕ using by omega
      simp [hn,dist]
      rw [abs_sub_comm]
      apply (hx (1/(n+1)) (by positivity)).choose_spec.2.trans
      field_simp at hN ⊢
      apply hN.le.trans
      field_simp
      apply (show (N:ℝ)≤n by exact_mod_cast hn).trans
      simp
    use a
    constructor
    . intro n
      exact (hx (1/(n+1)) (by positivity)).choose_spec.1
    intro f hf L hL htends
    rw [←tendsto_iff_Tendsto] at htends
    rw [convergent_iff_subseq] at ha
    specialize ha (fun n↦a (f n)) (by refine ⟨f,hf,?_⟩; simp)
    apply tendsTo_unique (a:=fun n↦a (f n)) (show x≠L by
      intro heq
      subst x
      exact h hL
    )
    tauto
  rw [isBounded_def]
  contrapose! h
  replace h:∀M>0,∃x∈X,|x| >M:=by
    intro M hM
    specialize h M hM
    contrapose! h
    intro x hx
    simp
    specialize h x hx
    rw [abs_le] at h
    exact h
  let a:ℕ→ℝ:=fun n↦
    (h (n+1) (by positivity)).choose
  use a
  constructor
  . intro n
    exact (h _ (by positivity)).choose_spec.1
  intro f hf L hL htends
  rw [Metric.tendsto_atTop] at htends
  specialize htends 1 (by simp)
  obtain ⟨N,hN⟩:=htends
  obtain ⟨M,hM⟩:=exists_nat_gt |L|
  specialize hN (max N M) (by simp)
  simp [dist] at hN
  have hA:|a (f (max N M))| >(f (max N M) +1):=(h _ (by positivity)).choose_spec.2
  set A:=a (f (max N M))
  have:M≤f (max N M):=by
    apply (show M≤max N M by simp).trans
    exact strictMono_ge_n hf _
  replace this:(M:ℝ)≤f (max N M):=mod_cast this
  replace this:=lt_of_lt_of_le hM this
  grind

/-- Exercise 9.1.3 -/
example : ∃ (X Y:Set ℝ), closure (X ∩ Y) ≠ closure X ∩ closure Y := by
  refine ⟨Set.Iio 0,Set.Ioi 0,?_⟩
  rw [
    show Set.Iio (0:ℝ)∩Set.Ioi 0=∅ by grind,
    closure_of_Iio,
    closure_of_Ioi,
    show Set.Iic (0:ℝ)∩Set.Ici 0={0} by grind,
  ]
  simp

/-- Exercise 9.1.5 -/
example (X:Set ℝ) : IsClosed (closure X) := by
  rw [isClosed_def']
  intro x hx
  rw [closure_def']
  contrapose! hx
  simp at hx ⊢
  obtain ⟨ε,hε,hx⟩:=hx
  refine ⟨ε/2,(by simp [hε]),?_⟩
  intro y hy
  rw [closure_def'] at hy
  specialize hy (ε/2) (by simp [hε])
  obtain ⟨z,hz,hy⟩:=hy
  rw [abs_sub_comm] at hy
  specialize hx z hz
  have:=abs_sub_abs_le_abs_add (x-z) (z-y)
  simp at this
  linarith

/-- Exercise 9.1.6 -/
example {X Y:Set ℝ} (hY: IsClosed Y) (hXY: X ⊆ Y) : closure X ⊆ Y := by
  rw [isClosed_def'] at hY
  intro x hx
  apply hY
  intro ε hε
  rw [closure_def'] at hx
  specialize hx ε hε
  obtain ⟨y,hy,hx⟩:=hx
  refine ⟨y,hXY hy,hx⟩

/-- Exercise 9.1.7 -/
example {n:ℕ} (X: Fin n → Set ℝ) (hX: ∀ i, IsClosed (X i)) :
  IsClosed (⋃ i, X i) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    specialize ih (fun i↦X i.castSucc) (by
      intro i
      simp
      exact hX _
    )
    specialize hX (Fin.last n)
    rw [isClosed_def] at ih hX
    rw [
      isClosed_def,
      (show ⋃ i:Fin (n+1),X i=(⋃ i:Fin n,X i.castSucc)∪X (Fin.last n) by
        ext x
        simp
        constructor
        . intro h
          obtain ⟨i,hi⟩:=h
          by_cases h:i<n
          . left
            use ⟨i,h⟩
            simp [hi]
          right
          grind
        intro h
        rcases h with h|h
        . obtain ⟨i,hi⟩:=h
          use i.castSucc
        use Fin.last n),
      closure_union,
      ih,
      hX,
    ]

/-- Exercise 9.1.8 -/
example {I:Type} (X: I → Set ℝ) (hX: ∀ i, IsClosed (X i)) :
  IsClosed (⋂ i, X i) := by
  rw [isClosed_def']
  intro x hx
  simp
  intro i
  specialize hX i
  rw [isClosed_def'] at hX
  apply hX
  contrapose! hx
  simp at hx ⊢
  obtain ⟨ε,hε,hx⟩:=hx
  refine ⟨ε,hε,?_⟩
  intro y hy
  exact hx y (hy i)

/-- Exercise 9.1.9 (i) -/
theorem adherent_dicho {X:Set ℝ} {x:ℝ} (hx: AdherentPt x X) : LimitPt x X ∨ IsolatedPt x X := by
  simp [LimitPt,IsolatedPt]
  contrapose! hx
  simp at hx ⊢
  obtain ⟨hl,hr⟩:=hx
  obtain ⟨ε,hε,hl⟩:=hl
  refine ⟨ε,hε,?_⟩
  intro y hy
  by_cases h:y=x
  . subst y
    specialize hr hy (ε/2) (by simp [hε])
    obtain ⟨z,hzX,hzx,hr⟩:=hr
    specialize hl z hzX hzx
    linarith
  exact hl y hy h

/-- Exercise 9.1.9 (ii) -/
example {X:Set ℝ} {x:ℝ} : ¬ (LimitPt x X ∧ IsolatedPt x X) := by
  intro h
  simp [LimitPt,IsolatedPt] at h
  obtain ⟨hl,hxX,ε,hε,hr⟩:=h
  specialize hl ε hε
  obtain ⟨y,hy,hl⟩:=hl
  simp at hy
  specialize hr y hy.1 hy.2
  linarith

/-- Exercise 9.1.10 -/
example {X:Set ℝ} (hX: X ≠ ∅) : Bornology.IsBounded X ↔
  sSup ((fun x:ℝ ↦ (x:EReal)) '' X) < ⊤ ∧
  sInf ((fun x:ℝ ↦ (x:EReal)) '' X) > ⊥ := by
  rw [←Set.nonempty_iff_ne_empty] at hX
  constructor
  . intro h
    rw [isBounded_def] at h
    obtain ⟨M,hM,hbound⟩:=h
    constructor
    . by_contra! h
      replace h:=top_le_iff.mp h
      rw [sSup_eq_top] at h
      specialize h M (EReal.coe_lt_top _)
      obtain ⟨x,hx,hMx⟩:=h
      simp at hx
      obtain ⟨y,hyX,hyx⟩:=hx
      subst x
      simp at hMx
      have:=hbound hyX
      simp at this
      linarith
    by_contra! h
    replace h:=le_bot_iff.mp h
    rw [sInf_eq_bot] at h
    specialize h (-M) (EReal.bot_lt_coe _)
    obtain ⟨x,hx,hMx⟩:=h
    simp at hx
    obtain ⟨y,hyX,hyx⟩:=hx
    subst x
    simp [←EReal.coe_neg] at hMx
    have:=hbound hyX
    simp at this
    linarith
  intro ⟨hsup,hinf⟩
  cases hR:sSup ((fun x:ℝ ↦ (x:EReal)) '' X) with
  | top=>
    simp [hR] at hsup
  | bot=>
    rw [sSup_eq_bot] at hR
    specialize hR hX.some (by simp [hX.some_mem])
    simp at hR
  | coe R=>
    cases hL:sInf ((fun x:ℝ ↦ (x:EReal)) '' X) with
    | bot=>
      simp [hL] at hinf
    | top=>
      replace hL:=sInf_eq_top.mp hL
      specialize hL hX.some (by simp [hX.some_mem])
      exact EReal.coe_ne_top _ hL |>.elim
    | coe L=>
      rw [isBounded_def]
      use 1+max |L| |R|
      constructor
      . grind
      intro x hx
      simp
      replace hR:(x:EReal)≤R:=by
        rw [←hR]
        exact le_sSup (by simp [hx])
      replace hL:(x:EReal)≥L:=by
        rw [←hL]
        exact sInf_le (by simp [hx])
      simp at hR hL
      grind

/-- Exercise 9.1.11 -/
example {X:Set ℝ} (hX: Bornology.IsBounded X) : Bornology.IsBounded (closure X) := by
  rw [isBounded_def] at hX ⊢
  obtain ⟨M,hM,hbound⟩:=hX
  refine ⟨M,hM,?_⟩
  intro x hx
  rw [closure_def'] at hx
  by_contra! h
  simp at h
  by_cases hMx:-M≤x
  . replace hMx:=h hMx
    specialize hx ((x-M)/2) (by simp [hMx])
    obtain ⟨y,hy,hx⟩:=hx
    replace hy:=hbound hy
    simp at hy
    rw [abs_of_nonneg (by simp; order)] at hx
    linarith
  simp at hMx
  specialize hx ((-M-x)/2) (by simp [hMx])
  obtain ⟨y,hy,hx⟩:=hx
  replace hy:=hbound hy
  simp at hy
  rw [abs_of_nonpos (by simp; order)] at hx
  linarith

/-- Exercise 9.1.12.  As a followup: prove or disprove this exercise with {lean}`[Fintype I]` removed. -/
example {I:Type} [Fintype I] (X: I → Set ℝ) (hX: ∀ i, Bornology.IsBounded (X i)) :
  Bornology.IsBounded (⋃ i, X i) := by
  replace hX:∀i,∃M>0,X i⊆Set.Icc (-M) M:=by
    intro i
    specialize hX i
    rw [isBounded_def] at hX
    exact hX
  rw [isBounded_def]
  by_cases hI:Nonempty I
  . let Y:=Finset.image (fun i:I↦(hX i).choose) (.univ)
    use Y.max' (by simp [Y])
    constructor
    . let i:=hI.some
      specialize hX i
      have:=Finset.le_max' Y hX.choose (by simp [Y])
      apply lt_of_lt_of_le _ this
      exact hX.choose_spec.1
    intro x hx
    simp at hx
    obtain ⟨i,hi⟩:=hx
    simp
    specialize hX i
    have:=Finset.le_max' Y hX.choose (by simp [Y])
    obtain ⟨hM,hbound⟩:=hX.choose_spec
    set M:=hX.choose
    replace hbound:=hbound hi
    simp at hbound
    split_ands <;> try linarith
  simp at hI
  simp
  use 1
  simp

example: ∃ I:Type, ∃ X: I → Set ℝ, (∀ i, Bornology.IsBounded (X i))∧
  ¬Bornology.IsBounded (⋃ i, X i) := by
  refine ⟨ℕ,fun n↦{(n:ℝ)},?_⟩
  constructor
  . intro n
    rw [isBounded_def]
    use n+1
    split_ands <;> try simp; linarith
  intro h
  rw [isBounded_def] at h
  obtain ⟨M,hM,hbound⟩:=h
  obtain ⟨n,hn⟩:=exists_nat_gt M
  have:↑n∈⋃ i,(fun n:ℕ↦({(n:ℝ)}:Set ℝ)) i:=by simp
  replace this:=hbound this
  simp at this
  linarith

/-- Exercise 9.1.14 -/
example (I: Finset ℝ) : IsClosed (I:Set ℝ) ∧ Bornology.IsBounded (I:Set ℝ) := by
  constructor
  . rw [isClosed_def']
    intro x hx
    by_contra! h
    replace hx{ε:ℝ} (hε:ε>0):∃y:I,|x-y|≤ε∧x≠y:=by
      specialize hx ε hε
      obtain ⟨y,hy,hx⟩:=hx
      refine ⟨⟨y,hy⟩,?_⟩
      simp [hx]
      contrapose! h
      subst x
      exact hy
    have hmem{ε:ℝ} (hε:ε>0):(hx hε).choose∈{y:I|x≠y}:=(hx hε).choose_spec.2
    let f:ℕ→{y:I|x≠y}:=Nat.rec
      ⟨hx (show 1>0 by simp) |>.choose,hmem (show 1>0 by simp)⟩
      (fun n prev=>
        ⟨hx (ε:=|x-prev|/2) (by simp [sub_eq_zero]; exact prev.2) |>.choose,hmem (by simp [sub_eq_zero]; exact prev.2)⟩)
    have hfsucc(n:ℕ):f (n+1)=⟨hx (ε:=|x-(f n).1|/2) (by simp [sub_eq_zero]; exact (f n).2) |>.choose,hmem (by simp [sub_eq_zero]; exact (f n).2)⟩:=rfl
    have hmono(n:ℕ):|x-f (n+1)|< |x-(f n).1|:=by
      rw [hfsucc]
      have:=hx (ε:=|x-(f n).1|/2) (by simp [sub_eq_zero]; exact (f n).2) |>.choose_spec
      apply lt_of_le_of_lt this.1
      simp [sub_eq_zero]
      exact (f n).2
    have hind{i j:ℕ} (hij:i<j):|x-(f j).1|< |x-(f i).1|:=by
      have hind{n:ℕ} (hn:0<n):|x-(f (i+n)).1|< |x-(f i).1|:=by
        induction n with
        | zero=>simp at hn
        | succ n ih=>
          rw [←add_assoc]
          by_cases hn:0<n
          . specialize ih hn
            apply lt_trans _ ih
            exact hmono _
          simp at hn
          subst n
          simp
          exact hmono _
      specialize hind (show 0<j-i by simp [hij])
      simp [hij.le] at hind
      exact hind
    have f':ℕ↪I:=⟨fun n↦(f n).1,by
      intro i j hij
      simp at hij
      rcases lt_trichotomy i j with h|h|h
      . specialize hind h
        simp [hij] at hind
      . exact h
      specialize hind h
      simp [hij] at hind
    ⟩
    let I':=(Finset.range (I.card+1)).map f'
    have hI':I'.card=I.card+1:=by simp [I']
    have:=Finset.card_le_univ I'
    simp [hI'] at this
  rw [isBounded_def]
  by_contra! h
  replace h{M:ℝ} (hM:M>0):∃y:I,|y.1| >|M|:=by
    specialize h M hM
    contrapose! h
    intro x hx
    specialize h ⟨x,hx⟩
    simp
    grind
  let f:ℕ→{y:I| |y.1| >0}:=Nat.rec
    ⟨h (show 1>0 by simp) |>.choose,by
      simp only [Set.mem_setOf]
      apply lt_trans _ (h (show 1>0 by simp)).choose_spec
      simp
    ⟩
    (fun n prev↦
      ⟨h (prev.2) |>.choose,by
        simp only [Set.mem_setOf]
        have:=(h (prev.2)).choose_spec
        simp only [abs_abs] at this ⊢
        exact lt_trans prev.2 this
      ⟩
    )
  have hfsucc(n:ℕ):f (n+1)=
      ⟨h ((f n).2) |>.choose,by
        simp only [Set.mem_setOf]
        have:=(h ((f n).2)).choose_spec
        simp only [abs_abs] at this ⊢
        exact lt_trans (f n).2 this
      ⟩:=rfl
  have hmono(n:ℕ):|(f (n+1)).1.1| >|(f n).1.1|:=by
    rw [hfsucc]
    have:=h ((f n).2) |>.choose_spec
    simp only [abs_abs] at this ⊢
    exact this
  have hind{i j:ℕ} (hij:i<j):|(f i).1.1|< |(f j).1.1|:=by
    have hind{n:ℕ} (hn:0<n):|(f i).1.1|< |(f (i+n)).1.1|:=by
      induction n with
      | zero=>simp at hn
      | succ n ih=>
        rw [←add_assoc]
        by_cases hn:0<n
        . specialize ih hn
          apply lt_trans ih
          exact hmono _
        simp at hn
        subst n
        simp
        exact hmono _
    specialize hind (show 0<j-i by simp [hij])
    simp [hij.le] at hind
    exact hind
  have f':ℕ↪I:=⟨fun n↦(f n).1,by
    intro i j hij
    simp at hij
    rcases lt_trichotomy i j with h|h|h
    . specialize hind h
      simp [hij] at hind
    . exact h
    specialize hind h
    simp [hij] at hind
  ⟩
  let I':=(Finset.range (I.card+1)).map f'
  have hI':I'.card=I.card+1:=by simp [I']
  have:=Finset.card_le_univ I'
  simp [hI'] at this

/-- Exercise 9.1.15 -/
example {E:Set ℝ} (hE: Bornology.IsBounded E) (hnon: E.Nonempty): AdherentPt (sSup E) E ∧ AdherentPt (sSup E) Eᶜ := by
  rw [isBounded_def] at hE
  obtain ⟨M,hM,hbound⟩:=hE
  constructor
  . intro ε hε
    by_contra! h
    have:=csSup_le hnon (a:=sSup E-ε) (by
      intro b hb
      specialize h b hb
      rw [lt_abs] at h
      rcases h with h|h
      . linarith
      simp at h
      have:=le_csSup (s:=E) (by
        use M
        intro a ha
        replace ha:=hbound ha
        simp at ha
        tauto
      ) hb
      linarith
    )
    linarith
  intro ε hε
  by_contra! h
  simp at h
  specialize h (sSup E+ε) (by
    intro h
    have:=le_csSup (s:=E) (by
      use M
      intro a ha
      replace ha:=hbound ha
      simp at ha
      tauto
    ) h
    linarith
  )
  simp [abs_of_nonneg hε.le] at h

end Chapter9
