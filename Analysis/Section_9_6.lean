import Mathlib.Tactic
import Mathlib.Data.Real.Sign
import Analysis.Section_9_3
import Analysis.Section_9_4
import Analysis.Section_6_6

/-!
# Analysis I, Section 9.6: The maximum principle

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Continuous functions on closed and bounded intervals are bounded.
- Continuous functions on closed and bounded intervals attain their maximum and minimum.
-/

namespace Chapter9

/-- Definition 9.6.1 -/
abbrev BddAboveOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, f x ≤ M

abbrev BddBelowOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, -M ≤ f x

abbrev BddOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, |f x| ≤ M

/-- Remark 9.6.2 -/
theorem BddOn.iff (f:ℝ → ℝ) (X:Set ℝ) : BddOn f X ↔ BddAboveOn f X ∧ BddBelowOn f X := by
  constructor
  . intro h
    obtain ⟨M,hM⟩:=h
    constructor
    . refine ⟨M,?_⟩
      grind
    refine ⟨M,?_⟩
    grind
  intro ⟨hr,hl⟩
  obtain ⟨N,hN⟩:=hr
  obtain ⟨M,hM⟩:=hl
  use max N M
  grind

theorem BddOn.iff' (f:ℝ → ℝ) (X:Set ℝ) :  BddOn f X ↔ Bornology.IsBounded (f '' X) := by
  rw [isBounded_def]
  constructor
  . intro h
    obtain ⟨M,hM⟩:=h
    refine ⟨|M|+1,by have:=abs_nonneg M; linarith,?_⟩
    grind
  intro h
  obtain ⟨M,hM,h⟩:=h
  use M
  intro x hx
  have:f x∈f '' X:=by simp; use x
  replace h:=h this
  grind

theorem BddOn.of_bounded {f :ℝ → ℝ} {X: Set ℝ} {M:ℝ} (h: ∀ x ∈ X, |f x| ≤ M) : BddOn f X := by use M

example : Continuous (fun x:ℝ ↦ x) := by exact continuous_id

example : ¬ BddOn (fun x:ℝ ↦ x) .univ  := by
  intro h
  obtain ⟨M,hM⟩:=h
  specialize hM (|M|+1) (by simp)
  simp at hM
  grind

example : BddOn (fun x:ℝ ↦ x) (.Icc 1 2) := by
  use 2
  intro x hx
  simp at hx
  simp
  grind

example : ContinuousOn (fun x:ℝ ↦ 1/x) (.Ioo 0 1) := by
  intro x hx
  exact ContinuousWithinAt.div (continuousWithinAt_const) (continuousWithinAt_id) (by
    simp at hx
    simp
    linarith
  )

example : ¬ BddOn (fun x:ℝ ↦ 1/x) (.Ioo 0 1) := by
  intro h
  obtain ⟨M,hM⟩:=h
  have:=abs_nonneg M
  specialize hM (min (1/2) (1/(|M|+1))) (by simp; grind)
  simp only [abs_le] at hM
  obtain ⟨_,hM⟩:=hM
  rw [←not_lt] at hM
  apply hM
  apply lt_of_lt_of_le (show M<1/(1/(|M|+1)) by simp; grind)
  set M':=1/(|M|+1)
  have hM':0<M':=by grind
  field_simp
  simp

theorem why_7_6_3 {n: ℕ → ℕ} (hn: StrictMono n) (j:ℕ) : n j ≥ j := by exact Chapter6.Sequence.strictMono_ge_n hn _

/-- Lemma 9.6.3 -/
theorem BddOn.of_continuous_on_compact {a b:ℝ} (_h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b) ) :
  BddOn f (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  by_contra! hunbound; simp at hunbound
  set x := fun (n:ℕ) ↦ (hunbound n).choose
  have hx (n:ℕ) : a ≤ x n ∧ x n ≤ b ∧ n < |f (x n)| := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hunbound n).choose_spec; exact ⟨h1, h2, h3⟩
  set X := Set.Icc a b
  observe hXclosed : IsClosed X
  observe hXbounded : Bornology.IsBounded X
  have haX (n:ℕ): x n ∈ X := by simp [X]; specialize hx n; grind
  have ⟨ n, hn, ⟨ L, hLX, hconv ⟩ ⟩ := ((Heine_Borel X).mp ⟨ hXclosed, hXbounded ⟩) x haX
  have why (j:ℕ) : n j ≥ j := why_7_6_3 hn j
  replace hf := hf.continuousWithinAt hLX
  rw [ContinuousWithinAt.iff] at hf
  replace hf := hf.comp (fun j ↦ haX (n j)) hconv
  apply Metric.isBounded_range_of_tendsto at hf
  rw [isBounded_def] at hf; choose M hpos hM using hf
  choose j hj using exists_nat_gt M
  replace hx := (hx (n j)).2.2
  replace hM : f (x (n j)) ∈ Set.Icc (-M) M := by grind
  simp [←abs_le] at hM
  have : n j ≥ (j:ℝ) := by simp [why j]
  linarith

/- Definition 9.6.5.  Use the Mathlib `IsMaxOn` type. -/
#check isMaxOn_iff
#check isMinOn_iff

/-- Remark 9.6.6 -/
theorem BddAboveOn.isMaxOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (h: IsMaxOn f X x₀): BddAboveOn f X := by
  use f x₀
  solve_by_elim

theorem BddBelowOn.isMinOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (h: IsMinOn f X x₀): BddBelowOn f X := by
  use -f x₀
  simp
  solve_by_elim

/-- Proposition 9.6.7 (Maximum principle) -/
theorem IsMaxOn.of_continuous_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- This proof is written to follow the structure of the original text.
  choose M hM using BddOn.of_continuous_on_compact h hf
  set E := f '' (.Icc a b)
  have hE : E ⊆ .Icc (-M) M := by rintro _ ⟨ x, hx, rfl ⟩; simp [hM x hx, ←abs_le]
  have hnon : E ≠ ∅ := by simp [E]; contrapose! h; grind [Set.Icc_eq_empty_iff]
  set m := sSup E
  have claim1 {y:ℝ} (hy: y ∈ E) : y ≤ m := le_csSup (BddAbove.mono hE bddAbove_Icc) hy
  suffices h : ∃ xmax, xmax ∈ Set.Icc a b ∧ f xmax = m
  . obtain ⟨xmax,hxmax,hfxmax⟩:=h
    refine ⟨xmax,hxmax,?_⟩
    intro x hx
    simp
    rw [hfxmax]
    exact claim1 (y:=f x) (by simp only [E]; use x)
  have claim2 (n:ℕ) : ∃ x ∈ Set.Icc a b, m - 1/(n+1:ℝ) < f x := by
    have : 1/(n+1:ℝ) > 0 := by positivity
    replace : m - 1/(n+1:ℝ) < sSup E := by linarith
    rw [←Set.nonempty_iff_ne_empty] at hnon
    apply exists_lt_of_lt_csSup hnon at this
    grind
  set x : ℕ → ℝ := fun n ↦ (claim2 n).choose
  have hx (n:ℕ) : x n ∈ Set.Icc a b := (claim2 n).choose_spec.1
  have hfx (n:ℕ) : m - 1/(n+1:ℝ) < f (x n) := (claim2 n).choose_spec.2
  observe hclosed : IsClosed (.Icc a b)
  observe hbounded : Bornology.IsBounded (.Icc a b)
  have ⟨ n, hn, ⟨ xmax, hmax, hconv⟩ ⟩ := (Heine_Borel (.Icc a b)).mp ⟨hclosed, hbounded⟩ x hx
  use xmax, hmax
  have hn_lower (j:ℕ) : n j ≥ j := why_7_6_3 hn j
  have hconv' : Filter.atTop.Tendsto (fun j ↦ f (x (n j))) (nhds (f xmax)) :=
    hconv.comp_of_continuous (hf.continuousWithinAt hmax) (fun j ↦ hx (n j))
  have hlower (j:ℕ) : m - 1/(j+1:ℝ) < f (x (n j)) := by
    apply lt_of_le_of_lt _ (hfx (n j)); gcongr; grind
  have hupper (j:ℕ) : f (x (n j)) ≤ m := by apply claim1; simp [Set.mem_image, E]; use x (n j), hx (n j)
  have hconvm : Filter.atTop.Tendsto (fun j ↦ f (x (n j))) (nhds m) := by
    apply Filter.Tendsto.squeeze (g := fun j ↦ m - 1/(j+1:ℝ)) (h := fun _ ↦ m) (f := fun j ↦ f (x (n j)))
    . convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub m (c:=0); simp
    . exact tendsto_const_nhds
    . intro _; grind
    exact hupper
  exact tendsto_nhds_unique hconv' hconvm






theorem IsMinOn.of_continuous_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) :
  ∃ xmin ∈ Set.Icc a b, IsMinOn f (.Icc a b) xmin := by
  have:=IsMaxOn.of_continuous_on_compact h (f:=-f) (by
    intro x hx
    specialize hf x hx
    exact hf.neg
  )
  obtain ⟨xmax,hmem,hmax⟩:=this
  refine ⟨xmax,hmem,?_⟩
  intro x hx
  simp
  rw [isMaxOn_iff] at hmax
  specialize hmax x hx
  simp at hmax
  exact hmax

example : IsMaxOn (fun x ↦ x^2) (.Icc (-2) 2) 2 := by
  intro x hx
  simp
  simp at hx
  nlinarith

example : IsMaxOn (fun x ↦ x^2) (.Icc (-2) 2) (-2) := by
  intro x hx
  simp
  simp at hx
  nlinarith

theorem sSup.of_isMaxOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (hx₀: x₀ ∈ X) (h: IsMaxOn f X x₀) :
  sSup (f '' X) = f x₀ := by
  apply IsGreatest.csSup_eq
  simp [IsGreatest, mem_upperBounds]
  refine ⟨ ⟨x₀, hx₀, rfl ⟩, h ⟩

theorem sInf.of_isMinOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (hx₀: x₀ ∈ X) (h: IsMinOn f X x₀) :
  sInf (f '' X) = f x₀ := by
  apply IsLeast.csInf_eq
  simp [IsLeast, mem_lowerBounds]
  refine ⟨ ⟨x₀, hx₀, rfl ⟩, h ⟩

theorem sSup.of_continuous_on_compact {a b:ℝ} (h:a < b) (f:ℝ → ℝ) (hf: ContinuousOn f (.Icc a b)) : ∃ xmax ∈ Set.Icc a b, sSup (f '' .Icc a b) = f xmax := by
  choose x hx h' using IsMaxOn.of_continuous_on_compact h hf
  grind [sSup.of_isMaxOn]

theorem sInf.of_continuous_on_compact {a b:ℝ} (h:a < b) (f:ℝ → ℝ) (hf: ContinuousOn f (.Icc a b)) : ∃ xmin ∈ Set.Icc a b, sInf (f '' .Icc a b) = f xmin := by
  choose x hx h' using IsMinOn.of_continuous_on_compact h hf
  grind [sInf.of_isMinOn]

/-- Exercise 9.6.1 a) -/
lemma ex_9_6_1_a : ∃ f: ℝ → ℝ, ContinuousOn f (.Ioo 1 2) ∧ BddOn f (.Ioo 1 2) ∧
  (∃ x₀ ∈ Set.Ioo 1 2, IsMinOn f (.Ioo 1 2) x₀) ∧
  ¬ ∃ x₀ ∈ Set.Ioo 1 2, IsMaxOn f (.Ioo 1 2) x₀
  := by
  use fun x↦x*x-3*x+2
  split_ands
  . intro x hx
    apply ContinuousWithinAt.add _ _ _ (continuousWithinAt_const)
    apply ContinuousWithinAt.sub _ _ _ (continuousWithinAt_const.mul continuousWithinAt_id)
    exact (continuousWithinAt_id).mul (continuousWithinAt_id)
  . use 2
    intro x hx
    simp at hx
    simp [abs_le]
    constructor
    . have:(3-x)*x≤4:=by
        have:3-x≤2:=by linarith
        nlinarith
      linarith
    nlinarith
  . refine ⟨3/2,by simp; norm_num,?_⟩
    intro x hx
    simp at hx
    simp
    suffices h:(3-x)*x≤(3/2)*(3/2) by linarith
    by_cases h:3/2≤x
    . let y:=x-3/2
      rw [show (3-x)=3/2-y by ring,show x=3/2+y by simp [y]]
      ring_nf
      have:=pow_two_nonneg y
      linarith
    simp at h
    let y:=3/2-x
    rw [show (3-x)=3/2+y by ring,show x=3/2-y by simp [y]]
    ring_nf
    have:=pow_two_nonneg y
    linarith
  intro h
  obtain ⟨x₀,hx₀,hmax⟩:=h
  simp at hx₀
  rw [isMaxOn_iff] at hmax
  by_cases h:3/2≤x₀
  . obtain ⟨x,hx⟩:=exists_rat_btwn hx₀.2
    set x':=(x:ℝ)
    specialize hmax x' (by simp [hx]; linarith)
    rw [←not_lt] at hmax
    apply hmax
    simp
    suffices h:(3-x₀)*x₀>(3-x')*x' by linarith
    let y:=x'-x₀
    have hy:0<y:=by simp [y,hx]
    rw [show (3-x')=(3-x₀)-y by ring,show x'=(x₀+y) by simp [y]]
    rw [
      show (3-x₀-y)*(x₀+y)=(3-2*x₀)*y-y*y+(3-x₀)*x₀ by ring,
    ]
    simp
    field_simp
    simp [y]
    linarith
  obtain ⟨x,hx⟩:=exists_rat_btwn hx₀.1
  set x':=(x:ℝ)
  specialize hmax x' (by simp [hx]; linarith)
  rw [←not_lt] at hmax
  apply hmax
  simp
  suffices h:(3-x₀)*x₀>(3-x')*x' by linarith
  let y:=x₀-x'
  have hy:0<y:=by simp [y,hx]
  rw [show (3-x₀)=(3-x')-y by ring,show x₀=(x'+y) by simp [y]]
  rw [
    show (3-x'-y)*(x'+y)=(3-2*x')*y-y*y+(3-x')*x' by ring,
  ]
  simp
  field_simp
  simp [y]
  linarith

/-- Exercise 9.6.1 b) -/
example : ∃ f: ℝ → ℝ, ContinuousOn f (.Ici 0) ∧ BddOn f (.Ici 0) ∧
  (∃ x₀ ∈ Set.Ici 0, IsMaxOn f (.Ici 0) x₀) ∧
  ¬ ∃ x₀ ∈ Set.Ici 0, IsMinOn f (.Ici 0) x₀
  := by
  use fun x↦if x<1 then 1 else 1/x
  have hbdd{x:ℝ} (hx:0≤x):|if x<1 then 1 else x⁻¹|≤1:=by
    by_cases h:x<1
    . simp [h]
    simp [h,abs_of_nonneg hx]
    rw [le_iff_eq_or_lt] at hx
    rcases hx with hx|hx
    . symm at hx
      subst x
      simp
    field_simp
    order
  split_ands
  . intro x hx
    rw [ContinuousWithinAt.iff]
    by_cases h:x<1
    . simp [h]
      intro ε hε
      refine ⟨(1-x)/2,by simp [h],?_⟩
      intro x' hx'
      simp at hx'
      simp [show x'<1 by linarith,hε]
    simp [h]
    simp at h
    have hinv:=continuousWithinAt_const (b:=1).div (continuousWithinAt_id (s:=.Ioi 0) (x:=x)) (by simp; linarith)
    rw [ContinuousWithinAt.iff] at hinv
    intro ε hε
    specialize hinv ε hε
    obtain ⟨δ,hδ,hinv⟩:=hinv
    refine ⟨min x δ,by simp [hδ]; linarith,?_⟩
    intro x' hx'
    simp at hx'
    simp
    by_cases h':x'<1
    . specialize hinv 1 (by grind)
      simp [h'] at hinv ⊢
      exact hinv
    specialize hinv x' (by grind)
    simp [h'] at hinv ⊢
    exact hinv
  . use 1
    intro x hx
    simp at hx
    simp
    exact hbdd hx
  . use 0
    simp
    intro x hx
    simp at hx
    simp
    specialize hbdd hx
    rw [abs_le] at hbdd
    tauto
  intro h
  obtain ⟨x₀,hx₀,hmin⟩:=h
  rw [isMinOn_iff] at hmin
  by_cases h:x₀<1
  . specialize hmin 2 (by simp)
    simp [h] at hmin
    norm_num at hmin
  specialize hmin (2*x₀) (by simp; linarith)
  simp [h,show ¬(2*x₀)<1 by linarith] at hmin
  simp at h
  field_simp at hmin
  simp at hmin

/-- Exercise 9.6.1 c) -/
example : ∃ f: ℝ → ℝ, BddOn f (.Icc (-1) 1) ∧
  (¬ ∃ x₀ ∈ Set.Icc (-1) 1, IsMinOn f (.Icc (-1) 1) x₀) ∧
  (¬ ∃ x₀ ∈ Set.Icc (-1) 1, IsMaxOn f (.Icc (-1) 1) x₀)
  := by
  use fun x↦if x<0 then -x-1 else if x=0 then 0 else -x+1
  split_ands
  . use 1
    intro x hx
    grind
  . intro h
    obtain ⟨x₀,hx₀,hmin⟩:=h
    rw [isMinOn_iff] at hmin
    by_cases h:0≤x₀
    . specialize hmin (-1/2) (by simp; norm_num)
      grind
    simp at h
    specialize hmin (x₀/2) (by grind)
    grind
  intro h
  obtain ⟨x₀,hx₀,hmax⟩:=h
  rw [isMaxOn_iff] at hmax
  by_cases h:x₀≤0
  . specialize hmax (1/2) (by grind)
    grind
  simp at h
  specialize hmax (x₀/2) (by grind)
  grind

/-- Exercise 9.6.1 d) -/
example : ∃ f: ℝ → ℝ, ¬ BddAboveOn f (.Icc (-1) 1) ∧ ¬ BddBelowOn f (.Icc (-1) 1) := by
  use fun x↦1/x
  constructor
  . intro h
    obtain ⟨M,hM⟩:=h
    have:=abs_nonneg M
    specialize hM (min 1 (1/(|M|+1))) (by simp; field_simp; linarith)
    simp at hM
    field_simp at hM
    rw [min_def] at hM
    by_cases h:1≤1/(|M|+1)
    . simp only [h] at hM
      simp at hM
      field_simp at h
      grind
    simp only [h] at hM
    simp at hM
    field_simp at hM
    grind
  intro h
  obtain ⟨M,hM⟩:=h
  have:=abs_nonneg M
  specialize hM (max (-1) (-(1/(|M|+1)))) (by simp; field_simp; linarith)
  simp at hM
  field_simp at hM
  rw [max_def] at hM
  by_cases h:-1≤-(1/(|M|+1))
  . simp only [h] at hM
    simp at hM
    field_simp at h
    grind
  simp only [h] at hM
  simp at hM
  simp at h
  field_simp at hM h
  grind

/-- Exercise 9.6.2 -/
theorem BddOn.add (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f + g) X := by
  obtain ⟨N,hN⟩:=hf
  obtain ⟨M,hM⟩:=hg
  use N+M
  intro x hx
  specialize hN x hx
  specialize hM x hx
  simp
  grind

theorem BddOn.sub (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f - g) X := by
  obtain ⟨N,hN⟩:=hf
  obtain ⟨M,hM⟩:=hg
  use N+M
  intro x hx
  specialize hN x hx
  specialize hM x hx
  simp
  grind

theorem BddOn.mul (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f * g) X := by
  obtain ⟨N,hN⟩:=hf
  obtain ⟨M,hM⟩:=hg
  use N*M
  intro x hx
  specialize hN x hx
  specialize hM x hx
  simp
  have:=abs_nonneg (f x)
  have:=abs_nonneg (g x)
  nlinarith

def BddOn.div : Decidable (∀ (f g : ℝ → ℝ) (X : Set ℝ) (_ : ∀ x ∈ X, g x ≠ 0) (_ : BddOn f X)
    (_: BddOn g X), (BddOn (f / g) X)) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`, depending on whether you believe the given statement to be true or false.
  apply isFalse
  intro h
  specialize h (fun x↦1) (id) (.Ioc 0 1) (by grind) (by use 1; simp) (by
    use 1
    grind
  )
  obtain ⟨M,hM⟩:=h
  have:=abs_nonneg M
  specialize hM (min 1 (1/(|M|+1))) (by simp; linarith)
  simp at hM
  field_simp at hM
  rw [abs_of_nonneg (by simp; linarith),min_def] at hM
  by_cases h:1≤1/(|M|+1)
  . simp only [h] at hM
    simp at hM
    field_simp at h
    grind
  simp only [h] at hM
  simp at hM
  field_simp at hM
  grind

end Chapter9
