import Mathlib.Tactic
import Mathlib.Data.Real.Sign
import Analysis.Section_9_1

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 9.3: Limiting values of functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Limits of continuous functions
- Connection with Mathlib's filter convergence concepts
- Limit laws for functions

Technical point: in the text, the functions `f` studied are defined only on subsets `X` of {lean}`ℝ`, and
left undefined elsewhere.  However, in Lean, this then creates some fiddly conversions when trying
to restrict `f` to various subsets of `X` (which, technically, are not precisely subsets of {lean}`ℝ`,
though they can be coerced to such).  To avoid this issue we will deviate from the text by having
our functions defined on all of {lean}`ℝ` (with the understanding that they are assigned "junk" values
outside of the domain `X` of interest).
-/

/-- Definition 9.3.1
Note the books uses ≤ instead of <, but < matches mathlib's definition of neighborhood.
-/
abbrev Real.CloseFn (ε:ℝ) (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) : Prop :=
  ∀ x ∈ X, |f x - L| < ε

/-- Definition 9.3.3 -/
abbrev Real.CloseNear (ε:ℝ) (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) : Prop :=
  ∃ δ > 0, ε.CloseFn (X ∩ .Ioo (x₀-δ) (x₀+δ)) f L

namespace Chapter9

/-- Example 9.3.2
Slight change from the book to accomodate the change to {lean}`Real.CloseFn`
-/
example : (5.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 4 := by
  intro x hx
  simp at hx
  suffices h:x^2∈Set.Icc 1 9 by
    simp only [Set.mem_Icc] at h ⊢
    rw [abs_lt]
    split_ands <;> try linarith
  simp
  constructor
  . rw [le_abs]
    tauto
  nlinarith

/-- Example 9.3.2
Slight change from the book to accomodate the change to {lean}`Real.CloseFn`
-/
example : (0.42:ℝ).CloseFn (.Icc 1.9 2.1) (fun x ↦ x^2) 4 := by
  intro x hx
  simp at hx
  suffices h:x^2∈Set.Icc (1.9*1.9) (2.1*2.1) by
    rw [abs_lt]
    simp at h ⊢
    split_ands <;> try linarith
  simp
  split_ands <;> try nlinarith

/-- Example 9.3.4 -/
example: ¬(0.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 4 := by
  intro h
  specialize h 1 (by simp)
  simp at h
  norm_num at h

/-- Example 9.3.4 -/
example: (0.1:ℝ).CloseNear (.Icc 1 3) (fun x ↦ x^2) 4 2 := by
  refine ⟨0.01,by norm_num,?_⟩
  intro x hx
  simp at hx
  suffices h:x^2∈Set.Icc (1.99*1.99) (2.01*2.01) by
    rw [abs_lt]
    simp at h ⊢
    split_ands <;> try linarith
  simp
  split_ands <;> try nlinarith

/-- Example 9.3.5 -/
example: ¬(0.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 9 := by
  intro h
  specialize h 1 (by simp)
  simp at h
  norm_num at h

/-- Example 9.3.5 -/
example: (0.1:ℝ).CloseNear (.Icc 1 3) (fun x ↦ x^2) 9 3 := by
  refine ⟨0.01,by norm_num,?_⟩
  intro x hx
  simp at hx
  suffices h:x^2∈Set.Icc (2.99*2.99) 9 by
    rw [abs_lt]
    simp at h ⊢
    split_ands <;> try linarith
  simp
  split_ands <;> try nlinarith

/-- Definition 9.3.6 (Convergence of functions at a point). -/
abbrev Convergesto (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) : Prop := ∀ ε > (0:ℝ), ε.CloseNear X f L x₀

/-- Connection with Mathlib filter convergence concepts -/
theorem Convergesto.iff (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) :
  Convergesto X f L x₀ ↔ (nhdsWithin x₀ X).Tendsto f (nhds L) := by
  unfold Convergesto Real.CloseNear Real.CloseFn nhdsWithin
  rw [LinearOrderedAddCommGroup.tendsto_nhds]
  peel with ε hε
  rw [Filter.eventually_inf_principal]
  simp [Filter.Eventually, mem_nhds_iff_exists_Ioo_subset]
  constructor
  . intro ⟨ δ, _, _ ⟩; use x₀-δ, x₀+δ, by grind
    intro _; simp; grind
  intro ⟨ l, u, ⟨ _, _ ⟩, h ⟩
  have h1 : 0 < x₀ - l := by linarith
  have h2 : 0 < u - x₀ := by linarith
  set δ := min (x₀ - l) (u - x₀)
  observe hδ1 : δ ≤ x₀ - l
  observe hδ2 : δ ≤ u - x₀
  use δ, (by positivity); intro x hxX _ _
  specialize h (show x ∈ .Ioo l u by simp; grind)
  simpa [hxX] using h

/-- Example 9.3.8 -/
example: Convergesto (.Icc 1 3) (fun x ↦ x^2) 4 2 := by
  intro ε hε
  use ε/6
  constructor
  . simp [hε]
  intro x hx
  simp at hx
  simp
  rw [
    show x^2-4=x*(x-2)+2*(x-2) by ring,
  ]
  apply lt_of_le_of_lt (abs_add_le _ _)
  simp
  have:|x|≤3:=by rw [abs_le]; split_ands <;> try linarith
  have:|x-2|<ε/6:=by rw [abs_lt]; split_ands <;> try linarith
  have:=abs_nonneg (x-2)
  nlinarith

/-- Proposition 9.3.9 / Exercise 9.3.1 -/
theorem Convergesto.iff_conv {E:Set ℝ} (f: ℝ → ℝ) (L:ℝ) {x₀:ℝ} :
  Convergesto E f L x₀ ↔ ∀ a:ℕ → ℝ, (∀ n:ℕ, a n ∈ E) →
  Filter.atTop.Tendsto a (nhds x₀) →
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds L) := by
  constructor
  . intro h a haE ha
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    specialize h ε hε
    obtain ⟨δ,hδ,h⟩:=h
    specialize ha δ hδ
    obtain ⟨N,hN⟩:=ha
    use N
    intro n hn
    specialize hN n hn
    simp [dist] at hN ⊢
    apply h
    simp [haE]
    rw [abs_lt] at hN
    split_ands <;> try linarith
  intro h ε hε
  contrapose! h
  replace h(δ:ℝ) (hδ:δ>0):=by
    specialize h δ hδ
    simp at h
    exact h
  use fun n↦(h (1/(n+1)) (by positivity)).choose
  split_ands
  . intro n
    exact (h _ (by positivity)).choose_spec.1
  . rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    use N
    intro n hn
    replace hn:(N:ℝ)≤n:=mod_cast hn
    simp only [dist,abs_lt]
    replace h:=(h (1/(n+1)) (by positivity)).choose_spec
    obtain ⟨_,hl,hr,_⟩:=h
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
  simp only [Metric.tendsto_atTop,not_forall]
  refine ⟨ε,hε,?_⟩
  simp only [not_exists]
  intro n
  simp only [not_forall]
  refine ⟨n,by simp,?_⟩
  have:=(h (1/(n+1)) (by positivity)).choose_spec
  simp only [dist,not_lt]
  tauto

theorem Convergesto.comp {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} (hf: Convergesto E f L x₀) {a:ℕ → ℝ}
  (ha: ∀ n:ℕ, a n ∈ E) (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds L) := by
  rw [iff_conv f L] at hf; solve_by_elim

-- Remark 9.3.11 is not quite true in Lean: the hypothesis `AdherentPt x₀ E` is safely removed
-- from most theorems (with the exception of Convergesto.uniq).

/-- Corollary 9.3.13 -/
theorem Convergesto.uniq {E:Set ℝ} {f: ℝ → ℝ} {L L':ℝ} {x₀:ℝ} (h: AdherentPt x₀ E)
  (hf: Convergesto E f L x₀) (hf': Convergesto E f L' x₀) : L = L' := by
  -- This proof is written to follow the structure of the original text.
  let ⟨ a, ha, hconv ⟩ := (limit_of_AdherentPt _ _).mp h
  exact tendsto_nhds_unique (hf.comp ha hconv) (hf'.comp ha hconv)

/-- Proposition 9.3.14 (Limit laws for functions, add) -/
theorem Convergesto.add {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f + g) (L + M) x₀ := by
    -- This proof is written to follow the structure of the original text.
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.add hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, sub) / Exercise 9.3.2 -/
theorem Convergesto.sub {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f - g) (L - M) x₀ := by
  rw [iff_conv] at hf hg ⊢
  intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
  convert hf.sub hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, max) / Exercise 9.3.2 -/
theorem Convergesto.max {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (max f g) (max L M) x₀ := by
  rw [iff_conv] at hf hg ⊢
  intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
  convert hf.max hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, min) / Exercise 9.3.2 -/
theorem Convergesto.min {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (min f g) (min L M) x₀ := by
  rw [iff_conv] at hf hg ⊢
  intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
  convert hf.min hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, smul) / Exercise 9.3.2 -/
theorem Convergesto.smul {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (c:ℝ) :
  Convergesto E (c • f) (c * L) x₀ := by
  rw [iff_conv] at hf ⊢
  intro a ha hconv; specialize hf a ha hconv
  convert hf.const_smul c using 1

/-- Proposition 9.3.14 (Limit laws for functions, mul) / Exercise 9.3.2 -/
theorem Convergesto.mul {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f * g) (L * M) x₀ := by
  rw [iff_conv] at hf hg ⊢
  intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
  convert hf.mul hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, div) / Exercise 9.3.2.  The hypothesis in the book that g is non-vanishing on E can be dropped. -/
theorem Convergesto.div {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ} (hM: M ≠ 0)
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f / g) (L / M) x₀ := by
  rw [iff_conv] at hf hg ⊢
  intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
  convert hf.div hg hM using 1

theorem Convergesto.const (E:Set ℝ) (x₀:ℝ) (c:ℝ)
  : Convergesto E (fun _ ↦ c) c x₀ := by
  rw [iff_conv]
  intro a ha hconv
  simp

theorem Convergesto.id (E:Set ℝ) (x₀:ℝ)
  : Convergesto E (fun x ↦ x) x₀ x₀ := by
  rw [iff_conv]
  intro a ha hconv
  exact hconv

theorem Convergesto.sq (E:Set ℝ) (x₀:ℝ)
  : Convergesto E (fun x ↦ x^2) (x₀^2) x₀ := by
  rw [pow_two,show (fun x↦x^2)=fun x↦x*x by ext; rw [pow_two]]
  exact mul (id _ _) (id _ _)

theorem Convergesto.linear (E:Set ℝ) (x₀:ℝ) (c:ℝ)
  : Convergesto E (fun x ↦ c * x) (c * x₀) x₀ := by
  exact smul (id _ _) _

theorem Convergesto.quadratic (E:Set ℝ) (x₀:ℝ) (c d:ℝ)
  : Convergesto E (fun x ↦ x^2 + c * x + d) (x₀^2 + c * x₀ + d) x₀ := by
  apply add _ (const _ _ _)
  apply add _ (linear _ _ _)
  exact sq _ _

theorem Convergesto.restrict {X Y:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} (hf: Convergesto X f L x₀) (hY: Y ⊆ X) : Convergesto Y f L x₀ := by
  rw [iff_conv] at hf ⊢
  intro a ha hconv
  exact hf a (by intro n; exact hY (ha _)) hconv

theorem Real.sign_def (x:ℝ) : Real.sign x = if x < 0 then -1 else if x > 0 then 1 else 0 := rfl

/-- Example 9.3.16 (a) -/
theorem Convergesto.sign_right : Convergesto (.Ioi 0) Real.sign 1 0 := by
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx
  simp at hx
  simp [Real.sign,hx,show ¬(x<0) by simp [hx.1.le],hε]

/-- Example 9.3.16 (b) -/
theorem Convergesto.sign_left : Convergesto (.Iio 0) Real.sign (-1) 0 := by
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx
  simp at hx
  simp [Real.sign,hx,hε]

/-- Example 9.3.16 (c) -/
theorem Convergesto.sign_all : ¬ ∃ L, Convergesto (.univ) Real.sign L 0 := by
  intro h
  obtain ⟨L,hL⟩:=h
  have:=restrict hL (Y:=.Ioi 0) (by simp)
  replace this:=uniq (by
    rw [←closure_def',closure_of_Ioi]
    simp
  ) this sign_right
  have:=restrict hL (Y:=.Iio 0) (by simp)
  replace this:=uniq (by
    rw [←closure_def',closure_of_Iio]
    simp
  ) this sign_left
  linarith

noncomputable abbrev f_9_3_17 : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0

theorem Convergesto.f_9_3_17_remove : Convergesto (.univ \ {0}) f_9_3_17 0 0 := by
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx
  simp at hx
  simp [f_9_3_17,hx,hε]

theorem Convergesto.f_9_3_17_all : ¬ ∃ L, Convergesto .univ f_9_3_17 L 0 := by
  intro h
  obtain ⟨L,hL⟩:=h
  have:=restrict hL (Y:=.univ\{0}) (by simp)
  replace this:=uniq (by
    intro ε hε
    refine ⟨ε,by simp; linarith,?_⟩
    simp [abs_le,hε.le]
  ) this f_9_3_17_remove
  subst L
  rw [iff_conv] at hL
  specialize hL (fun n↦0) (by intro n; simp) (by simp)
  simp at hL

/-- Proposition 9.3.18 / Exercise 9.3.3 -/
theorem Convergesto.local {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} {δ:ℝ} (hδ: δ > 0) :
  Convergesto E f L x₀ ↔ Convergesto (E ∩ .Ioo (x₀-δ) (x₀+δ)) f L x₀ := by
  constructor
  . intro h
    exact restrict h (by simp)
  intro h
  rw [iff_conv] at h ⊢
  intro a haE ha
  have:=Metric.tendsto_atTop.mp ha
  specialize this δ hδ
  obtain ⟨N,hN⟩:=this
  simp [dist,abs_lt] at hN
  specialize h (fun n↦a (n+N)) (by
    intro n
    simp [haE]
    specialize hN (n+N) (by simp)
    split_ands <;> try linarith
  ) (by
    apply ha.comp
    exact Filter.tendsto_add_atTop_nat _
  )
  exact Filter.tendsto_add_atTop_iff_nat _ |>.mp h

/-- Example 9.3.19.  The point of this example is somewhat blunted by the ability to remove the hypothesis that {lit}`g` is non-zero from the relevant part of Proposition 9.3.14 -/
example : Convergesto .univ (fun x ↦ (x+2)/(x+1)) (4/3:ℝ) 2 := by
  intro ε hε
  --3(x+2)-4(x+1) (2-x)/3(x+1)
  refine ⟨min 1 ε,by simp [hε],?_⟩
  intro x hx
  simp at hx
  replace hx:1<x∧2-ε<x∧x<3∧x<2+ε:=by grind
  simp
  rw [
    show (x+2)/(x+1)-4/3=(2-x)/(3*(x+1)) by
      have:x+1≠0:=by linarith
      field_simp
      ring,
    abs_div,
  ]
  have:|3*(x+1)|≠0:=by simp; linarith
  field_simp
  apply lt_of_lt_of_le (show |2-x|<ε by rw [abs_lt]; split_ands <;> try linarith)
  field_simp
  simp
  have:2< |x+1|:=by rw [lt_abs]; left; linarith
  linarith

/-- Example 9.3.20 -/
example : Convergesto (.univ \ {1}) (fun x ↦ (x^2-1)/(x-1)) 2 1 := by
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro x hx
  simp at hx
  simp
  rw [
    show (x^2-1)/(x-1)=x+1 by
      have:x-1≠0:=by simp [sub_eq_zero,hx]
      field_simp
      ring,
    abs_lt
  ]
  split_ands <;> try linarith

open Classical in
/-- Example 9.3.21 -/
noncomputable abbrev f_9_3_21 : ℝ → ℝ := fun x ↦ if x ∈ (fun q:ℚ ↦ (q:ℝ)) '' .univ then 1 else 0

lemma f_9_3_21_1 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 (1/(n:ℝ))) (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  use 0
  intro n hn
  simp [f_9_3_21,if_pos (show 1/(n:ℝ)∈(fun q:ℚ ↦ (q:ℝ)) '' .univ by use 1/n; simp),hε]

lemma f_9_3_21_2 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 ((Real.sqrt 2)/n:ℝ)) (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  use 1
  intro n hn
  simp [f_9_3_21,if_neg (show ¬((Real.sqrt 2)/(n:ℝ)∈(fun q:ℚ ↦ (q:ℝ)) '' .univ) by
    intro h
    simp at h
    obtain ⟨q,hq⟩:=h
    have:n>0:=by omega
    replace this:(n:ℝ)>0:=mod_cast this
    field_simp at hq
    apply irrational_sqrt_two
    simp
    refine ⟨q*n,?_⟩
    simp [hq]
  ),hε]

example : ¬ ∃ L, Convergesto .univ f_9_3_21 L 0 := by
  intro h
  obtain ⟨L,hL⟩:=h
  rw [Convergesto.iff_conv] at hL
  have:=hL (fun n↦1/n) (by intro n; simp) (by simp; exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  replace this:=tendsto_nhds_unique this f_9_3_21_1
  have:=hL (fun n↦Real.sqrt 2/n) (by intro n; simp) (by
    have:=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    replace this:=tendsto_const_nhds (x:=Real.sqrt 2) |>.mul this
    simp at this
    simp [div_eq_mul_inv]
    exact this
  )
  replace this:=tendsto_nhds_unique this f_9_3_21_2
  linarith

/- Exercise 9.3.4: State a definition of limit superior and limit inferior for functions, and prove an analogue of Proposition 9.3.9 for those definitions. -/

/-- Exercise 9.3.5 (Continuous version of squeeze test) -/
theorem Convergesto.squeeze {E:Set ℝ} {f g h: ℝ → ℝ} {L:ℝ} {x₀:ℝ}
  (hfg: ∀ x ∈ E, f x ≤ g x) (hgh: ∀ x ∈ E, g x ≤ h x)
  (hf: Convergesto E f L x₀) (hh: Convergesto E h L x₀) :
  Convergesto E g L x₀ := by
  rw [iff_conv] at hf hh ⊢
  intro a haE ha
  specialize hf a haE ha
  specialize hh a haE ha
  rw [Metric.tendsto_atTop] at hf hh ⊢
  intro ε hε
  specialize hf ε hε
  obtain ⟨N,hN⟩:=hf
  specialize hh ε hε
  obtain ⟨M,hM⟩:=hh
  use Max.max N M
  intro n hn
  simp at hn
  specialize hN n hn.1
  specialize hM n hn.2
  simp [dist] at hN hM ⊢
  specialize hfg (a n) (haE n)
  specialize hgh (a n) (haE n)
  grind


end Chapter9
