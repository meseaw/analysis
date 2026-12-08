import Mathlib.Tactic
import Analysis.Section_9_6
/-!
# Analysis I, Section 10.2: Local maxima, local minima, and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Relation between local extrema and derivatives.
- Rolle's theorem.
- mean value theorem.

-/

open Chapter9
namespace Chapter10

/-- Definition 10.2.1 (Local maxima and minima).  Here we use Mathlib's {name}`IsLocalMaxOn` type. -/
theorem IsLocalMaxOn.iff (X:Set ℝ) (f:ℝ → ℝ) (x₀:ℝ) :
  IsLocalMaxOn f X x₀ ↔
  ∃ δ > 0, IsMaxOn f (X ∩ .Ioo (x₀ - δ) (x₀ + δ)) x₀ := by
  simp [isMaxOn_iff, IsLocalMaxOn, IsMaxFilter, nhdsWithin.eq_1, Filter.eventually_inf_principal,
        Metric.eventually_nhds_iff, Real.dist_eq, abs_sub_lt_iff]
  peel 3; constructor <;> intro h _ _ _ <;> apply h <;> grind

theorem IsLocalMinOn.iff (X:Set ℝ) (f:ℝ → ℝ) (x₀:ℝ) :
  IsLocalMinOn f X x₀ ↔
  ∃ δ > 0, IsMinOn f (X ∩ .Ioo (x₀ - δ) (x₀ + δ)) x₀ := by
  simp [isMinOn_iff, IsLocalMinOn, IsMinFilter, nhdsWithin.eq_1, Filter.eventually_inf_principal,
        Metric.eventually_nhds_iff, Real.dist_eq, abs_sub_lt_iff]
  peel 3; constructor <;> intro h _ _ _ <;> apply h <;> grind

/-- Example 10.2.3 -/
abbrev f_10_2_3 : ℝ → ℝ := fun x ↦ x^2 - x^4

example : ¬ IsMinOn f_10_2_3 .univ 0 := by
  rw [isMinOn_iff]
  simp
  use 2
  norm_num

theorem ex_10_2_3 : IsMinOn f_10_2_3 (.Ioo (-1) 1) 0 := by
  rw [isMinOn_iff]
  intro x hx
  simp at hx ⊢
  suffices h:(x^2)*(x^2-1)≤0 by
    ring_nf at h
    linarith
  have:=pow_two_nonneg x
  have:x^2-1<0:=by simp; rw [abs_lt]; exact hx
  nlinarith

example : IsLocalMinOn f_10_2_3 .univ 0 := by
  rw [IsLocalMinOn.iff]
  use 1
  simp
  exact ex_10_2_3

/-- Example 10.2.4 -/
example : ¬ ∃ x, IsMaxOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) x := by
  simp
  intro x
  obtain ⟨z,hz⟩:=exists_int_gt x
  rw [isMaxOn_iff]
  simp
  use z

example : ¬ ∃ x, IsMinOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) x := by
  simp
  intro x
  obtain ⟨z,hz⟩:=exists_int_lt x
  rw [isMinOn_iff]
  simp
  use z

example (n:ℤ) : IsLocalMaxOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) n := by
  rw [IsLocalMaxOn.iff]
  refine ⟨1,by simp,?_⟩
  rw [isMaxOn_iff]
  intro x hx
  simp at hx
  obtain ⟨⟨y,hy⟩,hx⟩:=hx
  subst x
  have:y<n+1:=mod_cast hx.2
  simp at this ⊢
  exact this

example (n:ℤ) : IsLocalMinOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) n := by
  rw [IsLocalMinOn.iff]
  refine ⟨1,by simp,?_⟩
  rw [isMinOn_iff]
  intro x hx
  simp at hx
  obtain ⟨⟨y,hy⟩,hx⟩:=hx
  subst x
  have:n-1<y:=mod_cast hx.1
  simp at this ⊢
  exact this

/-- Remark 10.2.5 -/
theorem IsLocalMaxOn.of_restrict {X Y:Set ℝ} (hXY: Y ⊆ X) (f:ℝ → ℝ) (x₀:ℝ)
  (h: IsLocalMaxOn f X x₀) : IsLocalMaxOn f Y x₀ := by
  rw [IsLocalMaxOn.iff] at h ⊢
  obtain ⟨δ,hδ,h⟩:=h
  refine ⟨δ,hδ,?_⟩
  rw [isMaxOn_iff] at h ⊢
  intro x hx
  exact h x (by grind)

theorem IsLocalMinOn.of_restrict {X Y:Set ℝ} (hXY: Y ⊆ X) (f:ℝ → ℝ) (x₀:ℝ)
  (h: IsLocalMinOn f X x₀) : IsLocalMinOn f Y x₀ := by
  rw [IsLocalMinOn.iff] at h ⊢
  obtain ⟨δ,hδ,h⟩:=h
  refine ⟨δ,hδ,?_⟩
  rw [isMinOn_iff] at h ⊢
  intro x hx
  exact h x (by grind)

/-- Proposition 10.2.6 (i) (Local extrema are stationary) / Exercise 10.2.1 -/
theorem IsLocalMaxOn.deriv_eq_zero {a b:ℝ} {f:ℝ → ℝ} {x₀:ℝ}
  (hx₀: x₀ ∈ Set.Ioo a b) (h: IsLocalMaxOn f (.Ioo a b) x₀) {L:ℝ}
  (hderiv: HasDerivWithinAt f L (.Ioo a b) x₀) : L = 0 := by
  rw [IsLocalMaxOn.iff] at h
  contrapose! h
  rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field,Metric.tendsto_nhdsWithin_nhds] at hderiv
  specialize hderiv (|L|/2) (by simp [h])
  obtain ⟨δ,hδ,hdf⟩:=hderiv
  intro ε hε
  rw [isMaxOn_iff]
  simp at hx₀ ⊢
  rcases lt_trichotomy L 0 with h|h|h
  . obtain ⟨x,hx⟩:=exists_between (show max a (x₀-min δ ε)<x₀ by simp [hx₀,hδ,hε])
    simp at hx
    use x
    split_ands <;> try grind
    specialize hdf (x:=x) (by grind) (by simp [dist]; grind)
    simp [dist] at hdf
    set d:=(f x-f x₀)/(x-x₀)
    have hd:d<0:=by grind
    simp [d] at hd
    have:x-x₀<0:=by grind
    rw [div_neg_iff] at hd
    grind
  . subst L
    simp at h
  obtain ⟨x,hx⟩:=exists_between (show x₀<min b (x₀+min δ ε) by simp [hx₀,hδ,hε])
  simp at hx
  use x
  split_ands <;> try grind
  specialize hdf (x:=x) (by grind) (by simp [dist]; grind)
  simp [dist] at hdf
  set d:=(f x-f x₀)/(x-x₀)
  have hd:d>0:=by grind
  simp [d] at hd
  have:x-x₀>0:=by grind
  field_simp at hd
  simp at hd
  exact hd

/-- Proposition 10.2.6 (ii) (Local extrema are stationary) / Exercise 10.2.1 -/
theorem IsLocalMinOn.deriv_eq_zero {a b:ℝ} {f:ℝ → ℝ} {x₀:ℝ}
  (hx₀: x₀ ∈ Set.Ioo a b) (h: IsLocalMinOn f (.Ioo a b) x₀) {L:ℝ}
  (hderiv: HasDerivWithinAt f L (.Ioo a b) x₀) : L = 0 := by
  have:=IsLocalMaxOn.deriv_eq_zero (f:=-f) hx₀ (by
    rw [IsLocalMaxOn.iff]
    rw [IsLocalMinOn.iff] at h
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ,hδ,?_⟩
    rw [isMaxOn_iff]
    rw [isMinOn_iff] at h
    intro x hx
    specialize h x hx
    simp
    exact h
  ) hderiv.neg
  simp at this
  exact this

theorem IsMaxOn.deriv_eq_zero_counter : ∃ (a b:ℝ) (f:ℝ → ℝ)
  (x₀:ℝ) (hx₀: x₀ ∈ Set.Icc a b) (h: IsMaxOn f (.Icc a b) x₀) (L:ℝ)
  (hderiv: HasDerivWithinAt f L (.Icc a b) x₀), L ≠ 0 := by
  refine ⟨0,1,id,1,by simp,?_,?_⟩
  . rw [isMaxOn_iff]
    intro x hx
    simp at hx ⊢
    exact hx.2
  refine ⟨1,?_,by simp⟩
  exact hasDerivWithinAt_id _ _

/-- Theorem 10.2.7 (Rolle's theorem) / Exercise 10.2.4 -/
theorem _root_.HasDerivWithinAt.exist_zero {a b:ℝ} (hab: a < b) {g:ℝ → ℝ}
  (hcont: ContinuousOn g (.Icc a b)) (hderiv: DifferentiableOn ℝ g (.Ioo a b))
  (hgab: g a = g b) : ∃ x ∈ Set.Ioo a b, HasDerivWithinAt g 0 (.Ioo a b) x := by
  rw [DifferentiableOn.eq_1] at hderiv
  obtain ⟨xmx,hxmx,hmax⟩:=IsCompact.exists_isMaxOn (isCompact_Icc) (by simp [hab.le]) hcont
  by_cases hmx:g xmx=g a
  . obtain ⟨xmn,hxmn,hmin⟩:=IsCompact.exists_isMinOn (isCompact_Icc) (by simp [hab.le]) hcont
    by_cases hmn:g xmn=g a
    . have hconst{x} (hx:x∈Set.Ioo a b):g x=g a:=by
        rw [isMaxOn_iff,hmx] at hmax
        rw [isMinOn_iff,hmn] at hmin
        rcases lt_trichotomy (g x) (g a) with h|h|h
        . have:=hmin x (by grind)
          order
        . exact h
        have:=hmax x (by grind)
        order
      obtain ⟨c,hc⟩:=exists_between hab
      refine ⟨c,by simp [hc],?_⟩
      rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field,Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨1,by simp,?_⟩
      intro x hx _
      rw [hconst (x:=c) (by simp [hc]),hconst hx.1]
      simp
      exact hε
    have hoo:xmn∈Set.Ioo a b:=by grind
    specialize hderiv _ hoo
    have:=IsLocalMinOn.deriv_eq_zero hoo (by
      rw [IsLocalMinOn.iff]
      refine ⟨1,by simp,?_⟩
      rw [isMinOn_iff] at hmin ⊢
      intro x hx
      exact hmin x (by grind)
    ) hderiv.hasDerivWithinAt
    refine ⟨xmn,hoo,?_⟩
    rw [←this]
    exact hderiv.hasDerivWithinAt
  have hoo:xmx∈Set.Ioo a b:=by grind
  specialize hderiv _ hoo
  have:=IsLocalMaxOn.deriv_eq_zero hoo (by
    rw [IsLocalMaxOn.iff]
    refine ⟨1,by simp,?_⟩
    rw [isMaxOn_iff] at hmax ⊢
    intro x hx
    exact hmax x (by grind)
  ) hderiv.hasDerivWithinAt
  refine ⟨xmx,hoo,?_⟩
  rw [←this]
  exact hderiv.hasDerivWithinAt

/-- Corollary 10.2.9 (Mean value theorem) / Exercise 10.2.5 -/
theorem _root_.HasDerivWithinAt.mean_value {a b:ℝ} (hab: a < b) {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b)) (hderiv: DifferentiableOn ℝ f (.Ioo a b)) :
  ∃ x ∈ Set.Ioo a b, HasDerivWithinAt f ((f b - f a) / (b - a)) (.Ioo a b) x := by
  set k:=(f b-f a)/(b-a)
  have:=HasDerivWithinAt.exist_zero hab (g:=f-k•id) (
    hcont.sub (continuousOn_id.const_smul k)
  ) (
    hderiv.sub (differentiableOn_id.const_smul k)
  ) (by
    simp [k]
    have:b-a≠0:=by linarith
    field_simp
    ring
  )
  obtain ⟨x,hx,hd⟩:=this
  replace hd:=hd.add (hasDerivWithinAt_id _ _ |>.const_smul k)
  simp at hd
  use x

/-- Exercise 10.2.2 -/
example : ∃ f:ℝ → ℝ, ContinuousOn f (.Icc (-1) 1) ∧
  IsMaxOn f (.Icc (-1) 1) 0 ∧ ¬ DifferentiableWithinAt ℝ f (.Icc (-1) 1) 0 := by
  use -abs
  split_ands
  . exact continuous_abs.continuousOn.neg
  . rw [isMaxOn_iff]
    intro x hx
    simp
  intro h
  replace h:=h.hasDerivWithinAt
  set L:=derivWithin (-abs) (Set.Icc (-1:ℝ) 1) 0
  rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field,Metric.tendsto_nhdsWithin_nhds] at h
  specialize h 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  let x:=min 1 (δ/2)
  have hx:0<x∧x≤1∧x<δ:=by simp [x,hδ]
  have:=h (x:=x) (by simp [hx]; split_ands <;> linarith) (by simp; rw [abs_of_nonneg hx.1.le]; simp [hx])
  simp [dist] at this
  rw [abs_of_nonneg (hx.1.le),neg_div,div_self (by linarith),abs_lt] at this
  simp at this
  have:=h (x:=-x) (by simp [hx]; split_ands <;> linarith) (by simp; rw [abs_of_nonneg hx.1.le]; simp [hx])
  simp [dist] at this
  rw [abs_of_nonneg (hx.1.le),div_self (by linarith),abs_lt] at this
  simp at this
  order

/-- Exercise 10.2.3 -/
example : ∃ f:ℝ → ℝ, DifferentiableOn ℝ f (.Icc (-1) 1) ∧
  HasDerivWithinAt f 0 (.Ioo (-1) 1) 0 ∧
  ¬ IsLocalMaxOn f (.Icc (-1) 1) 0 ∧ ¬ IsLocalMinOn f (.Icc (-1) 1) 0 := by
  use fun x↦x^3
  split_ands
  . exact differentiableOn_pow _
  . convert hasDerivWithinAt_pow (s:=Set.Ioo (-1:ℝ) 1) 3 0 using 1; simp
  . rw [IsLocalMaxOn.iff]
    simp
    intro δ hδ
    rw [isMaxOn_iff]
    simp
    use min 1 (δ/2)
    split_ands <;> try grind
    exact pow_pos (by grind) _
  rw [IsLocalMinOn.iff]
  simp
  intro δ hδ
  rw [isMinOn_iff]
  simp
  use -min 1 (δ/2)
  split_ands <;> try grind
  exact Odd.pow_neg (by use 1; simp) (by grind)

/-- Exercise 10.2.6 -/
theorem lipschitz_bound {M a b:ℝ} (hM: M > 0) (hab: a < b) {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b))
  (hderiv: DifferentiableOn ℝ f (.Ioo a b))
  (hlip: ∀ x ∈ Set.Ioo a b, |derivWithin f (.Ioo a b) x| ≤ M)
  {x y:ℝ} (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) :
  |f x - f y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with h|h|h
  . have:=HasDerivWithinAt.mean_value h (hcont.mono (by grind)) (hderiv.mono (by grind))
    obtain ⟨z,hz,hdfz⟩:=this
    simp at hx hy hz
    specialize hlip z (by grind)
    replace hdfz:=hdfz.hasDerivAt (Ioo_mem_nhds (x:=z) hz.1 hz.2)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),hdfz.deriv] at hlip
    rw [abs_div,abs_sub_comm,abs_sub_comm y] at hlip
    have:|x-y| >0:=by simp; linarith
    field_simp at hlip ⊢
    exact hlip
  . subst x
    simp
  have:=HasDerivWithinAt.mean_value h (hcont.mono (by grind)) (hderiv.mono (by grind))
  obtain ⟨z,hz,hdfz⟩:=this
  simp at hx hy hz
  specialize hlip z (by grind)
  replace hdfz:=hdfz.hasDerivAt (Ioo_mem_nhds (x:=z) hz.1 hz.2)
  rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),hdfz.deriv] at hlip
  rw [abs_div] at hlip
  have:|x-y| >0:=by simp; linarith
  field_simp at hlip ⊢
  exact hlip

/-- Exercise 10.2.7 -/
theorem _root_.UniformContinuousOn.of_lipschitz {f:ℝ → ℝ}
  (hcont: ContinuousOn f .univ)
  (hderiv: DifferentiableOn ℝ f .univ)
  (hlip: BddOn (deriv f) .univ) :
  UniformContinuousOn f (.univ) := by
  simp_rw [Metric.uniformContinuousOn_iff_le]
  intro ε hε
  obtain ⟨M,hM⟩:=hlip
  have:M≥0:=by specialize hM 0 (by simp); exact (abs_nonneg (deriv f 0)).trans hM
  refine ⟨ε/(M+1),by simp [hε]; linarith,?_⟩
  intro x _ y _ hd
  rcases lt_trichotomy x y with h|h|h
  . have:=lipschitz_bound (show M+1>0 by linarith) h (hcont.mono (by simp)) (hderiv.mono (by simp)) (by
      intro z hz
      simp at hz
      specialize hM z (by simp)
      rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hz.1 hz.2)]
      linarith
    ) (x:=x) (y:=y) (by simp [h.le]) (by simp [h.le])
    simp [dist] at hd ⊢
    apply this.trans
    field_simp at hd ⊢
    exact hd
  . subst x
    simp [hε.le]
  have:=lipschitz_bound (show M+1>0 by linarith) h (hcont.mono (by simp)) (hderiv.mono (by simp)) (by
    intro z hz
    simp at hz
    specialize hM z (by simp)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hz.1 hz.2)]
    linarith
  ) (x:=x) (y:=y) (by simp [h.le]) (by simp [h.le])
  simp [dist] at hd ⊢
  apply this.trans
  field_simp at hd ⊢
  exact hd


end Chapter10
