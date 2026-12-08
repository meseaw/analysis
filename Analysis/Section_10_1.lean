import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
/-!
# Analysis I, Section 10.1: Basic definitions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- API for Mathlib's {name}`HasDerivWithinAt`, {name}`derivWithin`, and {name}`DifferentiableWithinAt`.

Note that the Mathlib conventions differ slightly from that in the text, in that
differentiability is defined even at points that are not limit points of the domain;
derivatives in such cases may not be unique, but {name}`derivWithin` still selects one such
derivative in such cases (or {lean}`0`, if no derivative exists).

-/

namespace Chapter10

variable (x₀ : ℝ)

/-- Definition 10.1.1 (Differentiability at a point).  For the Mathlib notion {name}`HasDerivWithinAt`, the
hypothesis that {name}`x₀` is a limit point is not needed. -/
theorem _root_.HasDerivWithinAt.iff (X: Set ℝ) (x₀ : ℝ) (f: ℝ → ℝ)
  (L:ℝ) :
  HasDerivWithinAt f L X x₀ ↔ (nhdsWithin x₀ (X \ {x₀})).Tendsto (fun x ↦ (f x - f x₀) / (x - x₀))
   (nhds L) :=  by
  rw [hasDerivWithinAt_iff_tendsto_slope, iff_iff_eq, slope_fun_def_field]

theorem _root_.DifferentiableWithinAt.iff (X: Set ℝ) (x₀ : ℝ) (f: ℝ → ℝ) :
  DifferentiableWithinAt ℝ f X x₀ ↔ ∃ L, HasDerivWithinAt f L X x₀ := by
  constructor
  . intro h; use derivWithin f X x₀; exact h.hasDerivWithinAt
  intro ⟨ L, h ⟩; exact h.differentiableWithinAt

theorem _root_.DifferentiableWithinAt.of_hasDeriv {X: Set ℝ} {x₀ : ℝ} {f: ℝ → ℝ} {L:ℝ}
  (hL: HasDerivWithinAt f L X x₀) : DifferentiableWithinAt ℝ f X x₀ := by
  rw [DifferentiableWithinAt.iff]; use L


theorem derivative_unique {X: Set ℝ} {x₀ : ℝ}
  (hx₀: ClusterPt x₀ (.principal (X \ {x₀}))) {f: ℝ → ℝ} {L L':ℝ}
  (hL: HasDerivWithinAt f L X x₀) (hL': HasDerivWithinAt f L' X x₀) :
  L = L' := by
    rw [_root_.HasDerivWithinAt.iff] at hL hL'
    rw [ClusterPt.eq_1] at hx₀
    solve_by_elim [tendsto_nhds_unique]

#check DifferentiableWithinAt.hasDerivWithinAt

theorem derivative_unique' (X: Set ℝ) {x₀ : ℝ}
  (hx₀: ClusterPt x₀ (.principal (X \ {x₀}))) {f: ℝ → ℝ} {L :ℝ}
  (hL: HasDerivWithinAt f L X x₀)
  (hdiff : DifferentiableWithinAt ℝ f X x₀):
  L = derivWithin f X x₀ := by
  solve_by_elim [derivative_unique, DifferentiableWithinAt.hasDerivWithinAt]


/-- Example 10.1.3 -/
theorem ex_10_1_3_1 (x₀:ℝ) : HasDerivWithinAt (fun x ↦ x^2) (2 * x₀) .univ x₀ := by
  rw [HasDerivWithinAt.iff,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro x hx hd
  simp at hx
  simp [dist] at hd
  simp [dist,show (x^2-x₀^2=(x+x₀)*(x-x₀)) by ring,]
  rw [mul_div_cancel_right₀ _ (by grind)]
  ring_nf
  exact hd

theorem ex_10_1_3_2 (x₀:ℝ) : DifferentiableWithinAt ℝ (fun x ↦ x^2) .univ x₀ := by
  rw [DifferentiableWithinAt.iff]
  have:=ex_10_1_3_1 x₀
  use 2*x₀

example (x₀:ℝ) : derivWithin (fun x ↦ x^2) .univ x₀ = 2 * x₀ := by
  symm
  apply derivative_unique' _ _ (ex_10_1_3_1 x₀) (ex_10_1_3_2 x₀)
  rw [←mem_closure_iff_clusterPt,Metric.mem_closure_iff]
  intro ε hε
  use x₀+ε/2
  simp
  split_ands <;> try grind

/-- Remark 10.1.4 -/
example (X: Set ℝ) (x₀ : ℝ) {f g: ℝ → ℝ} (hfg: f = g):
  DifferentiableWithinAt ℝ f X x₀ ↔ DifferentiableWithinAt ℝ g X x₀ := by rw [hfg]


example (X: Set ℝ) (x₀ : ℝ) {f g: ℝ → ℝ} (L:ℝ) (hfg: f = g):
  HasDerivWithinAt f L X x₀ ↔ HasDerivWithinAt g L X x₀ := by rw [hfg]

example : ∃ (X: Set ℝ) (x₀ :ℝ) (f g: ℝ → ℝ) (L:ℝ) (hfg: f x₀ = g x₀),
  HasDerivWithinAt f L X x₀ ∧ ¬ HasDerivWithinAt g L X x₀ := by
  refine ⟨.univ,0,id,fun x↦x^2,1,by simp,?_⟩
  constructor
  . rw [HasDerivWithinAt.iff]
    simp
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨1,by simp,?_⟩
    intro x hx _
    simp at hx
    simp [hx]
    exact hε
  have:=ex_10_1_3_1 0
  intro h
  replace:=derivative_unique (by
    rw [←mem_closure_iff_clusterPt,Metric.mem_closure_iff]
    intro ε hε
    use ε/2
    simp
    split_ands <;> try grind
  ) this h
  simp at this

/-- Example 10.1.6 -/

abbrev f_10_1_6 : ℝ → ℝ := abs

theorem ex_10_1_6_1 : (nhdsWithin 0 (.Ioi 0)).Tendsto (fun x:ℝ ↦ (abs x - abs 0) / (x - 0)) (nhds 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx _
  simp at hx
  simp
  rw [abs_of_nonneg hx.le]
  field_simp
  simp
  exact hε

theorem ex_10_1_6_2 : (nhdsWithin 0 (.Iio 0)).Tendsto (fun x:ℝ ↦ (abs x - abs 0) / (x - 0)) (nhds (-1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx _
  simp at hx
  simp
  rw [abs_of_nonpos hx.le]
  field_simp
  simp
  rw [div_self (by linarith)]
  simp
  exact hε

theorem ex_10_1_6_3 : ¬ ∃ L, (nhdsWithin 0 (.univ \ {0})).Tendsto (fun x:ℝ ↦ (abs x - abs 0) / (x - 0))
   (nhds L) := by
  intro h
  obtain ⟨L,hL⟩:=h
  have:=tendsto_nhdsWithin_mono_left (s:=Set.Ioi 0) (by intro _ hx; simp at hx ⊢; linarith) hL
  replace:=tendsto_nhds_unique this ex_10_1_6_1
  subst L
  have:=tendsto_nhdsWithin_mono_left (s:=Set.Iio 0) (by intro _ hx; simp at hx ⊢; linarith) hL
  replace:=tendsto_nhds_unique this ex_10_1_6_2
  linarith

example : ¬ DifferentiableWithinAt ℝ abs (.univ) (0:ℝ) := by
  rw [DifferentiableWithinAt.iff]
  have h:=ex_10_1_6_3
  contrapose h
  obtain ⟨L,hL⟩:=h
  rw [HasDerivWithinAt.iff] at hL
  use L

theorem ex_10_1_6_4 : DifferentiableWithinAt ℝ abs (.Ioi 0) (0:ℝ) := by
  rw [DifferentiableWithinAt.iff]
  use 1
  rw [HasDerivWithinAt.iff]
  convert ex_10_1_6_1
  ext
  simp

example : derivWithin abs (.Ioi 0) (0:ℝ) = 1 := by
  symm
  apply derivative_unique'
  . rw [←mem_closure_iff_clusterPt]
    simp
  . rw [HasDerivWithinAt.iff]
    convert ex_10_1_6_1
    ext
    simp
  exact ex_10_1_6_4

theorem ex_10_1_6_5 : DifferentiableWithinAt ℝ abs (.Iio 0) (0:ℝ) := by
  rw [DifferentiableWithinAt.iff]
  use -1
  rw [HasDerivWithinAt.iff]
  convert ex_10_1_6_2
  ext
  simp

example : derivWithin abs (.Iio 0) (0:ℝ) = -1 := by
  symm
  apply derivative_unique'
  . rw [←mem_closure_iff_clusterPt]
    simp
  . rw [HasDerivWithinAt.iff]
    convert ex_10_1_6_2
    ext
    simp
  exact ex_10_1_6_5

/-- Proposition 10.1.7 (Newton's approximation) / Exercise 10.1.2 -/
theorem _root_.HasDerivWithinAt.iff_approx_linear (X: Set ℝ) (x₀ :ℝ) (f: ℝ → ℝ) (L:ℝ) :
  HasDerivWithinAt f L X x₀ ↔
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → |f x - f x₀ - L * (x - x₀)| ≤ ε * |x - x₀| := by
  constructor
  . intro h ε hε
    rw [HasDerivWithinAt.iff,Metric.tendsto_nhdsWithin_nhds] at h
    specialize h ε hε
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ,hδ,?_⟩
    intro x hx xd
    by_cases hx₀:x=x₀
    . subst x
      simp
    specialize h (x:=x) (by simp [hx,hx₀]) (by simp [dist,xd])
    simp [dist] at h
    rw [←sub_eq_zero] at hx₀
    field_simp at h
    simp [abs_div] at h
    field_simp at h
    ring_nf at h ⊢
    exact h.le
  intro h
  rw [HasDerivWithinAt.iff,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  specialize h (ε/2) (by simp [hε])
  obtain ⟨δ,hδ,h⟩:=h
  refine ⟨δ,hδ,?_⟩
  intro x hx hd
  simp [dist] at hd ⊢
  specialize h x (hx.1) hd
  have:x-x₀≠0:=by simp at hx; rw [←sub_eq_zero] at hx; exact hx.2
  field_simp
  rw [abs_div]
  field_simp
  ring_nf at h ⊢
  replace:|x-x₀| >0:=by simp [this]
  replace:=mul_pos hε this
  linarith

/-- Proposition 10.1.10 / Exercise 10.1.3 -/
theorem _root_.ContinuousWithinAt.of_differentiableWithinAt {X: Set ℝ} {x₀ : ℝ} {f: ℝ → ℝ}
  (h: DifferentiableWithinAt ℝ f X x₀) :
  ContinuousWithinAt f X x₀ := by
  rw [DifferentiableWithinAt.iff] at h
  obtain ⟨L,hL⟩:=h
  rw [HasDerivWithinAt.iff] at hL
  replace hL:=hL.mul (g:=fun x↦x-x₀) (b:=0) (by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    convert Filter.tendsto_id.sub (tendsto_const_nhds (x:=x₀))
    simp
  )
  simp at hL
  rw [
    show (fun x↦(f x-f x₀)/(x-x₀)*(x-x₀))=fun x↦f x-f x₀ by
      ext x
      by_cases h:x-x₀=0
      . rw [sub_eq_zero] at h
        subst x
        simp
      field_simp,
  ] at hL
  rw [ContinuousWithinAt.eq_1]
  rw [Metric.tendsto_nhdsWithin_nhds] at hL ⊢
  intro ε hε
  specialize hL ε hε
  obtain ⟨δ,hδ,h⟩:=hL
  refine ⟨δ,hδ,?_⟩
  intro x hx hd
  by_cases hx₀:x=x₀
  . subst x
    simp [hε]
  specialize h (x:=x) (by simp [hx,hx₀]) hd
  simp [dist] at h ⊢
  exact h

-- Definition 10.1.11 (Differentiability on a domain)
#check DifferentiableOn.eq_1

/-- Corollary 10.1.12 -/
theorem _root_.ContinuousOn.of_differentiableOn {X: Set ℝ} {f: ℝ → ℝ}
  (h: DifferentiableOn ℝ f X) :
  ContinuousOn f X := by
  solve_by_elim [ContinuousWithinAt.of_differentiableWithinAt]

/-- Theorem 10.1.13 (a) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_const (X: Set ℝ) (x₀ : ℝ) (c:ℝ) :
  HasDerivWithinAt (fun x ↦ c) 0 X x₀ := by
  rw [HasDerivWithinAt.iff]
  simp
  exact tendsto_const_nhds.mono_left nhdsWithin_le_nhds

/-- Theorem 10.1.13 (b) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_id (X: Set ℝ) (x₀ : ℝ) :
  HasDerivWithinAt (fun x ↦ x) 1 X x₀ := by
  rw [HasDerivWithinAt.iff,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx _
  simp at hx
  simp [dist]
  rw [div_self (by simp; rw [sub_eq_zero]; exact hx.2)]
  simp [hε]

/-- Theorem 10.1.13 (c) (Sum rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_add {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f + g) (f'x₀ + g'x₀) X x₀ := by
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  convert hf.add hg using 1
  ext x
  simp
  field_simp
  ring

/-- Theorem 10.1.13 (d) (Product rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_mul {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f * g) (f'x₀ * (g x₀) + (f x₀) * g'x₀) X x₀ := by
  have hfcon:=ContinuousWithinAt.of_differentiableWithinAt (by rw [DifferentiableWithinAt.iff]; use f'x₀)
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  rw [show (fun x↦((f*g) x-(f*g) x₀)/(x-x₀))=(fun x↦(f x*(g x-g x₀))/(x-x₀))+fun x↦(g x₀*(f x-f x₀))/(x-x₀) by ext; simp; ring]
  rw [add_comm (f'x₀*g x₀)]
  convert Filter.Tendsto.add _ _ using 1
  . infer_instance
  . rw [show (fun x↦(f x*(g x-g x₀))/(x-x₀))=f*fun x↦(g x-g x₀)/(x-x₀) by ext; simp; ring]
    apply Filter.Tendsto.mul _ hg
    rw [ContinuousWithinAt.eq_1] at hfcon
    exact hfcon.mono_left (nhdsWithin_mono _ Set.diff_subset)
  rw [mul_comm]
  rw [show (fun x↦(g x₀*(f x-f x₀))/(x-x₀))=(fun _↦g x₀)*fun x↦(f x-f x₀)/(x-x₀) by ext; simp; ring]
  exact (tendsto_const_nhds).mul hf

/-- Theorem 10.1.13 (e) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_smul {X: Set ℝ} {x₀ f'x₀: ℝ} (c:ℝ)
  {f: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) :
  HasDerivWithinAt (c • f) (c * f'x₀) X x₀ := by
  rw [HasDerivWithinAt.iff] at hf ⊢
  rw [show (fun x↦((c•f) x-(c•f) x₀)/(x-x₀))=(fun _↦c)*fun x↦(f x-f x₀)/(x-x₀) by ext; simp; ring]
  exact (tendsto_const_nhds).mul hf

/-- Theorem 10.1.13 (f) (Difference rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_sub {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f - g) (f'x₀ - g'x₀) X x₀ := by
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  convert hf.sub hg using 1
  ext x
  simp
  field_simp
  ring

/-- Theorem 10.1.13 (g) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_inv {X: Set ℝ} {x₀ g'x₀: ℝ}
  {g: ℝ → ℝ} (hgx₀ : g x₀ ≠ 0) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (1/g) (-g'x₀ / (g x₀)^2) X x₀ := by
  have hgcon:=ContinuousWithinAt.of_differentiableWithinAt (by rw [DifferentiableWithinAt.iff]; use g'x₀)
  rw [HasDerivWithinAt.iff] at hg ⊢
  simp
  rw [ContinuousWithinAt.eq_1] at hgcon
  have:=Metric.tendsto_nhdsWithin_nhds.mp hgcon
  specialize this (|g x₀|/2) (by simp [hgx₀])
  obtain ⟨δ,hδ,h⟩:=this
  replace h{x} (hx:x∈X) (hd:dist x x₀<δ):g x≠0:=by
    specialize h hx hd
    simp [dist] at h
    have:|g x| >|g x₀|/2:=by grind
    suffices h:|g x| >0 by simp at h; exact h
    apply lt_trans _ this
    simp [hgx₀]
  set l:=nhdsWithin x₀ (X\{x₀})
  replace hgcon:=hgcon.mul (tendsto_const_nhds (x:=g x₀))
  replace hgcon:=hgcon.mono_left (y:=l) (nhdsWithin_mono x₀ Set.diff_subset)
  rw [pow_two]
  apply Filter.Tendsto.congr' _ (hg.neg.div hgcon (by simp [hgx₀]))
  filter_upwards [
    self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ)
  ]
  intro x hx hd
  specialize h hx.1 hd
  simp
  have:x-x₀≠0:=by simp; rw [sub_eq_zero]; exact hx.2
  field_simp
  ring

/-- Theorem 10.1.13 (h) (Quotient rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_div {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hgx₀ : g x₀ ≠ 0) (hf: HasDerivWithinAt f f'x₀ X x₀)
  (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f / g) ((f'x₀ * (g x₀) - (f x₀) * g'x₀) / (g x₀)^2) X x₀ := by
  rw [show f/g=f*(1/g) by ext; simp; ring]
  convert hf.of_mul (hg.of_inv hgx₀) using 1
  simp
  field_simp
  ring

open HasDerivWithinAt in
example (x₀:ℝ) (hx₀: x₀ ≠ 1): HasDerivWithinAt (fun x ↦ (x-2)/(x-1)) (1 /(x₀-1)^2) (.univ \ {1}) x₀ := by
  have hf:=of_id (.univ\{1}) x₀ |>.of_sub (of_const (.univ\{1}) x₀ 2)
  have hg:=of_id (.univ\{1}) x₀ |>.of_sub (of_const (.univ\{1}) x₀ 1)
  simp at hf hg
  convert hf.of_div (by simp; rw [sub_eq_zero]; exact hx₀) hg using 1
  simp
  norm_num

/-- Theorem 10.1.15 (Chain rule) / Exercise 10.1.7 -/
theorem _root_.HasDerivWithinAt.of_comp {X Y: Set ℝ} {x₀ y₀ f'x₀ g'y₀: ℝ}
  {f g: ℝ → ℝ} (hfx₀: f x₀ = y₀) (hfX : ∀ x ∈ X, f x ∈ Y)
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  HasDerivWithinAt (g ∘ f) (g'y₀ * f'x₀) X x₀ := by
  have hfcon:=ContinuousWithinAt.of_differentiableWithinAt (by rw [DifferentiableWithinAt.iff]; use f'x₀)
  rw [ContinuousWithinAt.eq_1] at hfcon
  rw [hfx₀] at hfcon
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  set l:=nhdsWithin x₀ (X\{x₀})
  replace hfcon:=hfcon.mono_left (y:=l) (nhdsWithin_mono x₀ Set.diff_subset)
  by_cases hf':f'x₀=0
  . subst f'x₀
    rw [Metric.tendsto_nhdsWithin_nhds] at hf hg hfcon ⊢
    intro ε hε
    specialize hg 1 (by simp)
    obtain ⟨δ,hδ,hg⟩:=hg
    specialize hf (ε/(|g'y₀|+1)) (by simp [hε]; have:=abs_nonneg g'y₀; linarith)
    obtain ⟨γ,hγ,hf⟩:=hf
    specialize hfcon δ hδ
    obtain ⟨γ',hγ',hfcon⟩:=hfcon
    refine ⟨min γ γ',by simp [hγ,hγ'],?_⟩
    intro x hx hd
    simp at hd
    specialize hfcon hx hd.2
    specialize hf hx hd.1
    simp
    rw [hfx₀] at hf ⊢
    by_cases h:f x=y₀
    . simp [h,hε]
    specialize hg (x:=f x) (by simp [hfX _ hx.1,h]) hfcon
    simp [dist] at hf hg
    set d:=(g (f x) - g y₀) / (f x - y₀)
    replace hg:|d|< |g'y₀|+1:=by
      have:=abs_add_le (a:=d-g'y₀) (b:=g'y₀)
      simp at this
      linarith
    simp [d,abs_div] at hf hg
    have:|x-x₀| >0:=by grind
    have:|f x-y₀| >0:=by grind
    field_simp at hf hg ⊢
    exact hg.trans hf
  have:=hf
  rw [Metric.tendsto_nhdsWithin_nhds] at this
  specialize this (|f'x₀|/2) (by simp [hf'])
  obtain ⟨δ,hδ,h⟩:=this
  replace h{x} (hx:x∈X\{x₀}) (hd:dist x x₀<δ):f x≠y₀:=by
    specialize h hx hd
    set d:=((f x)-(f x₀))/(x-x₀)
    simp [dist] at h
    replace h:|d| >|f'x₀|/2:=by
      have:=abs_add_le (a:=f'x₀-d) (b:=d)
      simp at this
      rw [abs_sub_comm] at this
      linarith
    replace h:|d| >0:=by grind
    simp [d] at h
    rw [sub_eq_zero,hfx₀] at h
    exact h.1
  replace hg:=hg.comp (f:=f) (x:=nhdsWithin x₀ (X\{x₀})) (by
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    rw [Metric.tendsto_nhdsWithin_nhds] at hfcon
    intro ε hε
    specialize hfcon ε hε
    obtain ⟨δ',hδ',hfcon⟩:=hfcon
    refine ⟨min δ δ',by simp [hδ,hδ'],?_⟩
    intro x hx hd
    simp at hd
    specialize hfcon hx hd.2
    simp [hfcon,hfX x hx.1]
    specialize h hx hd.1
    exact h
  )
  apply Filter.Tendsto.congr' _ (hg.mul hf)
  filter_upwards [
    self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ)
  ]
  intro x hx hd
  specialize h hx hd
  simp [hfx₀]
  have:x-x₀≠0:=by grind
  have:f x-y₀≠0:=by grind
  field_simp

/-- Exercise 10.1.5 -/
theorem _root_.HasDerivWithinAt.of_pow (n:ℕ) (x₀:ℝ) : HasDerivWithinAt (fun x ↦ x^n)
(n * x₀^((n:ℤ)-1)) .univ x₀ := by
  induction n with
  | zero=>simp; rw [←hasDerivWithinAt_univ]; exact HasDerivWithinAt.of_const _ _ _
  | succ n ih=>
    convert ih.of_mul (HasDerivWithinAt.of_id _ _) using 1
    simp
    ring_nf
    simp
    by_cases h:n=0
    . subst n
      simp
    field_simp
    by_cases hx₀:x₀=0
    . subst x₀
      simp [h]
    rw [mul_comm,←zpow_add_one₀ hx₀]
    simp

/-- Exercise 10.1.6 -/
theorem _root_.HasDerivWithinAt.of_zpow (n:ℤ) (x₀:ℝ) (hx₀: x₀ ≠ 0) :
  HasDerivWithinAt (fun x ↦ x^n) (n * x₀^(n-1)) (.univ \ {0}) x₀ := by
  cases n with
  | ofNat n=>
    simp
    exact (HasDerivWithinAt.of_pow _ _).mono (by simp)
  | negSucc n=>
    simp
    simp only [←one_div]
    rw [show (fun x:ℝ↦1/x^(n+1))=1/fun x↦x^(n+1) by ext; simp]
    convert HasDerivWithinAt.of_inv _ ((HasDerivWithinAt.of_pow _ _).mono (by simp)) using 1
    . simp
      field_simp
      ring
    simp [hx₀]



end Chapter10
