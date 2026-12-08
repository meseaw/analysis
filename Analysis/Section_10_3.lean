import Mathlib.Tactic

/-!
# Analysis I, Section 10.3: Monotone functions and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Relations between monotonicity and differentiability.

-/

namespace Chapter10

/-- Proposition 10.3.1 / Exercise 10.3.1 -/
theorem derivative_of_monotone (X:Set ℝ) {x₀:ℝ} (hx₀: ClusterPt x₀ (.principal (X \ {x₀})))
  {f:ℝ → ℝ} (hmono: Monotone f) (hderiv: DifferentiableWithinAt ℝ f X x₀) :
    derivWithin f X x₀ ≥ 0 := by
  by_contra! hL
  have h:=hderiv.hasDerivWithinAt
  set L:=derivWithin f X x₀
  obtain ⟨m,hm⟩:=exists_between hL
  rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field,Metric.tendsto_nhdsWithin_nhds] at h
  specialize h (-m) (by simp [hm])
  obtain ⟨δ,hδ,h⟩:=h
  rw [←mem_closure_iff_clusterPt,Metric.mem_closure_iff] at hx₀
  specialize hx₀ δ hδ
  obtain ⟨x,hx,hd⟩:=hx₀
  rw [dist_comm] at hd
  specialize h hx hd
  simp [dist] at h
  set d:=((f x)-(f x₀))/(x-x₀)
  replace h:d<0:=by grind
  simp [d] at h
  rcases lt_trichotomy x x₀ with hx|hx|hx
  . replace h:f x-f x₀>0:=by rw [div_neg_iff] at h; grind
    specialize hmono hx.le
    linarith
  . subst x
    simp at h
  replace h:f x-f x₀<0:=by rw [div_neg_iff] at h; grind
  specialize hmono hx.le
  linarith

theorem derivative_of_antitone (X:Set ℝ) {x₀:ℝ} (hx₀: ClusterPt x₀ (.principal (X \ {x₀})))
  {f:ℝ → ℝ} (hmono: Antitone f) (hderiv: DifferentiableWithinAt ℝ f X x₀) :
    derivWithin f X x₀ ≤ 0 := by
  have:=derivative_of_monotone X hx₀ hmono.neg hderiv.neg
  rw [derivWithin.fun_neg] at this
  linarith

/-- Proposition 10.3.3 / Exercise 10.3.4 -/
theorem strictMono_of_positive_derivative {a b:ℝ} {f:ℝ → ℝ}
  (hderiv: DifferentiableOn ℝ f (.Icc a b)) (hpos: ∀ x ∈ Set.Ioo a b, derivWithin f (.Icc a b) x > 0) :
    StrictMonoOn f (.Icc a b) := by
  intro x hx y hy hxy
  by_contra! h
  have:=exists_deriv_eq_slope f hxy (hderiv.continuousOn.mono (by grind)) (hderiv.mono (by grind))
  obtain ⟨c,hc,hdfc⟩:=this
  specialize hpos c (by grind)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by grind) (by grind))] at hpos
  simp [hdfc] at hpos
  replace hxy:y-x>0:=by simp [hxy]
  field_simp at hpos
  simp at hpos
  order

theorem strictAnti_of_negative_derivative {a b:ℝ} {f:ℝ → ℝ}
  (hderiv: DifferentiableOn ℝ f (.Icc a b)) (hneg: ∀ x ∈ Set.Ioo a b, derivWithin f (.Icc a b) x < 0) :
    StrictAntiOn f (.Icc a b) := by
  have:=strictMono_of_positive_derivative hderiv.neg (by
    intro x hx
    specialize hneg x hx
    rw [derivWithin.neg]
    linarith
  )
  convert this.neg using 1
  simp

/-- Example 10.3.2 -/
example : ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ¬ DifferentiableAt ℝ f 0 := by
  use fun x↦x+max x 0
  split_ands
  . apply continuous_id.add
    apply continuous_id.max
    exact continuous_const
  . intro x y hxy
    simp
    grind
  intro h
  replace h:=h.hasDerivAt
  set L:=deriv (fun x:ℝ↦x+max x 0) 0
  rw [hasDerivAt_iff_tendsto_slope_left_right] at h
  obtain ⟨hl,hr⟩:=h
  rw [slope_fun_def_field,Metric.tendsto_nhdsWithin_nhds] at hl hr
  specialize hl (1/2) (by simp)
  obtain ⟨δ,hδ,hl⟩:=hl
  specialize hl (x:=-(δ/2)) (by simp [hδ]) (by simp; grind)
  simp at hl
  rw [max_def] at hl
  simp [show 0≤δ/2 by linarith] at hl
  rw [div_self (by linarith)] at hl
  simp [dist,abs_lt] at hl
  specialize hr (1/2) (by simp)
  obtain ⟨δ,hδ,hr⟩:=hr
  specialize hr (x:=δ/2) (by simp [hδ]) (by simp; grind)
  simp at hr
  rw [max_def] at hr
  simp [show ¬(δ/2≤0) by linarith] at hr
  rw [div_div_cancel₀ (by linarith)] at hr
  simp [dist,abs_lt] at hr
  linarith

/-- Exercise 10.3.3 -/
example : ∃ f: ℝ → ℝ, StrictMono f ∧ Differentiable ℝ f ∧ deriv f 0 = 0 := by
  use fun x↦x^3
  split_ands
  . intro x y hxy
    simp
    exact Odd.pow_lt_pow (by use 1; simp) |>.mpr hxy
  . exact differentiable_pow _
  have:=hasDerivAt_pow 3 (0:ℝ)
  simp at this
  exact this.deriv

/-- Exercise 10.3.5 -/
example : ∃ (X : Set ℝ) (f : ℝ → ℝ), DifferentiableOn ℝ f X ∧
  (∀ x ∈ X, derivWithin f X x > 0) ∧ ¬ StrictMonoOn f X  := by
  refine ⟨Set.univ\{0},fun x↦(-1)/x,?_,?_,?_⟩
  . intro x hx
    simp at hx
    exact differentiableWithinAt_const _ |>.div (differentiableWithinAt_id) hx
  . intro x hx
    simp at hx
    have:=hasDerivWithinAt_const x (.univ\{0}) (-1:ℝ)
    replace:=this.div (hasDerivWithinAt_id _ _) hx
    simp at this
    have hmem:.univ\{0}∈nhds x:=by
      rw [mem_nhds_iff]
      rcases lt_trichotomy x 0 with h|h|h
      . use Set.Iio 0
        split_ands
        . intro x hx
          simp at hx ⊢
          linarith
        . exact isOpen_Iio
        simp [h]
      . subst x
        simp at hx
      use Set.Ioi 0
      split_ands
      . intro x hx; simp at hx ⊢; linarith
      . exact isOpen_Ioi
      simp [h]
    have:=this.hasDerivAt hmem
    rw [show ((fun x:ℝ↦-1)/id)=fun x↦-1/x by ext; simp] at this
    rw [derivWithin_of_mem_nhds hmem,this.deriv]
    simp
    exact pow_two_pos_of_ne_zero hx
  intro h
  specialize h (a:=-1) (by simp) (b:=1) (by simp) (by simp)
  simp at h
  linarith

end Chapter10
