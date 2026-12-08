import Mathlib.Tactic
import Analysis.Section_9_3
import Analysis.Section_9_4
import Analysis.Section_10_1

/-!
# Analysis I, Section 10.4: Inverse functions and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The inverse function theorem.

-/

open Chapter9
namespace Chapter10

/-- Lemma 10.4.1 -/
theorem _root_.HasDerivWithinAt.of_inverse {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀ f'x₀ g'y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  g'y₀ * f'x₀ = 1 := by
  -- This proof is written to follow the structure of the original text.
  have h1 : HasDerivWithinAt id (g'y₀ * f'x₀) X x₀ := by
    apply (hf.of_comp hfx₀ hfXY _).congr _ (hgf _ hx₀).symm <;> grind
  observe h2 : HasDerivWithinAt id 1 X x₀
  solve_by_elim [derivative_unique]

theorem _root_.HasDerivWithinAt.of_inverse' {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀ f'x₀ g'y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  g'y₀ = 1/f'x₀ :=
    eq_one_div_of_mul_eq_one_left (hf.of_inverse hfXY hgf hx₀ hfx₀ hcluster hg)

theorem _root_.HasDerivWithinAt.of_inverse_of_zero_deriv {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgf: ∀ x ∈ X, g (f x) = x)
  {x₀ y₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀)
  (hcluster: ClusterPt x₀ (.principal (X \ {x₀})))
  (hf: HasDerivWithinAt f 0 X x₀) :
  ¬ DifferentiableWithinAt ℝ g Y y₀ := by
  by_contra this; rw [DifferentiableWithinAt.iff] at this; choose _ hg using this
  apply hf.of_inverse at hg <;> grind

example : ¬ DifferentiableWithinAt ℝ (fun x:ℝ ↦ x^(1/3:ℝ)) (.Ici 0) 0 := by
  apply HasDerivWithinAt.of_inverse_of_zero_deriv (X:=.Ici 0) (f:=fun x↦x^3) (by
    intro x hx
    simp at hx ⊢
    exact Odd.pow_nonneg_iff (by use 1; simp) |>.mpr hx
  ) (by
    intro x hx
    simp at hx ⊢
    rw [←Real.rpow_natCast,←Real.rpow_mul hx]
    simp
  ) (x₀:=0) (by simp) (by simp) (by
    rw [←mem_closure_iff_clusterPt]
    simp
  ) (by convert hasDerivWithinAt_pow 3 _ using 1; simp)

/-- Theorem 10.4.2 (Inverse function theorem) -/
theorem inverse_function_theorem {X Y: Set ℝ} {f: ℝ → ℝ} {g:ℝ → ℝ}
  (hfXY: ∀ x ∈ X, f x ∈ Y) (hgYX: ∀ y ∈ Y, g y ∈ X)
  (hgf: ∀ x ∈ X, g (f x) = x) (hfg: ∀ y ∈ Y, f (g y) = y)
  {x₀ y₀ f'x₀: ℝ} (hx₀: x₀ ∈ X) (hfx₀: f x₀ = y₀) (hne : f'x₀ ≠ 0)
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: ContinuousWithinAt g Y y₀) :
    HasDerivWithinAt g (1/f'x₀) Y y₀ := by
    -- This proof is written to follow the structure of the original text.
    rw [HasDerivWithinAt.iff, ←Convergesto.iff, Convergesto.iff_conv _ _]
    intro y hy hconv
    set x : ℕ → ℝ := fun n ↦ g (y n)
    have hy' : ∀ n, y n ∈ Y := by aesop
    have hy₀: y₀ ∈ Y := by aesop
    have hx : ∀ n, x n ∈ X \ {x₀}:= by
      intro n
      specialize hy n
      simp [x,hgYX _ (hy.1)]
      intro h
      specialize hfg _ hy.1
      rw [h,hfx₀] at hfg
      exact hy.2 hfg.symm
    replace hconv := hconv.comp_of_continuous hg hy'
    have hgy₀ : g y₀ = x₀ := by aesop
    rw [HasDerivWithinAt.iff, ←Convergesto.iff, Convergesto.iff_conv _ _] at hf
    convert (hf _ hx _).inv₀ _ using 2 with n <;> grind

/-- Exercise 10.4.1(a) -/
theorem continuousOn_root {n:ℕ} : ContinuousOn (fun x:ℝ ↦ x^(1/(n:ℝ))) (.Ioi 0) := by
  intro x hx
  simp at hx
  have:=Real.continuousAt_rpow_const x (1/n) (by left; linarith)
  exact this.continuousWithinAt

/-- Exercise 10.4.1(b) -/
theorem hasDerivWithinAt_root {n:ℕ} {x:ℝ} (hx: x ∈ Set.Ioi 0) : HasDerivWithinAt (fun x:ℝ ↦ x^(1/(n:ℝ)))
  ((n:ℝ)⁻¹ * x^((n:ℝ)⁻¹-1)) (.Ioi 0) x := by
  by_cases h:n=0
  . subst n
    simp
    exact hasDerivWithinAt_const _ _ _
  convert inverse_function_theorem (X:=.Ioi 0) (f:=fun x↦x^n) (by
    intro x hx
    simp at hx ⊢
    exact pow_pos hx _
  ) (by
    intro y hy
    simp at hy ⊢
    exact Real.rpow_pos_of_pos hy _
  ) (by
    intro x hx
    simp at hx ⊢
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    field_simp
    simp
  ) (by
    intro y hy
    simp at hy ⊢
    rw [←Real.rpow_natCast,←Real.rpow_mul hy.le]
    field_simp
    simp
  ) (x₀:=x^(1/n:ℝ)) (by simp at hx ⊢; exact Real.rpow_pos_of_pos hx _) (by
    simp
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    field_simp
    simp
  ) (f'x₀:=n*x^((n-1:ℕ)/n:ℝ)) (by
    simp [h]
    simp at hx
    have:=Real.rpow_pos_of_pos hx ((n-1:ℕ)/n:ℝ)
    linarith
  ) (by
    convert hasDerivWithinAt_pow n _ using 1
    simp at hx
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    field_simp
  ) (continuousOn_root.continuousWithinAt hx) using 1
  field_simp
  simp at hx
  rw [Nat.cast_sub (by omega)]
  have:=Real.rpow_pos_of_pos hx ((n-1)/n:ℝ)
  field_simp
  simp
  rw [←Real.rpow_add hx]
  ring_nf
  simp

/-- Exercise 10.4.2(a) -/
theorem hasDerivWithinAt_rpow (q:ℚ) {x:ℝ} (hx: x ∈ Set.Ioi 0) :
  HasDerivWithinAt (fun x:ℝ ↦ x^(q:ℝ)) (q * x^(q-1:ℝ)) (.Ioi 0) x := by
  have hq:q.num/q.den=(q:ℝ):=mod_cast Rat.num_div_den q
  simp at hx
  have:=(hasDerivWithinAt_root (n:=q.den) hx).of_comp
    (X:=.Ioi 0) (Y:=.Ioi 0) (x₀:=x) (y₀:=x^(1/q.den:ℝ)) (by simp) (by
      intro x hx
      simp at hx ⊢
      exact Real.rpow_pos_of_pos hx _
    ) (
      hasDerivWithinAt_zpow q.num (x^(1/q.den:ℝ)) (by
        left
        have:=Real.rpow_pos_of_pos hx (1/q.den:ℝ)
        linarith
      ) (.Ioi 0)
    )
  convert this.congr (by
    intro x hx
    simp at hx ⊢
    rw [←Real.rpow_intCast,←Real.rpow_mul hx.le,mul_comm,←div_eq_mul_inv,hq]
  ) (by
    simp
    rw [←Real.rpow_intCast,←Real.rpow_mul hx.le,mul_comm,←div_eq_mul_inv,hq]
  ) using 1
  field_simp at hq ⊢
  rw [hq]
  field_simp
  by_cases h:q=0
  . subst q
    simp
  field_simp
  rw [←Real.rpow_intCast,←Real.rpow_mul hx.le,←Real.rpow_add hx]
  congr
  field_simp
  simp
  rw [hq]
  ring

/-- Exercise 10.4.2(b) -/
theorem rpow_slope_rat (q:ℚ) : (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^(q:ℝ)-1)/(x-1)) (nhds q) := by
  have:=hasDerivWithinAt_rpow q (x:=1) (by simp)
  rw [HasDerivWithinAt.iff] at this
  convert this
  . simp
  simp

/-- Exercise 10.4.3(a) -/
theorem rpow_slope (α:ℝ) : (nhdsWithin 1 (.Ioi 0 \ {1})).Tendsto (fun x:ℝ ↦ (x^α-1^α)/(x-1)) (nhds α) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r,hr⟩:=exists_rat_btwn (show α<α+ε/2 by linarith)
  obtain ⟨l,hl⟩:=exists_rat_btwn (show α-ε/2<α by linarith)
  have hdr:=rpow_slope_rat r
  have hdl:=rpow_slope_rat l
  rw [Metric.tendsto_nhdsWithin_nhds] at hdr hdl
  specialize hdr (ε/2) (by linarith)
  specialize hdl (ε/2) (by linarith)
  obtain ⟨δ₀,hδ₀,hdr⟩:=hdr
  obtain ⟨δ₁,hδ₁,hdl⟩:=hdl
  refine ⟨min δ₀ δ₁,by simp [hδ₀,hδ₁],?_⟩
  intro x hx hd
  simp at hd
  specialize hdr hx hd.1
  specialize hdl hx hd.2
  simp at hx
  simp [dist,abs_lt] at hdr hdl ⊢
  rcases lt_trichotomy x 1 with h|h|h
  . have:(x^α-1)/(x-1)>(x^(l:ℝ)-1)/(x-1):=by
      apply div_lt_div_of_neg_of_lt (by linarith)
      simp
      exact Real.rpow_lt_rpow_left_iff_of_base_lt_one hx.1 h |>.mpr hl.2
    have:(x^α-1)/(x-1)<(x^(r:ℝ)-1)/(x-1):=by
      apply div_lt_div_of_neg_of_lt (by linarith)
      simp
      exact Real.rpow_lt_rpow_left_iff_of_base_lt_one hx.1 h |>.mpr hr.1
    split_ands <;> linarith
  . subst x; simp at hx
  have:(x^α-1)/(x-1)>(x^(l:ℝ)-1)/(x-1):=by
    apply div_lt_div_iff_of_pos_right (by linarith) |>.mpr
    simp
    exact Real.rpow_lt_rpow_left_iff h |>.mpr hl.2
  have:(x^α-1)/(x-1)<(x^(r:ℝ)-1)/(x-1):=by
    apply div_lt_div_iff_of_pos_right (by linarith) |>.mpr
    simp
    exact Real.rpow_lt_rpow_left_iff h |>.mpr hr.1
  split_ands <;> linarith

/-- Exercise 10.4.3(b) -/
example (α:ℝ) {x:ℝ} (hx: x ∈ Set.Ioi 0) : HasDerivWithinAt (fun x:ℝ ↦ x^α) (α * x^(α-1)) (.Ioi 0) x := by
  rw [HasDerivWithinAt.iff]
  simp at hx
  apply Filter.Tendsto.congr' (f₁:=x^(α-1)•fun x'↦((x'/x)^α-1)/((x'/x)-1)) (by
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    simp at hx'
    simp
    have:x'-x≠0:=by grind
    field_simp
    rw [←Real.rpow_add_one (by linarith),mul_sub_left_distrib]
    simp
    rw [←Real.mul_rpow (by linarith) (by field_simp; linarith)]
    field_simp
  )
  convert Filter.Tendsto.const_smul (a:=α) (c:=x^(α-1)) _ using 1
  . simp; ring
  have h:=rpow_slope α
  convert h.comp (f:=fun x'↦x'/x) (x:=nhdsWithin x (.Ioi 0\{x})) (by
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨x*ε,by simp [hx,hε],?_⟩
    intro x' hx' hd
    simp [dist] at hx' hd
    constructor
    . simp [hx',hx]
      field_simp
      exact hx'.2
    simp [dist]
    rw [show x'/x-1=(x'-x)/x by field_simp,abs_div,abs_of_nonneg hx.le]
    field_simp
    exact hd
  ) using 1
  ext x'
  simp

end Chapter10
