import Mathlib.Tactic
import Analysis.Section_5_5
import Analysis.Section_5_epilogue

/-!
# Analysis I, Section 6.2: The extended real number system

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Some API for Mathlib's extended reals {name}`EReal`, particularly with regard to the supremum
  operation {name}`sSup` and infimum operation {name}`sInf`.

-/

open EReal

/-- Definition 6.2.1 -/
theorem EReal.def (x:EReal) : (∃ (y:Real), y = x) ∨ x = ⊤ ∨ x = ⊥ := by
  revert x
  simp [EReal.forall]

theorem EReal.real_neq_infty (x:ℝ) : (x:EReal) ≠ ⊤ := coe_ne_top _

theorem EReal.real_neq_neg_infty (x:ℝ) : (x:EReal) ≠ ⊥ := coe_ne_bot _

theorem EReal.infty_neq_neg_infty : (⊤:EReal) ≠ (⊥:EReal) := add_top_iff_ne_bot.mp rfl

abbrev EReal.IsFinite (x:EReal) : Prop := ∃ (y:Real), y = x

abbrev EReal.IsInfinite (x:EReal) : Prop := x = ⊤ ∨ x = ⊥

theorem EReal.infinite_iff_not_finite (x:EReal): x.IsInfinite ↔ ¬ x.IsFinite := by
  obtain ⟨ y, rfl ⟩ | rfl | rfl := EReal.def x <;> simp [IsFinite, IsInfinite]

/-- Definition 6.2.2 (Negation of extended reals) -/
theorem EReal.neg_of_real (x:Real) : -(x:EReal) = (-x:ℝ) := rfl

#check EReal.neg_top
#check EReal.neg_bot

/-- Definition 6.2.3 (Ordering of extended reals) -/
theorem EReal.le_iff (x y:EReal) :
    x ≤ y ↔ (∃ (x' y':Real), x = x' ∧ y = y' ∧ x' ≤ y') ∨ y = ⊤ ∨ x = ⊥ := by
  obtain ⟨ x', rfl ⟩ | rfl | rfl := EReal.def x <;> obtain ⟨ y', rfl ⟩ | rfl | rfl := EReal.def y <;> simp <;> tauto

/-- Definition 6.2.3 (Ordering of extended reals) -/
theorem EReal.lt_iff (x y:EReal) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne

#check EReal.coe_lt_coe_iff

/-- Examples 6.2.4 -/
example : (3:EReal) ≤ (5:EReal) := by rw [le_iff]; left; use (3:ℝ), (5:ℝ); norm_cast


/-- Examples 6.2.4 -/
example : (3:EReal) < ⊤ := by rw [lt_iff]; exact ⟨le_top, real_neq_infty 3⟩


/-- Examples 6.2.4 -/
example : (⊥:EReal) < ⊤ := bot_lt_top


/-- Examples 6.2.4 -/
example : ¬ (3:EReal) ≤ ⊥ := by
  by_contra h
  simp at h
  exact real_neq_neg_infty 3 h

#check instCompleteLinearOrderEReal

/-- Proposition 6.2.5(a) / Exercise 6.2.1 -/
theorem EReal.refl (x:EReal) : x ≤ x := by grind

/-- Proposition 6.2.5(b) / Exercise 6.2.1 -/
theorem EReal.trichotomy (x y:EReal) : x < y ∨ x = y ∨ x > y := by grind

/-- Proposition 6.2.5(b') / Exercise 6.2.1 -/
theorem EReal.not_lt_and_eq (x y:EReal) : ¬ (x < y ∧ x = y) := by grind

/-- Proposition 6.2.5(b'') / Exercise 6.2.1 -/
theorem EReal.not_gt_and_eq (x y:EReal) : ¬ (x > y ∧ x = y) := by grind

/-- Proposition 6.2.5(b''') / Exercise 6.2.1 -/
theorem EReal.not_lt_and_gt (x y:EReal) : ¬ (x < y ∧ x > y) := by grind

/-- Proposition 6.2.5(c) / Exercise 6.2.1 -/
theorem EReal.trans {x y z:EReal} (hxy : x ≤ y) (hyz: y ≤ z) : x ≤ z := by grind

/-- Proposition 6.2.5(d) / Exercise 6.2.1 -/
theorem EReal.neg_of_lt {x y:EReal} (hxy : x ≤ y): -y ≤ -x := by
  by_cases hx:x.IsFinite
  . choose x hx using hx
    by_cases hy:y.IsFinite
    . choose y hy using hy
      rw [hx.symm,hy.symm] at hxy ⊢
      simp
      exact_mod_cast hxy
    rw [←infinite_iff_not_finite] at hy
    rcases hy with hy|hy
    . rw [hy,neg_top]
      exact bot_le
    rw [hx.symm,hy,le_bot_iff] at hxy
    exfalso
    exact real_neq_neg_infty x hxy
  rw [←infinite_iff_not_finite] at hx
  rcases hx with hx|hx
  . rw [hx] at hxy
    have:=top_le_iff.mp hxy
    rw [this,hx]
    simp
    rfl
  rw [hx,neg_bot]
  exact le_top

/-- Definition 6.2.6 -/
theorem EReal.sup_of_bounded_nonempty {E: Set ℝ} (hbound: BddAbove E) (hnon: E.Nonempty) :
    sSup ((fun (x:ℝ) ↦ (x:EReal)) '' E) = sSup E := calc
  _ = sSup
      ((fun (x:WithTop ℝ) ↦ (x:WithBot (WithTop ℝ))) '' ((fun (x:ℝ) ↦ (x:WithTop ℝ)) '' E)) := by
    rw [←Set.image_comp]; congr
  _ = sSup ((fun (x:ℝ) ↦ (x:WithTop ℝ)) '' E) := by
    symm; apply WithBot.coe_sSup'
    . simp [hnon]
    exact WithTop.coe_mono.map_bddAbove hbound
  _ = ((sSup E : ℝ) : WithTop ℝ) := by congr; symm; exact WithTop.coe_sSup' hbound
  _ = _ := rfl

/-- Definition 6.2.6 -/
theorem EReal.sup_of_unbounded_nonempty {E: Set ℝ} (hunbound: ¬ BddAbove E) (hnon: E.Nonempty) :
    sSup ((fun (x:ℝ) ↦ (x:EReal)) '' E) = ⊤ := by
  erw [sSup_eq_top]
  intro b hb
  obtain ⟨ y, rfl ⟩ | rfl | rfl := EReal.def b
  . simp; contrapose! hunbound; exact ⟨ y, hunbound ⟩
  . exact absurd hb (lt_irrefl _)
  exact ⟨↑hnon.choose, Set.mem_image_of_mem _ hnon.choose_spec, bot_lt_coe _⟩

/-- Definition 6.2.6 -/
theorem EReal.sup_of_empty : sSup (∅:Set EReal) = ⊥ := sSup_empty

/-- Definition 6.2.6 -/
theorem EReal.sup_of_infty_mem {E: Set EReal} (hE: ⊤ ∈ E) : sSup E = ⊤ := csSup_eq_top_of_top_mem hE

/-- Definition 6.2.6 -/
theorem EReal.sup_of_neg_infty_mem {E: Set EReal} : sSup E = sSup (E \ {⊥}) := (sSup_diff_singleton_bot _).symm

theorem EReal.inf_eq_neg_sup (E: Set EReal) : sInf E = - sSup (-E) := by
  simp_rw [←isGLB_iff_sInf_eq, isGLB_iff_le_iff, EReal.le_neg]
  intro b
  simp [lowerBounds]

/-- Example 6.2.7 -/
abbrev Example_6_2_7 : Set EReal := { x | ∃ n:ℕ, x = -((n+1):EReal)} ∪ {⊥}

example : sSup Example_6_2_7 = -1 := by
  rw [EReal.sup_of_neg_infty_mem]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro x hx
    simp at hx
    choose n hn using hx.1
    rw [hn]
    simp
    have:1≤n+1:=by omega
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=-1) (by
    simp
    refine ⟨by use 0; simp,?_⟩
    exact real_neq_infty 1
  )
  exact ha

example : sInf Example_6_2_7 = ⊥ := by
  rw [EReal.inf_eq_neg_sup]
  have:sSup (-Example_6_2_7)=⊤:=by
    apply isLUB_iff_sSup_eq.mp
    constructor
    . intro x hx
      exact le_top
    intro a ha
    by_contra
    simp at this
    by_cases h:IsFinite a
    . choose x hx using h
      choose n hn using exists_nat_gt x
      have ha:=ha (a:=n+1) (by
        simp
        right
        use n
      )
      rw [hx.symm] at ha
      have:n+1≤x:=mod_cast ha
      linarith
    rw [←infinite_iff_not_finite] at h
    rcases h with h|h
    . rw [h] at this
      simp at this
    rw [h] at ha
    have ha:=ha (a:=1) (by simp; right; use 0; simp)
    simp at ha
    exact real_neq_neg_infty 1 ha
  have:=congrArg (fun x↦-x) this
  simp only at this
  rw [neg_top] at this
  exact this

/-- Example 6.2.8 -/
abbrev Example_6_2_8 : Set EReal := { x | ∃ n:ℕ, x = (1 - (10:ℝ)^(-(n:ℤ)-1):Real)}

example : sInf Example_6_2_8 = (0.9:ℝ) := by
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    rw [hn]
    have:(10:ℝ)^(-n-1:ℤ)≤10^(-1:ℤ):=by
      gcongr <;> grind
    rw [show (10:ℝ)^(-1:ℤ)=0.1 by norm_num] at this
    have:1-(10:ℝ)^(-n-1:ℤ)≥0.9:=by linarith
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=(0.9:ℝ)) (by
    simp
    use 0
    simp
    have:0.9=1-(10:ℝ)⁻¹:=by norm_num
    exact_mod_cast this
  )
  exact ha

example : sSup Example_6_2_8 = 1 := by
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    rw [hn]
    have:1-((10:ℝ)^(-n-1:ℤ))≤1:=by simp; exact zpow_nonneg (by simp) _
    exact_mod_cast this
  intro a ha
  by_contra h1
  simp at h1
  by_cases h:IsFinite a
  . choose x hx using h
    rw [hx.symm] at h1
    have h1:x<1:=mod_cast h1
    choose n hn using exists_nat_gt (1/(1-x))
    have ha:=ha (a:=1-((10:ℝ)^(-n-1:ℤ):ℝ)) (by
      simp
      use n
    )
    rw [hx.symm] at ha
    have:1-(10:ℝ)^(-n-1:ℤ)≤x:=mod_cast ha
    have:(10:ℝ)^(-n-1:ℤ)<1-x:=by
      rw [show (-n-1:ℤ)=-(n+1:ℕ) by simp; ring,zpow_neg]
      have:1-x>0:=by linarith
      field_simp at hn ⊢
      rw [zpow_natCast]
      have:∀n,10^(n+1)≥n:=by
        intro n
        induction n with
        | zero=>simp
        | succ n ih=>
          rw [pow_succ]
          grind
      have:=this n
      have:(10:ℝ)^(n+1)≥n:=mod_cast this
      nlinarith
    linarith
  rw [←infinite_iff_not_finite] at h
  rcases h with h|h
  . rw [h] at h1
    exact not_top_lt h1
  rw [h] at ha
  have ha:=ha (a:=1-((10:ℝ)^(-1:ℤ):ℝ)) (by
    simp
    use 0
    simp
  )
  simp at ha
  exact real_neq_neg_infty _ ha

/-- Example 6.2.9 -/
abbrev Example_6_2_9 : Set EReal := { x | ∃ n:ℕ, x = n+1}

example : sInf Example_6_2_9 = 1 := by
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    rw [hn]
    have:1≤n+1:=by omega
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=1) (by
    simp
    use 0
    simp
  )
  exact ha

example : sSup Example_6_2_9 = ⊤ := by
  erw [sSup_eq_top]
  intro b hb
  by_cases h:IsFinite b
  . choose x hx using h
    choose n hn using exists_nat_gt x
    use n+1
    constructor
    . simp
      use n
    rw [hx.symm]
    have:x<n+1:=by linarith
    exact_mod_cast this
  rw [←infinite_iff_not_finite] at h
  rcases h with h|h
  . rw [h] at hb
    exfalso
    exact not_top_lt hb
  use 1
  constructor
  . simp
    use 0
    simp
  rw [h]
  exact bot_lt_coe 1

example : sInf (∅ : Set EReal) = ⊤ := by
  erw [sInf_eq_top]
  intro a ha
  simp at ha

example (E: Set EReal) : sSup E < sInf E ↔ E = ∅ := by
  constructor
  . intro h
    by_contra
    choose a ha using Set.nonempty_iff_ne_empty.mpr this
    have hs:=le_sSup ha
    have hi:=sInf_le ha
    have:=le_trans hi hs
    rw [←not_le] at h
    exact h this
  intro h
  have:sInf E=⊤:=by
    erw [h,sInf_eq_top]
    intro a ha
    simp at ha
  rw [this]
  have:sSup E=⊥:=by
    erw [h,sSup_eq_bot]
    intro a ha
    simp at ha
  rw [this]
  exact bot_lt_top

/-- Theorem 6.2.11 (a) / Exercise 6.2.2 -/
theorem EReal.mem_le_sup (E: Set EReal) {x:EReal} (hx: x ∈ E) : x ≤ sSup E := by
  exact le_sSup hx

/-- Theorem 6.2.11 (a') / Exercise 6.2.2 -/
theorem EReal.mem_ge_inf (E: Set EReal) {x:EReal} (hx: x ∈ E) : sInf E ≤ x := by
  exact sInf_le hx

/-- Theorem 6.2.11 (b) / Exercise 6.2.2 -/
theorem EReal.sup_le_upper (E: Set EReal) {M:EReal} (hM: M ∈ upperBounds E) : sSup E ≤ M := by
  set x:=sSup E
  have:=isLUB_iff_sSup_eq.mpr (show sSup E=x by rfl)
  exact this.2 hM

/-- Theorem 6.2.11 (c) / Exercise 6.2.2 -/
theorem EReal.inf_ge_lower (E: Set EReal) {M:EReal} (hM: M ∈ lowerBounds E) : sInf E ≥ M := by
  set x:=sInf E
  have:=isGLB_iff_sInf_eq.mpr (show sInf E=x by rfl)
  exact this.2 hM

#check isLUB_iff_sSup_eq
#check isGLB_iff_sInf_eq

/-- Not in textbook: identify the Chapter 5 extended reals with the Mathlib {name}`EReal`.
-/
noncomputable abbrev Chapter5.ExtendedReal.toEReal (x:ExtendedReal) : EReal := match x with
  | real r => ((Real.equivR r):EReal)
  | infty => ⊤
  | neg_infty => ⊥

theorem Chapter5.ExtendedReal.coe_inj : Function.Injective toEReal := by
  intro a b h
  cases a <;> cases b
  . rfl
  . exfalso
    simp only [toEReal] at h
    symm at h
    exact real_neq_neg_infty _ h
  . exfalso
    simp only [toEReal] at h
    exact bot_ne_top h
  . exfalso
    simp only [toEReal] at h
    exact real_neq_neg_infty _ h
  . simp only [toEReal] at h
    simp only [EReal.coe_eq_coe_iff] at h
    have:=Real.equivR.injective h
    congr
  . exfalso
    simp only [toEReal] at h
    exact real_neq_infty _ h
  . exfalso
    simp only [toEReal] at h
    exact bot_ne_top h.symm
  . exfalso
    simp only [toEReal] at h
    exact real_neq_infty _ h.symm
  . rfl
theorem Chapter5.ExtendedReal.coe_surj : Function.Surjective toEReal := by
  intro x
  cases x with
  | bot=>
    use neg_infty
  | coe x=>
    use Real.equivR.symm x
    rw [toEReal,Real.equivR.apply_symm_apply]
  | top=>
    use infty

noncomputable abbrev Chapter5.ExtendedReal.equivEReal : Chapter5.ExtendedReal ≃ EReal where
  toFun := toEReal
  invFun := Function.surjInv ExtendedReal.coe_surj
  left_inv x := by
    apply ExtendedReal.coe_inj
    rw [Function.surjInv_eq ExtendedReal.coe_surj]
  right_inv := Function.surjInv_eq ExtendedReal.coe_surj
