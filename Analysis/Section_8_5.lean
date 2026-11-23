import Mathlib.Tactic
import Analysis.Section_8_4

set_option doc.verso.suggestions false
set_option linter.unusedVariables false

/-!
# Analysis I, Section 8.5: Ordered sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of {name}`PartialOrder`, {name}`LinearOrder`, and {name}`WellFoundedLT`, with some API.
- Strong induction.
- Zorn's lemma.

-/

namespace Chapter8

/-- Definition 8.5.1 - Here we just review the Mathlib {name}`PartialOrder` class. -/

example {X:Type} [PartialOrder X] (x:X) : x ≤ x := le_refl x
example {X:Type} [PartialOrder X] {x y:X} (h₁: x ≤ y) (h₂: y ≤ x) : x = y := antisymm h₁ h₂
example {X:Type} [PartialOrder X] {x y z:X} (h₁: x ≤ y) (h₂: y ≤ z) : x ≤ z := le_trans h₁ h₂
example {X:Type} [PartialOrder X] (x y:X) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne

@[implicit_reducible] def PartialOrder.mk {X:Type} [LE X]
  (hrefl: ∀ x:X, x ≤ x)
  (hantisymm: ∀ x y:X, x ≤ y → y ≤ x → x = y)
  (htrans: ∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) : PartialOrder X :=
{
  le := (· ≤ ·)
  le_refl := hrefl
  le_antisymm := hantisymm
  le_trans := htrans
}

example {X:Type} : PartialOrder (Set X) := by infer_instance
example {X:Type} (A B: Set X) : A ≤ B ↔ A ⊆ B := by rfl

/-- Definition 8.5.3.  Here we just review the Mathlib {name}`LinearOrder` class. -/
example {X:Type} [LinearOrder X] : PartialOrder X := by infer_instance
def IsTotal (X:Type) [PartialOrder X] : Prop := ∀ x y:X, x ≤ y ∨ y ≤ x
example {X:Type} [LinearOrder X] : IsTotal X := le_total

open Classical in
@[implicit_reducible] noncomputable def LinearOrder.mk {X:Type} [PartialOrder X]
  (htotal: IsTotal X) : LinearOrder X :=
{
   le_total := htotal
   toDecidableLE := decRel LE.le
}

/- Examples 8.5.4 -/
#check (inferInstance : LinearOrder ℕ)
#check (inferInstance : LinearOrder ℚ)
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : LinearOrder EReal)


@[implicit_reducible] noncomputable def LinearOrder.subtype {X:Type} [LinearOrder X] (A: Set X) : LinearOrder A :=
LinearOrder.mk (by
  intro x y
  have:=le_total (x:X) y
  grind
  )

theorem IsTotal.subtype {X:Type} [PartialOrder X] {A: Set X} (hA: IsTotal X) : IsTotal A := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA x y; simp_all

theorem IsTotal.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) (hAB: B ⊆ A) : IsTotal B := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA ⟨ x, hAB hx ⟩ ⟨ y, hAB hy ⟩; simp_all

abbrev X_8_5_4 : Set (Set ℕ) := { {1,2}, {2}, {2,3}, {2,3,4}, {5} }
example : ¬ IsTotal X_8_5_4 := by
  intro h
  have:=h (⟨{2},by simp⟩:X_8_5_4) ⟨{5},by simp⟩
  simp at this

/-- Definition 8.5.5 (Maximal and minimal elements).  Here we use Mathlib's {name}`IsMax` and {name}`IsMin`. -/
theorem IsMax.iff {X:Type} [PartialOrder X] (x:X) :
  IsMax x ↔ ¬ ∃ y, x < y := by rw [isMax_iff_forall_not_lt]; grind

theorem IsMin.iff {X:Type} [PartialOrder X] (x:X) :
  IsMin x ↔ ¬ ∃ y, x > y := by rw [isMin_iff_forall_not_lt]; grind

/-- Examples 8.5.6 -/
example : IsMin (⟨ {2}, by aesop ⟩ : X_8_5_4) := by
  rw [IsMin.iff]
  simp
  grind
example : IsMax (⟨ {1,2}, by aesop ⟩ : X_8_5_4) := by
  rw [IsMax.iff]
  simp
  split_ands <;> try grind
  . intro h
    have:=h.1 (by left; rfl)
    simp at this
  intro h
  have:=h.1 (by left; rfl)
  simp at this
example : IsMax (⟨ {2,3,4}, by aesop ⟩ : X_8_5_4) := by
  rw [IsMax.iff]
  simp
  split_ands <;> try grind
example : IsMin (⟨ {5}, by aesop ⟩ : X_8_5_4) ∧ IsMax (⟨ {5}, by aesop ⟩ : X_8_5_4) := by
  constructor
  . rw [IsMin.iff]
    simp
    grind
  rw [IsMax.iff]
  simp
  grind
example : ¬ IsMin (⟨ {2,3}, by aesop ⟩ : X_8_5_4) ∧ ¬ IsMax (⟨ {2,3}, by aesop ⟩ : X_8_5_4) := by
  constructor
  . rw [IsMin.iff]
    simp
    grind
  rw [IsMax.iff]
  simp
  grind

/-- Example 8.5.7 -/
example : IsMin (0:ℕ) := by
  rw [IsMin.iff]
  simp
example (n:ℕ) : ¬ IsMax n := by
  rw [IsMax.iff]
  simp
  use n+1
  simp
example (n:ℤ): ¬ IsMin n ∧ ¬ IsMax n := by
  simp

/-- Definition 8.5.8.  We use `[LinearOrder X] [WellFoundedLT X]` to describe well-ordered sets. -/
theorem WellFoundedLT.iff (X:Type) [LinearOrder X] :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := by
  unfold WellFoundedLT IsMin
  rw [isWellFounded_iff, WellFounded.wellFounded_iff_has_min]
  peel with A hA; constructor
  . intro ⟨ x, hxA, h ⟩; use ⟨ x, hxA ⟩; intro ⟨ y, hy ⟩ this; specialize h y hy
    simp at *; order
  intro ⟨ ⟨ x, hx ⟩, h ⟩; refine ⟨ _, hx, ?_ ⟩; intro y hy; specialize h (b := ⟨ _, hy ⟩)
  simp at h; contrapose! h; simp [h]; order

theorem WellFoundedLT.iff' {X:Type} [PartialOrder X] (h: IsTotal X) :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := @iff X (LinearOrder.mk h)

/-- Example 8.5.9 -/
example : WellFoundedLT ℕ := by
  rw [WellFoundedLT.iff]
  intro A hA; use ⟨ _, (Nat.min_spec hA).1 ⟩
  simp [IsMin]; grind [Nat.min_spec]

/-- Exercise 8.1.2 -/
example : ¬ WellFoundedLT ℤ := by
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ (by simp)
  choose x hx using h
  rw [IsMin.iff] at hx
  apply hx
  use ⟨x-1,by simp⟩
  apply Subtype.coe_lt_coe.mp
  simp
example : ¬ WellFoundedLT ℚ := by
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ (by simp)
  choose x hx using h
  rw [IsMin.iff] at hx
  apply hx
  use ⟨x-1,by simp⟩
  apply Subtype.coe_lt_coe.mp
  simp
example : ¬ WellFoundedLT ℝ := by
  rw [WellFoundedLT.iff]
  intro h
  specialize h .univ (by simp)
  choose x hx using h
  rw [IsMin.iff] at hx
  apply hx
  use ⟨x-1,by simp⟩
  apply Subtype.coe_lt_coe.mp
  simp

/-- Exercise 8.5.8 (i) -/
theorem IsMax.ofFinite {X:Type} [LinearOrder X] [Finite X] [Nonempty X] : ∃ x:X, IsMax x := by
  let A:Finset X:=.univ
  use A.max' (by simp [A])
  rw [IsMax.iff]
  simp only [not_exists,not_lt]
  intro x
  exact Finset.le_max' _ _ (by simp [A])

/-- Exercise 8.5.8 (ii) -/
theorem IsMin.ofFinite {X:Type} [LinearOrder X] [Finite X] [Nonempty X] : ∃ x:X, IsMin x := by
  let A:Finset X:=.univ
  use A.min' (by simp [A])
  rw [IsMin.iff]
  simp only [not_exists,not_lt]
  intro x
  exact Finset.min'_le _ _ (by simp [A])

/-- Exercise 8.5.8 (iii) -/
theorem WellFoundedLT.ofFinite {X:Type} [LinearOrder X] [Finite X] : WellFoundedLT X := by
  rw [WellFoundedLT.iff]
  intro A hA
  letI:=Set.nonempty_coe_sort.mpr hA
  exact IsMin.ofFinite

example {X:Type} [LinearOrder X] [hX:WellFoundedLT X] (A: Set X) : WellFoundedLT A := by
  rw [WellFoundedLT.iff]
  intro A' hA'
  let X':=A'.image (fun a:A↦a.1)
  rw [WellFoundedLT.iff] at hX
  specialize hX A' (by simp [hA'])
  choose x hx using hX
  have:=x.2
  simp only [Set.mem_image] at this
  choose x' hx' using this
  use ⟨x',hx'.1⟩
  rw [IsMin.iff] at hx ⊢
  simp only [not_exists,not_lt] at hx ⊢
  intro y
  specialize hx ⟨y,by simp⟩
  apply Subtype.coe_le_coe.mp
  simp
  have:(x':X)≤y:=by
    rw [hx'.2]
    apply Subtype.coe_le_coe.mpr at hx
    simp at hx
    exact hx
  simp at this
  exact this

theorem WellFoundedLT.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) [hwell: WellFoundedLT A] (hAB: B ⊆ A) : WellFoundedLT B := by
  set hAlin : LinearOrder A := LinearOrder.mk hA
  set hBlin : LinearOrder B := LinearOrder.mk (hA.subset hAB)
  rw [iff' hA] at hwell; rw [iff' (hA.subset hAB)]; intro C hC
  have ⟨ ⟨ ⟨ x, hx ⟩, hx' ⟩, hmin ⟩ := hwell ((B.embeddingOfSubset _ hAB) '' C) (by aesop)
  simp at hx'; choose y hy hyC this using hx'; use ⟨ _, hyC ⟩
  simp_all [IsMin, Set.embeddingOfSubset]
  intro a ha_B ha_C
  apply hmin _ (hAB ha_B) <;> trivial

/-- Proposition 8.5.10 / Exercise 8.5.10 -/
theorem WellFoundedLT.strong_induction {X:Type} [LinearOrder X] [WellFoundedLT X] {P:X → Prop}
  (h: ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  by_contra
  simp at this
  let A:={x|¬P x}
  have hA:A.Nonempty:=by
    choose x hx using this
    use x
    simp [A,hx]
  have:=WellFoundedLT.subset (X:=X) (A:=.univ) (B:=A) (le_total) (by simp)
  rw [WellFoundedLT.iff] at this
  specialize this .univ (by
    choose x hx using hA
    use ⟨x,hx⟩
    simp
  )
  choose x hx using this
  specialize h x.1.1 (by
    intro m hm
    by_contra
    rw [IsMin.iff] at hx
    simp at hx
    specialize hx m (by simp [A,this])
    simp [←Subtype.coe_le_coe] at hx
    exact not_lt_of_ge hx hm
  )
  have:=x.1.2
  simp only [A,Set.mem_setOf] at this
  exact this h

/-- Definition 8.5.12 (Upper bounds and strict upper bounds) -/
abbrev IsUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  ∀ y ∈ A, y ≤ x

/-- Connection with Mathlib's {name}`upperBounds` -/
theorem IsUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsUpperBound A x ↔ x ∈ upperBounds A := by simp [IsUpperBound, upperBounds]

abbrev IsStrictUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  IsUpperBound A x ∧ x ∉ A

theorem IsStrictUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ ∀ y ∈ A, y < x := by
  simp [IsStrictUpperBound]
  constructor
  . intro h y hy
    have:=h.1 y hy
    apply lt_iff_le_and_ne.mpr ⟨this,_⟩
    intro hyx
    rw [hyx] at hy
    exact h.2 hy
  intro h
  constructor
  . intro y hy
    exact h y hy |>.le
  intro hx
  specialize h x hx
  simp at h

theorem IsStrictUpperBound.iff' {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ x ∈ upperBounds A \ A := by
  simp [IsStrictUpperBound, IsUpperBound.iff]

example : IsUpperBound (.Icc 1 2: Set ℝ) 2 := by
  rw [IsUpperBound.iff]
  intro a ha
  simp at ha
  exact ha.2

example : ¬ IsStrictUpperBound (.Icc 1 2: Set ℝ) 2 := by
  intro h
  rw [IsStrictUpperBound.iff] at h
  specialize h 2 (by simp)
  simp at h

example : IsStrictUpperBound (.Icc 1 2: Set ℝ) 3 := by
  rw [IsStrictUpperBound.iff]
  intro y hy
  simp at hy
  linarith

/-- A convenient way to simplify the notion of having {name}`x₀` as a minimal element. -/
theorem IsMin.iff_lowerbound {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) (x₀ : X) : (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩:Y)) ↔ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . rintro ⟨ hx₀, hmin ⟩; simp [IsMin, hx₀] at *
    peel hmin with x hx _; specialize hY ⟨ _, hx ⟩ ⟨ _, hx₀ ⟩; aesop
  intro h; use h.1; simp [IsMin]; aesop

theorem IsMin.iff_lowerbound' {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) : (∃ x₀ : Y, IsMin x₀) ↔ ∃ x₀, x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . intro ⟨ ⟨ x₀, hx₀ ⟩, hmin ⟩
    have : ∃ (hx₀ : x₀ ∈ Y), IsMin (⟨ _, hx₀ ⟩:Y) := by use hx₀
    rw [iff_lowerbound hY x₀] at this; use x₀
  intro ⟨ x₀, hx₀, hmin ⟩; choose hx₀ _ using (iff_lowerbound hY x₀).mpr ⟨ hx₀, hmin ⟩; use ⟨ _, hx₀ ⟩

/-- Exercise 8.5.11 -/
example {X:Type} [PartialOrder X] {Y Y':Set X} (hY: IsTotal Y) (hY': IsTotal Y') (hY_well: WellFoundedLT Y) (hY'_well: WellFoundedLT Y') (hYY': IsTotal (Y ∪ Y': Set X)) : WellFoundedLT (Y ∪ Y': Set X) := by
  rw [WellFoundedLT.iff' hY] at hY_well
  rw [WellFoundedLT.iff' hY'] at hY'_well
  rw [WellFoundedLT.iff' hYY']
  intro A hA
  let AY:Set Y:={y|⟨y.1,by simp⟩∈A}
  let AY':Set Y':={y|⟨y.1,by simp⟩∈A}
  by_cases hAY:AY.Nonempty
  . specialize hY_well AY hAY
    choose miny hminy using hY_well
    by_cases hAY':AY'.Nonempty
    . specialize hY'_well AY' hAY'
      choose miny' hminy' using hY'_well
      rcases hYY' ⟨miny.1.1,by simp⟩ ⟨miny'.1.1,by simp⟩ with h|h
      . rw [←Subtype.coe_le_coe] at h
        simp at h
        have:=miny.2
        simp only [AY,Set.mem_setOf] at this
        use ⟨_,this⟩
        rw [IsMin.iff] at hminy hminy' ⊢
        simp at hminy hminy' ⊢
        intro x hx hxA
        rcases hx with hx|hx
        . specialize hminy x hx (by
            simp [AY,hxA]
          )
          contrapose! hminy
          apply Subtype.coe_lt_coe.mp
          simp
          apply Subtype.coe_lt_coe.mp
          simp [hminy]
        specialize hminy' x hx (by simp [AY',hxA])
        contrapose! hminy'
        apply Subtype.coe_lt_coe.mp
        simp
        apply Subtype.coe_lt_coe.mp
        simp
        exact lt_of_lt_of_le hminy' h
      rw [←Subtype.coe_le_coe] at h
      simp at h
      have:=miny'.2
      simp only [AY',Set.mem_setOf] at this
      use ⟨_,this⟩
      rw [IsMin.iff] at hminy hminy' ⊢
      simp at hminy hminy' ⊢
      intro x hx hxA
      rcases hx with hx|hx
      . specialize hminy x hx (by
          simp [AY,hxA]
        )
        contrapose! hminy
        apply Subtype.coe_lt_coe.mp
        simp
        apply Subtype.coe_lt_coe.mp
        simp
        exact lt_of_lt_of_le hminy h
      specialize hminy' x hx (by simp [AY',hxA])
      contrapose! hminy'
      apply Subtype.coe_lt_coe.mp
      simp
      apply Subtype.coe_lt_coe.mp
      simp [hminy']
    have:=miny.2
    simp only [AY,Set.mem_setOf] at this
    use ⟨_,this⟩
    rw [IsMin.iff] at hminy ⊢
    simp at hminy ⊢
    intro x hx hxA
    rcases hx with hx|hx
    . specialize hminy x hx (by
        simp [AY,hxA]
      )
      contrapose! hminy
      apply Subtype.coe_lt_coe.mp
      simp
      apply Subtype.coe_lt_coe.mp
      simp [hminy]
    contrapose! hAY'
    use ⟨_,hx⟩
    simp [AY',hxA]
  have hAY':AY'.Nonempty:=by
    contrapose! hA
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hxA
    have:=x.2
    simp only [Set.mem_union] at this
    rcases this with h|h
    . apply hAY
      use ⟨_,h⟩
      simp [AY,hxA]
    rw [Set.eq_empty_iff_forall_notMem] at hA
    specialize hA ⟨_,h⟩
    apply hA
    simp [AY',hxA]
  specialize hY'_well AY' hAY'
  choose miny' hminy' using hY'_well
  have:=miny'.2
  simp only [AY',Set.mem_setOf] at this
  use ⟨_,this⟩
  rw [IsMin.iff] at hminy' ⊢
  simp at hminy' ⊢
  intro x hx hxA
  rcases hx with hx|hx
  . contrapose! hAY
    use ⟨_,hx⟩
    simp [AY,hxA]
  specialize hminy' x hx (by simp [AY',hxA])
  contrapose! hminy'
  apply Subtype.coe_lt_coe.mp
  simp
  apply Subtype.coe_lt_coe.mp
  simp [hminy']

set_option maxHeartbeats 2000000
/-- Lemma 8.5.14 -/
theorem WellFoundedLT.partialOrder {X:Type} [PartialOrder X] (x₀ : X) : ∃ Y : Set X, IsTotal Y ∧ WellFoundedLT Y ∧ (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩: Y)) ∧ ¬ ∃ x, IsStrictUpperBound Y x := by
  -- This proof is based on the original text with some technical simplifications.

  -- The class of well-ordered subsets `Y` of `X` that contain `x₀` as a minimal element is not named in the text,
  -- but it is convenient to give it a name (`Ω₀`) for the formalization.  Here we use `IsMin.iff_lowerbound` to
  -- simplify the notion of minimality.
  let Ω₀ := { Y : Set X | IsTotal Y ∧ WellFoundedLT Y ∧ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x}
  suffices : ∃ Y ∈ Ω₀, ¬ ∃ x, IsStrictUpperBound Y x
  . have ⟨ Y, ⟨ hY, hY'⟩, hstrict ⟩ := this; use Y, hY
    rw [IsMin.iff_lowerbound hY x₀]; tauto
  by_contra! hs
  let s : Ω₀ → X := fun Y ↦ (hs Y Y.property).choose
  replace hs (Y:Ω₀) : IsStrictUpperBound Y (s Y) := (hs Y Y.property).choose_spec

  have hpt: {x₀} ∈ Ω₀ := by
    have htotal : IsTotal ({x₀}: Set X) := by simp [IsTotal]
    let _lin : LinearOrder ({x₀}: Set X) := LinearOrder.mk htotal
    simp [Ω₀, htotal]; apply WellFoundedLT.ofFinite
  let pt : Ω₀ := ⟨ _, hpt ⟩

  -- The operation of sending a set `Y` in `Ω₀` to the smaller set `{y ∈ Y.val | y < x}`, which is also
  -- in `Ω₀` if `x ∈ Y.val \ {x₀}`, is not named explicitly in the text, but we give it a name `F` for
  -- the formalization.
  have hF {Y:Set X} (hY: Y ∈ Ω₀) {x:X} (hxy : x ∈ Y \ {x₀}) : {y ∈ Y | y < x} ∈ Ω₀ := by
    simp [Ω₀, IsTotal] at hY ⊢; choose _ hmin using hY.2.2; simp_all
    split_ands
    . convert WellFoundedLT.subset (hwell := hY.2) (B := {y ∈ Y | y < x}) _ _
      . intro ⟨ _, _ ⟩ ⟨ _, _ ⟩; simp; solve_by_elim [hY.1]
      intro _; simp; tauto
    have := hmin _ hxy.1; contrapose! hxy; order
  classical
  let F : Ω₀ → X → Ω₀ := fun Y x ↦ if hxy : x ∈ Y.val \ {x₀} then ⟨ {y ∈ (Y:Set X) | y < x}, hF Y.property hxy ⟩ else pt
  replace hF {Y : Ω₀} {x : X} (hxy : x ∈ (Y:Set X) \ {x₀}) : F Y x = { y ∈ (Y:Set X) | y < x } := by
    simp_all [F]

  -- The set `Ω` captures the notion of a `good set`.
  set Ω := { Y : Ω₀ | ∀ x ∈ (Y:Set X) \ {x₀}, x = s (F Y x) }
  have hΩ : pt ∈ Ω := by
    simp [Ω,pt]

  -- Exercise 8.5.13
  have lemma_8_5_13{Y Y':Ω} {n x:X}
      (hn:n∈(Y:Set X)∧n∈(Y':Set X))
      (ih:∀m:X,m∈(Y:Set X)→m∈(Y':Set X)→m<n→
        {y|y∈(Y:Set X)∧y≤m}={y|y∈(Y':Set X)∧y≤m})
      (hxn:x<n)
      (hxY:x∈(Y:Set X))
      :x∈(Y':Set X):=by
    by_contra hxY'
    let U:Set Y:={y|y<n∧y.1∉(Y':Set X)}
    letI hY:=Y.1.2.2.1
    letI:=LinearOrder.mk Y.1.2.1
    have:=WellFoundedLT.iff _ |>.mp hY U (by
      use ⟨x,hxY⟩
      simp [U,hxn,hxY']
    )
    obtain ⟨u,hu⟩:=this
    simp [IsMin.iff] at hu
    simp [U] at hu
    have hun:u<n:=by
      specialize hu x hxY hxn hxY'
      replace hu:=Subtype.coe_le_coe.mpr hu
      replace hu:=Subtype.coe_le_coe.mpr hu
      simp only at hu
      exact lt_of_le_of_lt hu hxn
    have hu'{u':X} (hu':u'∈(Y:Set X)∧u'<u):u'∈(Y':Set X):=by
      by_contra h
      specialize hu u' hu'.1 (hu'.2.trans hun) h
      replace hu:=Subtype.coe_le_coe.mpr hu
      replace hu:=Subtype.coe_le_coe.mpr hu
      order
    let V:Set Y':={y|∀x:{x|x∈(Y:Set X)∧x<u},x.1<y.1}
    letI hY':=Y'.1.2.2.1
    letI:=LinearOrder.mk Y'.1.2.1
    have:=WellFoundedLT.iff _ |>.mp hY' V (by
      use ⟨n,hn.2⟩
      simp [V,U]
      intro a haY hau
      exact hau.trans hun
    )
    obtain ⟨v,hv⟩:=this
    simp [IsMin.iff] at hv
    have huv:=by
      have:=v.2
      simp only [V,Set.mem_setOf] at this
      exact this
    have h:u.1.1=v.1.1:=by
      have:=Y.2
      simp only [Ω,Set.mem_setOf] at this
      have hux₀:u.1.1∈(Y:Set X)\{x₀}:=by
        simp
        intro h
        apply u.2.2
        rw [h]
        exact Y'.1.2.2.2.1
      specialize this u hux₀
      rw [this]
      replace this:=Y'.2
      simp only [Ω,Set.mem_setOf] at this
      have hvx₀:v.1.1∈(Y':Set X)\{x₀}:=by
        simp
        intro h
        rw [h] at huv
        specialize huv ⟨x₀,by
          simp [Y.1.2.2.2.1]
          have:=Y.1.2.2.2.2
          specialize this u (by simp)
          simp at hux₀
          rw [le_iff_lt_or_eq] at this
          simp [Ne.symm hux₀] at this
          exact this
        ⟩
        simp at huv
      specialize this v hvx₀
      rw [this]
      congr 1
      apply Subtype.coe_inj.mp
      rw [hF hux₀,hF hvx₀]
      ext y
      simp
      constructor
      . intro hy
        constructor
        . exact hu' hy
        specialize huv ⟨y,by simp [hy]⟩
        simp [huv]
      intro hy
      have:⟨y,hy.1⟩∉V:=by
        intro h
        specialize hv y hy.1 h
        replace hv:=Subtype.coe_le_coe.mpr hv
        replace hv:=Subtype.coe_le_coe.mpr hv
        order
      simp [V] at this
      obtain ⟨u',hu'Y,hu'u,hu'y⟩:=this
      specialize hu' ⟨hu'Y,hu'u⟩
      have hyu':(⟨y,hy.1⟩:↑↑Y')≤⟨u',hu'⟩:=by
        contrapose! hu'y
        simp at hu'y
        exact hu'y
      simp at hyu'
      simp [lt_of_le_of_lt hyu' hu'u]
      specialize ih u' hu'Y hu' (hu'u.trans hun)
      have:y∈{y|y∈(Y':Set X)∧y≤u'}:=by simp; tauto
      rw [←ih] at this
      simp at this
      tauto
    have:=u.2.2
    rw [h] at this
    simp at this
  have ex_8_5_13 {Y Y':Ω} (x:X) (h: x ∈ (Y':Set X) \ Y) : IsStrictUpperBound Y x := by
    letI hY:=Y.1.2.2.1
    letI:=LinearOrder.mk Y.1.2.1
    letI hY':=Y'.1.2.2.1
    letI:=LinearOrder.mk Y'.1.2.1
    letI:LinearOrder (Y∩Y':Set X):=LinearOrder.mk <|Y.1.2.1.subset (by simp)
    letI:WellFoundedLT (Y∩Y':Set X):=WellFoundedLT.subset Y.1.2.1 (by simp)
    have hind:∀a:(Y∩Y':Set X),{y|y∈(Y:Set X)∧y≤a}={y|y∈(Y':Set X)∧y≤a}:=by
      apply WellFoundedLT.strong_induction
      intro n ih
      ext x
      simp
      intro hxn
      rw [le_iff_eq_or_lt] at hxn
      rcases hxn with hxn|hxn
      . rw [hxn]
        simp [n.2.1,n.2.2]
      constructor
      . intro h
        exact lemma_8_5_13 ⟨n.2.1,n.2.2⟩ (by
          intro m hm1 hm2 hmn
          specialize ih ⟨m,by simp [hm1,hm2]⟩ (by apply Subtype.coe_lt_coe.mp; simp [hmn])
          simp only at ih
          exact ih
        ) hxn h
      intro h
      exact lemma_8_5_13 ⟨n.2.2,n.2.1⟩ (by
        intro m hm1 hm2 hmn
        specialize ih ⟨m,by simp [hm1,hm2]⟩ (by apply Subtype.coe_lt_coe.mp; simp [hmn])
        simp only at ih
        exact ih.symm
      ) hxn h
    have hgood:(Y∩Y':Set X)∈Ω₀:=by
      simp [Ω₀]
      split_ands
      . exact Y.1.2.1.subset (by simp)
      . infer_instance
      . exact Y.1.2.2.2.1
      . exact Y'.1.2.2.2.1
      intro x hxY hxY'
      exact Y.1.2.2.2.2 x hxY
    specialize hs ⟨(Y∩Y':Set X),hgood⟩
    set u:=s ⟨(Y∩Y':Set X),hgood⟩
    simp [IsStrictUpperBound.iff] at hs ⊢
    intro y hyY
    simp at h
    let V:Set Y':={y|∀x∈(Y∩Y':Set X),x<y.1}
    have hV{x:X} (hxY':x∈(Y':Set X)) (hxY:x∉(Y:Set X)):⟨x,hxY'⟩∈V:=by
      simp [V]
      intro y hyY hyY'
      by_contra! hyx
      have hyx:(⟨x,hxY'⟩:↑↑Y')≤⟨y,hyY'⟩:=by
        contrapose! hyx
        simp at hyx
        exact hyx
      simp at hyx
      specialize hind ⟨y,by simp [hyY,hyY']⟩
      simp at hind
      have:x∈{y'|y'∈(Y':Set X)∧y'≤y}:=by simp [hxY',hyx]
      rw [←hind] at this
      simp at this
      exact hxY this.1
    have:=WellFoundedLT.iff _ |>.mp hY' V (by use ⟨x,h.1⟩; exact hV h.1 h.2)
    obtain ⟨v,hv⟩:=this
    simp [IsMin.iff] at hv
    have hvV:=v.2
    simp only [V,Set.mem_setOf] at hvV
    have huv:u=v:=by
      have hvx₀:v.1.1∈(Y':Set X)\{x₀}:=by
        simp
        intro h
        specialize hvV x₀ (by simp [Y.1.2.2.2.1,Y'.1.2.2.2.1])
        simp [h] at hvV
      have:=Y'.2
      simp only [Ω,Set.mem_setOf] at this
      specialize this v hvx₀
      rw [this]
      simp [u]
      congr 1
      apply Subtype.coe_inj.mp
      simp
      rw [hF hvx₀]
      ext x
      simp
      constructor
      . intro h
        simp [h]
        exact hvV x (by simp [h])
      intro h
      simp [h]
      by_contra! hxY
      specialize hV h.1 hxY
      specialize hv x h.1 hV
      replace hv:=Subtype.coe_le_coe.mpr hv
      replace hv:=Subtype.coe_le_coe.mpr hv
      simp at hv
      order
    have huY':u∈(Y':Set X):=by
      rw [huv]
      simp
    specialize hv x h.1 (hV h.1 h.2)
    replace hv:=Subtype.coe_le_coe.mpr hv
    replace hv:=Subtype.coe_le_coe.mpr hv
    simp at hv
    apply lt_of_lt_of_le _ hv
    apply hvV y _
    simp [hyY]
    by_contra! hyY'
    let W:Set Y:={y|∀x∈(Y∩Y':Set X),x<y}
    have hW{x:X} (hxY:x∈(Y:Set X)) (hxY':x∉(Y':Set X)):⟨x,hxY⟩∈W:=by
      simp [W]
      intro y hyY hyY'
      by_contra! hyx
      have hyx:(⟨x,hxY⟩:↑↑Y)≤⟨y,hyY⟩:=by
        contrapose! hyx
        simp at hyx
        exact hyx
      simp at hyx
      specialize hind ⟨y,by simp [hyY,hyY']⟩
      simp at hind
      have:x∈{y'|y'∈(Y:Set X)∧y'≤y}:=by simp [hxY,hyx]
      rw [hind] at this
      simp at this
      exact hxY' this.1
    have:=WellFoundedLT.iff _ |>.mp hY W (by use ⟨y,hyY⟩; exact hW hyY hyY')
    obtain ⟨w,hw⟩:=this
    simp [IsMin.iff] at hw
    have hwW:=w.2
    simp only [W,Set.mem_setOf] at hwW
    have huw:u=w:=by
      have hwx₀:w.1.1∈(Y:Set X)\{x₀}:=by
        simp
        intro h
        specialize hwW x₀ (by simp [Y.1.2.2.2.1,Y'.1.2.2.2.1])
        simp [h] at hwW
      have:=Y.2
      simp only [Ω,Set.mem_setOf] at this
      specialize this w hwx₀
      rw [this]
      simp [u]
      congr 1
      apply Subtype.coe_inj.mp
      simp
      rw [hF hwx₀]
      ext x
      simp
      intro hxY
      constructor
      . intro hxY'
        exact hwW x (by simp [hxY,hxY'])
      intro h
      by_contra! hxY'
      specialize hW hxY hxY'
      specialize hw x hxY hW
      replace hw:=Subtype.coe_le_coe.mpr hw
      replace hw:=Subtype.coe_le_coe.mpr hw
      simp at hw
      order
    have huY:u∈(Y:Set X):=by
      rw [huw]
      simp
    specialize hs u huY huY'
    simp at hs
  have : IsTotal Ω := by
    unfold IsTotal; by_contra!; obtain ⟨ ⟨ ⟨ Y, hY1 ⟩, hY2 ⟩, ⟨ ⟨ Y', hY'1⟩, hY'2 ⟩, h1, h2 ⟩ := this
    simp_all [Set.not_subset]
    choose x₁ hx₁ hx₁' using h1; choose x₂ hx₂ hx₂' using h2
    observe h1 : IsStrictUpperBound Y x₂
    observe h2 : IsStrictUpperBound Y' x₁
    simp [IsStrictUpperBound.iff] at h1 h2
    specialize h1 _ hx₁; specialize h2 _ hx₂; order
  set Y_infty : Set X := ⋃ Y:Ω, Y
  have hmem : x₀ ∈ Y_infty := by simp [Y_infty]; use pt; grind
  have hmin {x:X} (hx: x ∈ Y_infty) : x₀ ≤ x := by
    simp only [Y_infty,Set.mem_iUnion] at hx
    choose Y hY using hx
    exact Y.1.2.2.2.2 x hY
  have htotal : IsTotal Y_infty := by
    intro ⟨ x, hx ⟩ ⟨ x', hx'⟩; simp [Y_infty] at hx hx'
    obtain ⟨ Y, ⟨ hYΩ₀, hYΩ ⟩, hxY ⟩ := hx; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx'
    specialize this ⟨ _, hYΩ ⟩ ⟨ _, hY'Ω ⟩; simp [Ω₀] at this ⊢ hYΩ₀ hY'Ω₀
    obtain this | this := this
    . replace hY'Ω₀ := hY'Ω₀.1 ⟨ _, this hxY ⟩ ⟨ _, hxY' ⟩; simpa using hY'Ω₀
    replace hYΩ₀ := hYΩ₀.1 ⟨ _, hxY ⟩ ⟨ _, this hxY' ⟩; simpa using hYΩ₀
  have hwell : WellFoundedLT Y_infty := by
    rw [iff' htotal]; intro A ⟨ ⟨a, ha⟩, haA ⟩
    simp [Y_infty] at ha; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, haY ⟩ := ha
    simp [Ω₀, iff' hYΩ₀.1] at hYΩ₀
    choose b hb hbY hbmin using hYΩ₀.2.1 {x:Y | ∃ x':A, (x:X) = x'} (by use ⟨ _, haY ⟩; simp [ha, haA])
    simp at hbY; choose hbY_infty hbA using hbY
    rw [IsMin.iff_lowerbound' (IsTotal.subtype htotal)]
    use ⟨ _, hbY_infty ⟩, hbA; intro ⟨ x, hx ⟩ hxA
    simp [Y_infty] at hx ⊢; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx
    by_cases h:x∈Y
    . rw [IsMin.iff] at hbmin
      simp at hbmin
      specialize hbmin x h hx hxA
      contrapose! hbmin
      apply Subtype.coe_lt_coe.mp
      simp only
      contrapose! hbmin
      letI:=LinearOrder.mk hYΩ₀.1
      rw [not_lt,←Subtype.coe_le_coe] at hbmin
      simp at hbmin
      exact hbmin
    specialize ex_8_5_13 (Y:=⟨⟨Y,_⟩,hYΩ⟩) (Y':=⟨⟨Y',_⟩,hY'Ω⟩) x (by simp; tauto)
    rw [IsStrictUpperBound.iff] at ex_8_5_13
    exact ex_8_5_13 b (by simp [hb]) |>.le
  have hY_inftyΩ₀ : Y_infty ∈ Ω₀ := by
    simp [Ω₀,htotal,hwell,hmem]
    intro x hx
    exact hmin hx
  set sY_infty : X := s ⟨ _, hY_inftyΩ₀ ⟩
  have hYs_total : IsTotal (Y_infty ∪ {sY_infty} : Set X) := by
    specialize hs ⟨Y_infty,hY_inftyΩ₀⟩
    rw [IsStrictUpperBound.iff] at hs
    intro ⟨x,hx⟩ ⟨x',hx'⟩
    simp at hx hx' ⊢
    rcases hx with h|h
    . rcases hx' with h'|h'
      . simp [h,h']
      right
      rw [h]
      specialize hs x' (by simp [h'])
      exact hs.le
    rcases hx' with h'|h'
    . left
      rw [h']
      specialize hs x (by simp [h])
      exact hs.le
    specialize htotal ⟨x,h⟩ ⟨x',h'⟩
    simp at htotal
    exact htotal
  have hYs_well : WellFoundedLT (Y_infty ∪ {sY_infty} : Set X) := by
    specialize hs ⟨Y_infty,hY_inftyΩ₀⟩
    rw [IsStrictUpperBound.iff] at hs
    rw [iff' hYs_total]
    intro A ⟨⟨a,ha⟩,haA⟩
    let A':Set Y_infty:={x|x.1∈(A:Set X)∧x≠sY_infty}
    by_cases h:A'.Nonempty
    . rw [WellFoundedLT.iff' htotal] at hwell
      specialize hwell A' h
      choose x hx using hwell
      use ⟨⟨x.1,by simp⟩,by
        have:=x.2.1
        simp at this
        exact this
      ⟩
      simp [IsMin.iff] at hx ⊢
      intro x' hx' hx'A
      rcases hx' with hx'|hx'
      . rw [hx']
        specialize hs x (by simp)
        apply not_lt_of_ge
        exact hs.le
      specialize hx x' hx' (by
        simp [A',hx'A]
        specialize hs x' (by simp [hx'])
        exact ne_of_lt hs
      )
      contrapose! hx
      apply Subtype.coe_lt_coe.mp
      simp
      apply Subtype.coe_lt_coe.mp
      simp [hx]
    use ⟨⟨sY_infty,by simp⟩,by
      rcases ha with ha|ha
      . contrapose! h
        use ⟨a,ha⟩
        simp [A',haA]
        specialize hs a (by simp [ha])
        exact ne_of_lt hs
      simp at ha
      grind
    ⟩
    simp [IsMin.iff]
    intro x' hx' hx'A
    rcases hx' with hx'|hx'
    . simp [hx']
    contrapose! h
    use ⟨x',hx'⟩
    simp [A',hx'A]
    specialize hs x' (by simp [hx'])
    exact ne_of_lt hs
  have hYs_mem : x₀ ∈ Y_infty ∪ {sY_infty} := by
    simp
    right
    exact hmem
  have hYs_min : ∀ x ∈ Y_infty ∪ {sY_infty}, x₀ ≤ x := by
    simp
    specialize hs ⟨Y_infty,hY_inftyΩ₀⟩
    rw [IsStrictUpperBound.iff] at hs
    constructor
    . specialize hs x₀ (by simp [hmem])
      exact hs.le
    intro x hx
    exact hmin hx
  have hYs_Ω₀ : (Y_infty ∪ {sY_infty}) ∈ Ω₀ := by
    simpa [-Set.union_singleton, Ω₀, hYs_total, hYs_well, hYs_mem]
  specialize hs ⟨ _, hY_inftyΩ₀ ⟩
  simp [IsStrictUpperBound.iff] at hs
  have hYs_Ω : ⟨ _, hYs_Ω₀ ⟩ ∈ Ω := by
    simp [Ω, -Set.mem_insert_iff, -and_imp]
    intro x hx hxx₀
    rcases hx with rfl | hx
    . unfold sY_infty; congr 1
      symm; apply Subtype.val_injective; convert hF _
      . ext; simp; constructor
        . grind
        rintro ⟨ _ | _, _ ⟩
        . order
        assumption
      simp; specialize hs (y := x₀) (by simp [hmem]); order
    have hx' := hx; simp [Y_infty] at hx'; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, hxY ⟩ := hx'
    have hYΩ' := hYΩ; simp [Ω] at hYΩ
    convert hYΩ _ hxY hxx₀ using 2
    apply Subtype.val_injective
    rw [hF, hF]
    . ext y; simp [Y_infty]; intro hyx; constructor
      . rintro (rfl | ⟨ Y', ⟨hY'Ω₀, hY'Ω⟩, hyY' ⟩)
        . specialize hs _ hx; order
        by_contra!
        specialize ex_8_5_13 (Y := ⟨_, hYΩ'⟩) (Y' := ⟨_, hY'Ω⟩) y (by grind)
        rw [IsStrictUpperBound.iff] at ex_8_5_13
        specialize ex_8_5_13 x (by simp [hxY]); order
      grind
    all_goals simp [hxY, hx, hxx₀]
  have hs_mem : sY_infty ∈ Y_infty := Set.mem_iUnion_of_mem ⟨ _, hYs_Ω ⟩ (by simp)
  specialize hs _ hs_mem; order


/-- Lemma 8.5.15 (Zorn's lemma) / Exercise 8.5.14 -/
theorem Zorns_lemma {X:Type} [PartialOrder X] [Nonempty X]
  (hchain: ∀ Y:Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) : ∃ x:X, IsMax x := by
  by_contra h
  simp at h
  have hX:Nonempty X:=inferInstance
  let x₀:=hX.some
  have:=WellFoundedLT.partialOrder (X:=X) x₀
  obtain ⟨Y,htotal,hwell,⟨hmem,hmin⟩,hup⟩:=this
  specialize hchain Y ⟨htotal,by use x₀⟩
  apply hup
  choose x hx using hchain
  choose x' hx' using h x
  use x'
  rw [IsStrictUpperBound.iff]
  intro y hy
  apply lt_of_le_of_lt _ hx'
  exact hx y hy

/-- Exercise 8.5.1 -/
def empty_set_partial_order [h₀: LE Empty] : Decidable (∃ h : PartialOrder Empty, h.le = h₀.le) := by
  apply isTrue
  use PartialOrder.mk (by
    intro x
    exact x.elim
  ) (by
    intro x
    exact x.elim
  ) (by
    intro x
    exact x.elim
  )

def empty_set_linear_order [h₀: LE Empty] : Decidable (∃ h : LinearOrder Empty, h.le = h₀.le) := by
  apply isTrue
  letI:=empty_set_partial_order
  have:=of_decide_eq_true (inst:=this) rfl
  choose po hpo using this
  letI:=po
  use LinearOrder.mk (by
    intro x
    exact x.elim
  )

def empty_set_well_order [h₀: LT Empty]: Decidable (Nonempty (WellFoundedLT Empty)) := by
  apply isTrue
  simp
  unfold WellFoundedLT
  rw [isWellFounded_iff,WellFounded.wellFounded_iff_has_min]
  intro s hs
  let x:=hs.some
  exact x.elim

/-- Exercise 8.5.2 -/
example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ ¬ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) := by
  refine ⟨ℝ,⟨fun x y↦x-y≥0∧x-y≤1⟩,?_⟩
  split_ands
  . intro x
    simp
  . intro x y hxy hyx
    simp at hxy hyx
    linarith
  intro h
  specialize h 2 1 0
  simp at h
  linarith

example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x y:X, x ≤ y → y ≤ x → x = y) := by
  refine ⟨ℝ×ℝ,⟨fun x y↦x.1+x.2=y.1+y.2⟩,?_⟩
  split_ands
  . intro x
    simp
  . intro x y z hxy hyz
    simp at hxy hyz
    simp [hxy,hyz]
  simp
  refine ⟨1,2,2,1,?_⟩
  simp
  norm_num

example : ∃ (X:Type) (h₀: LE X), (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x:X, x ≤ x) := by
  refine ⟨ℝ,⟨fun x y↦x<y⟩,?_⟩
  split_ands
  . intro x y hxy hyx
    simp at hxy hyx
    linarith
  . intro x y z hxy hyz
    simp at hxy hyz
    simp
    exact hxy.trans hyz
  simp

/-- Exercise 8.5.3: The divisibility ordering on PNat. -/
@[reducible] def PNat.divOrder : PartialOrder PNat where
  le x y := ∃ n : PNat, y = n * x
  lt x y := (∃ n : PNat, y = n * x) ∧ ¬∃ n : PNat, x = n * y
  le_refl := by
    intro a
    use 1
    simp
  le_antisymm := by
    intro a b ha hb
    obtain ⟨n,hn⟩:=ha
    obtain ⟨m,hm⟩:=hb
    rw [hm] at hn
    simp [←mul_assoc] at hn
    have:m=1:=by
      rcases lt_trichotomy m 1 with h|h|h
      . simp at h
      . exact h
      have:n*m>n:=by
        simp [h]
      have hn1:n>=1:=by by_contra; simp at this
      replace this:=lt_of_le_of_lt hn1 this
      rw [hn] at this
      simp at this
    simp [this] at hm
    exact hm
  le_trans := by
    intro a b c hab hbc
    obtain ⟨n,hn⟩:=hab
    obtain ⟨m,hm⟩:=hbc
    use m*n
    rw [hn,←mul_assoc] at hm
    exact hm
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl

theorem PNat.divOrder_exists :
    ∃ (h₀ : PartialOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) :=
  ⟨PNat.divOrder, rfl⟩

theorem PNat.divOrder_not_linear :
    ¬∃ (h₀ : LinearOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) := by
  simp
  intro lo hlo
  have:=lo.le_total
  specialize this 2 3
  rw [hlo] at this
  simp at this
  rcases this with ⟨n,hn⟩|⟨n,hn⟩
  . have:(3:ℕ)=n*2:=mod_cast hn
    omega
  have:(2:ℕ)=n*3:=mod_cast hn
  omega

/-- Exercise 8.5.4 -/
example : ¬ ∃ x : {x:ℝ| x > 0}, IsMin x := by
  simp
  intro x hx hmin
  simp [IsMin] at hmin
  choose y hy using exists_rat_btwn hx
  specialize hmin y hy.1 (by
    apply Subtype.coe_le_coe.mp
    simp [hy.2.le]
  )
  replace hmin:=Subtype.coe_le_coe.mpr hmin
  simp at hmin
  linarith

/-- Exercise 8.5.5 -/
example {X Y:Type} [PartialOrder Y] (f:X → Y) : ∃ h₀: PartialOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y) := by
  use {
    le x y:=f x<f y∨x=y
    le_refl x:=by simp
    le_antisymm x y:=by
      intro hx hy
      grind
    le_trans x y z:=by
      intro hxy hyz
      grind
  }
  rfl

def Ex_8_5_5_b : Decidable (∀ (X Y:Type) (h: LinearOrder Y) (f:X → Y), ∃ h₀: LinearOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y)) := by
  apply isFalse
  simp only [not_forall]
  refine ⟨ℕ,ℕ,inferInstance,fun x↦1,?_⟩
  simp
  intro lo hlo
  have:=lo.le_total
  specialize this 0 1
  simp [hlo] at this

-- Final part of Exercise 8.5.5; if the answer to the previous part is "no", modify the hypotheses to make it true.
example: Decidable (∀ (X Y:Type) (h: LinearOrder Y) (f:X → Y) (hf:Function.Injective f), ∃ h₀: LinearOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y)) := by
  apply isTrue
  intro X Y h f hf
  use {
    le x y:=f x<f y∨x=y
    le_refl x:=by simp
    le_antisymm x y:=by intro hx hy; grind
    le_trans x y z:=by intro hxy hyz; grind
    lt_iff_le_not_ge x y:=by grind
    le_total x y:=by grind
    toDecidableLE x y:=by
      change Decidable (f x<f y∨x=y)
      by_cases hfx:f x<f y
      . apply isTrue
        simp [hfx]
      by_cases hxy:x=y
      . apply isTrue
        simp [hxy]
      apply isFalse
      simp [hfx,hxy]
  }
  rfl

/-- Exercise 8.5.6 -/
abbrev OrderIdeals (X: Type) [PartialOrder X] : Set (Set X) := .Iic '' (.univ : Set X)

noncomputable def OrderIdeals.iso {X: Type} [PartialOrder X] : X ≃o OrderIdeals X := {
  toFun x := ⟨ .Iic x, by simp ⟩
  invFun := by
    intro y
    use y.2.choose
  left_inv := by
    intro x
    conv_lhs=>
      arg 1
      simp only
    set y:OrderIdeals X:=⟨.Iic x,by simp⟩
    simp only
    have hx':=y.2.choose_spec
    set x':=y.2.choose
    simp [y,Set.Iic_inj] at hx'
    exact hx'
  right_inv := by
    intro y
    conv_lhs=>
      arg 1
      simp only
    have hx:=y.2.choose_spec
    set x:=y.2.choose
    simp
    apply Subtype.val_inj.mp
    simp [hx]
  map_rel_iff' := by
    intro a b
    simp
  }

/-- Exercise 8.5.7 -/
example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMin x) (hy: IsMin y) : x = y := by
  simp [IsMin.iff] at hx hy
  specialize hx y
  specialize hy x
  grind

example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMax x) (hy: IsMax y) : x = y := by
  simp [IsMax.iff] at hx hy
  specialize hx y
  specialize hy x
  grind

/-- Exercise 8.5.9 -/
example {X:Type} [LinearOrder X] (hmin: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMin x) (hmax: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMax x) : Finite X := by
  by_cases h:Nonempty X
  . by_contra hX
    simp at hX
    letI:WellFoundedLT X:=by
      rw [WellFoundedLT.iff]
      exact hmin
    have hex(n:ℕ) (f:Fin n→X):{x|∀m:Fin n,f m≠x}.Nonempty:=by
      rw [
        show {x|∀m:Fin n,f m≠x}=
          .univ\Set.range (fun m:Fin n↦f m) by ext; simp,
      ]
      letI:=Set.infinite_univ (α:=X)
      have:=this.exists_notMem_finite (t:=Set.range (fun m:Fin n↦f m)) (Set.finite_range _)
      choose x hx using this
      use x
      simp only [Set.mem_diff]
      exact hx
    let F:(n:ℕ)→((m:ℕ)→m<n→X)→X:=fun n f↦
      hmin {x|∀m:Fin n,f m m.isLt≠x} (hex _ _) |>.choose
    let a:ℕ→X:=Nat.strongRec F
    have ha(n:ℕ):a n=
      (hmin {x|∀m:Fin n,a m≠x} (hex _ _)).choose:=Nat.strongRec.eq_def _ _
    let Y:=a '' .univ
    specialize hmax Y (by
      have:=hmin .univ (by simp)
      choose x₀ hx₀ using this
      use x₀
      simp [Y]
      use 0
      rw [ha]
      have hx':=hmin {x | ∀ (m : Fin 0), a ↑m ≠ x} (hex 0 fun m ↦ a ↑m) |>.choose_spec
      set x':=hmin {x | ∀ (m : Fin 0), a ↑m ≠ x} (hex 0 fun m ↦ a ↑m) |>.choose
      rw [IsMin.iff] at hx' hx₀
      simp at hx₀ hx'
      specialize hx₀ x'
      specialize hx' x₀
      replace hx':=not_lt.mp hx'
      replace hx':=Subtype.coe_le_coe.mpr hx'
      replace hx₀:=Subtype.coe_le_coe.mpr hx₀
      simp at hx' hx₀
      grind
    )
    choose x hx using hmax
    obtain ⟨n,hn⟩:=x.2
    simp [IsMax.iff] at hx
    specialize hx (a (n+1)) (by simp [Y])
    replace hx:=Subtype.coe_le_coe.mpr hx
    simp at hx
    replace hx:=not_lt_of_ge hx
    apply hx
    rw [←hn.2,lt_iff_le_and_ne]
    have hpre:=hmin {x | ∀ (m : Fin n), a ↑m ≠ x} (hex n fun m ↦ a ↑m) |>.choose_spec
    set pre:=hmin {x | ∀ (m : Fin n), a ↑m ≠ x} (hex n fun m ↦ a ↑m) |>.choose
    have hsucc:=hmin {x | ∀ (m : Fin (n + 1)), a ↑m ≠ x} (hex (n + 1) fun m ↦ a ↑m) |>.choose_spec
    set succ:=hmin {x | ∀ (m : Fin (n + 1)), a ↑m ≠ x} (hex (n + 1) fun m ↦ a ↑m) |>.choose
    rw [IsMin.iff] at hpre hsucc
    simp at hpre hsucc
    constructor
    . specialize hpre succ (by
        intro m
        have:=succ.2
        simp only [Set.mem_setOf] at this
        specialize this m.castSucc
        grind
      )
      replace hpre:=not_lt.mp hpre
      replace hpre:=Subtype.coe_le_coe.mpr hpre
      simp at hpre
      rw [ha,ha]
      exact hpre
    have:=succ.2
    simp only [Set.mem_setOf] at this
    specialize this ⟨n,by simp⟩
    simp at this
    rw [ha (n+1)]
    exact this
  simp at h
  letI:=Fintype.ofIsEmpty (α:=X)
  infer_instance


/-- Exercise 8.5.12.  Here we make a copy of Mathlib's {name}`Lex` wrapper for lexicographical orderings.  This wrapper is needed
because products `X × Y` of ordered sets are given the default instance of the product partial order instead of
the lexicographical one. -/
def Lex' (α : Type) := α

instance Lex'.partialOrder {X Y: Type} [PartialOrder X] [PartialOrder Y] : PartialOrder (Lex' (X × Y)) := {
  le := fun ⟨ x, y ⟩ ⟨ x', y' ⟩ ↦ (x < x') ∨ (x = x' ∧ y ≤ y')
  le_refl := by intro ⟨x,y⟩; right; simp
  le_antisymm := by
    intro ⟨x,y⟩ ⟨x',y'⟩ h h'
    simp at h h'
    grind
  le_trans := by
    intro ⟨x,y⟩ ⟨x',y'⟩ ⟨x'',y''⟩ h h'
    simp at h h'
    simp
    grind
}

instance Lex'.linearOrder {X Y:Type} [hX:LinearOrder X] [hY:LinearOrder Y] : LinearOrder (Lex' (X × Y)) := by
  letI h:=Lex'.partialOrder (X:=X) (Y:=Y)
  exact {
    le:=h.le
    le_refl:=h.le_refl
    le_antisymm:=h.le_antisymm
    le_trans:=h.le_trans
    le_total:=by
      intro ⟨x,y⟩ ⟨x',y'⟩
      change ((x<x')∨(x=x'∧y≤y'))∨((x'<x)∨(x'=x∧y'≤y))
      grind
    toDecidableLE:=fun ⟨x,y⟩ ⟨x',y'⟩↦by
      change Decidable ((x<x')∨(x=x'∧y≤y'))
      infer_instance
  }

instance Lex'.WellFoundedLT {X Y:Type} [LinearOrder X] [hX:WellFoundedLT X] [LinearOrder Y] [hY:WellFoundedLT Y]:
  WellFoundedLT (Lex' (X × Y)) := by
  unfold _root_.WellFoundedLT
  rw [isWellFounded_iff,WellFounded.wellFounded_iff_has_min]
  intro s hs
  let X':={x|∃y,(x,y)∈s}
  have hX':X'.Nonempty:=by
    simp [X']
    let p:=hs.some
    use p.1
    simp
    use p.2
    exact hs.some_mem
  rw [WellFoundedLT.iff] at hX hY
  specialize hX X' hX'
  obtain ⟨x₀,hx₀⟩:=hX
  let Y':={y|(x₀.1,y)∈s}
  have hY':Y'.Nonempty:=by
    simp [Y']
    obtain ⟨y,hy⟩:=x₀.2
    use y
    simp [hy]
  specialize hY Y' hY'
  obtain ⟨y₀,hy₀⟩:=hY
  use ⟨x₀,y₀⟩
  constructor
  . have:=y₀.2
    simp only [Y',Set.mem_setOf] at this
    exact this
  intro ⟨x,y⟩ h
  simp
  change (x₀<x)∨(x₀=x∧y₀≤y)
  simp [IsMin.iff] at hx₀ hy₀
  specialize hx₀ x (by simp [X']; use y; exact h)
  apply Subtype.coe_le_coe.mpr at hx₀
  simp [le_iff_lt_or_eq] at hx₀
  rcases hx₀ with hx₀|hx₀
  . tauto
  right
  specialize hy₀ y (by simp [Y']; rw [hx₀]; exact h)
  apply Subtype.coe_le_coe.mpr at hy₀
  simp at hy₀
  tauto


/-- Exercise 8.5.15 -/
theorem inj_trichotomy {X Y : Type}
    (h : ¬∃ f : X → Y, Function.Injective f) :
    ∃ g : Y → X, Function.Injective g := by
  let F:=Σ V:Set Y,{f:V→X|Function.Injective f}
  let LE:F→F→Prop:=fun a b↦
    ∃huv:a.1⊆b.1,∀y:a.1,a.2.1 y=b.2.1 ⟨y.1,huv y.2⟩
  letI:PartialOrder F:={
    le:=LE
    lt a b:=LE a b∧¬(LE b a)
    lt_iff_le_not_ge a b:=by rfl
    le_refl a:=by simp [LE]
    le_antisymm a b:=by
      intro hab hba
      simp [LE] at hab hba
      obtain ⟨huv,hab⟩:=hab
      obtain ⟨hvu,hba⟩:=hba
      have h1:a.1=b.1:=by grind
      cases a with
      | mk U fu=>
        cases b with
        | mk V fv=>
          simp at h1 hab hba
          subst V
          congr
          ext u
          exact hab u.1 u.2
    le_trans a b c:=by
      intro hab hbc
      simp [LE] at hab hbc ⊢
      obtain ⟨huv,hab⟩:=hab
      obtain ⟨hvw,hbc⟩:=hbc
      have huw:=huv.trans hvw
      refine ⟨huw,?_⟩
      intro u hu
      rw [hab u hu]
      exact hbc u (huv hu)
  }
  letI:Nonempty F:=by
    refine ⟨∅,⟨fun a↦a.2.elim,?_⟩⟩
    simp
    intro a
    exact a.2.elim
  have:=Zorns_lemma (X:=F) (by
    intro Φ hΦ
    let U:Set Y:={y|∃χ:Φ,y∈χ.1.1}
    have hex(u:U):∃χ:Φ,u.1∈χ.1.1:=u.2
    let f:U→X:=fun u↦
      (hex u).choose.1.2.1 ⟨u,(hex u).choose_spec⟩
    have hf:Function.Injective f:=by
      intro u v huv
      simp only [f] at huv
      have hυ:=hex u |>.choose_spec
      set υ:=hex u |>.choose
      have hβ:=hex v |>.choose_spec
      set β:=hex v |>.choose
      change υ.1.2.1 ⟨u,hυ⟩=β.1.2.1 ⟨v,hβ⟩ at huv
      rcases (hΦ.1 υ β) with h|h
      . change LE _ _ at h
        simp [LE] at h
        obtain ⟨_,h⟩:=h
        specialize h u hυ
        rw [h] at huv
        have:=β.1.2.2
        simp only [Set.mem_setOf] at this
        apply this at huv
        simp at huv
        exact Subtype.coe_inj.mp huv
      change LE _ _ at h
      simp [LE] at h
      obtain ⟨_,h⟩:=h
      specialize h v hβ
      rw [h] at huv
      have:=υ.1.2.2
      simp only [Set.mem_setOf] at this
      apply this at huv
      simp at huv
      exact Subtype.coe_inj.mp huv
    refine ⟨⟨U,f,hf⟩,?_⟩
    intro γ hγ
    change LE γ _
    simp [LE]
    have hγU:γ.1⊆U:=by
      intro a ha
      simp [U]
      use γ
    refine ⟨hγU,?_⟩
    intro a ha
    simp only [f]
    have haU:a∈U:=hγU ha
    have hχ:=hex ⟨a,haU⟩ |>.choose_spec
    set χ:=hex ⟨a,haU⟩ |>.choose
    rcases (hΦ.1 ⟨γ,hγ⟩ χ) with h|h
    . change LE _ _ at h
      simp [LE] at h
      obtain ⟨_,h⟩:=h
      exact h a ha
    change LE _ _ at h
    simp [LE] at h
    obtain ⟨_,h⟩:=h
    exact h a hχ |>.symm
  )
  obtain ⟨Φ,hΦ⟩:=this
  have:Φ.1=.univ:=by
    contrapose! h
    have:∃a:Y,a∉Φ.1:=by
      contrapose! h
      ext a
      simp [h a]
    obtain ⟨a,ha⟩:=this
    simp [IsMax.iff] at hΦ
    have hinj:=Φ.2.2
    simp only [Set.mem_setOf] at hinj
    have hsurj:Function.Surjective Φ.2.1:=by
      contrapose! hΦ
      have:∃x,∀a:Φ.1,Φ.2.1 a≠x:=by
        contrapose! hΦ
        intro x
        exact hΦ x
      obtain ⟨x₀,hx₀⟩:=this
      let U:=Φ.1∪{a}
      classical
      let fu:U→X:=fun u↦
        if hu:u.1∈Φ.1 then Φ.2.1 ⟨u,hu⟩
        else x₀
      have hfu:Function.Injective fu:=by
        intro u v huv
        by_cases hu:u.1∈Φ.1
        . simp [fu,hu] at huv
          by_cases hv:v.1∈Φ.1
          . simp [hv] at huv
            apply hinj at huv
            simp at huv
            exact Subtype.coe_inj.mp huv
          simp [hv] at huv
          exact hx₀ _ huv |>.elim
        simp [fu,hu] at huv
        by_cases hv:v.1∈Φ.1
        . simp [hv] at huv
          exact hx₀ _ huv.symm |>.elim
        have hua:=u.2
        simp only [U] at hua
        simp [hu] at hua
        have hva:=v.2
        simp only [U] at hva
        simp [hv] at hva
        grind
      refine ⟨⟨U,fu,hfu⟩,?_⟩
      rw [lt_iff_le_not_ge]
      constructor
      . change LE _ _
        simp [LE]
        have h:Φ.1⊆U:=by simp [U]
        refine ⟨h,?_⟩
        intro a ha
        simp [fu,ha]
      intro h
      change LE _ _ at h
      simp [LE] at h
      obtain ⟨h,_⟩:=h
      apply ha
      exact h (by simp [U])
    let eq:=Equiv.ofBijective _ ⟨hinj,hsurj⟩
    use fun x↦eq.symm x
    intro x y hxy
    simp at hxy
    rw [Subtype.coe_inj] at hxy
    apply eq.symm.injective at hxy
    exact hxy
  have hinj:=Φ.2.2
  simp only [Set.mem_setOf] at hinj
  use fun y↦
    Φ.2.1 ⟨y,by rw [this]; simp⟩
  intro x y hxy
  simp at hxy
  apply hinj at hxy
  replace hxy:=Subtype.coe_inj.mpr hxy
  exact hxy

/-- Exercise 8.5.16: The set of partial orderings on X, ordered by "coarser than",
is itself a partial order. -/
instance PartialOrder.coarserOrder (X : Type) : PartialOrder (PartialOrder X) where
  le p1 p2 := ∀ x y : X, p1.le x y → p2.le x y
  le_refl := by simp
  le_trans p1 p2 p3 h12 h23 := fun x y h => h23 x y (h12 x y h)
  le_antisymm p1 p2 h12 h21 := by ext x y; exact ⟨h12 x y, h21 x y⟩

/-- The divisibility ordering on PNat is coarser than the usual ordering. -/
example : PNat.divOrder ≤ (inferInstance : PartialOrder PNat) := by
  intro x y h
  obtain ⟨n, rfl⟩ := h
  show x ≤ n * x
  exact Nat.le_mul_of_pos_left x n.pos

/-- The discrete ordering (x ≤ y ↔ x = y) is the unique minimal element. -/
@[reducible] def PartialOrder.discrete (X : Type) : PartialOrder X where
  le x y := x = y
  le_refl := fun _ ↦ rfl
  le_antisymm := fun _ _ h _ ↦ h
  le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2

theorem PartialOrder.discrete_isBot (X : Type) (p : PartialOrder X) :
    PartialOrder.discrete X ≤ p := by
  intro x y h
  change x=y at h
  simp [h]

theorem PartialOrder.discrete_isMin (X : Type) :
    @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE
      (PartialOrder.discrete X) := by
  intro b hb
  exact discrete_isBot _ _

theorem PartialOrder.discrete_unique_min (X : Type) (p : PartialOrder X)
    (h : @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE p) :
    p = discrete X := by
  have:=discrete_isBot _ p
  specialize h this
  grind

/-- A partial ordering is maximal in the coarser order iff it is total. -/
theorem PartialOrder.isMax_iff_isTotal (X : Type) (p : PartialOrder X) :
    @IsMax (PartialOrder X) (coarserOrder X).toPreorder.toLE p ↔
    @IsTotal X p := by
  constructor
  . intro hp x' y'
    simp [IsMax.iff] at hp
    contrapose! hp
    let p':X→X→Prop:=fun x y↦
      p.le x y∨
      (p.le x x'∧p.le y' y)
    use {
      le:=p'
      lt x y:=p' x y∧¬(p' y x)
      lt_iff_le_not_ge x y:=by rfl
      le_refl x:=by simp [p']
      le_antisymm x y:=by grind
      le_trans x y z:=by grind
    }
    rw [lt_iff_le_not_ge]
    constructor
    . intro x y pxy
      tauto
    intro h
    specialize h x' y' (by
      right
      simp
    )
    exact hp.1 h
  intro hp p' hpp' x y hxy
  contrapose! hxy
  have:=hp x y
  simp [hxy] at this
  replace this:=hpp' y x this
  contrapose! hxy
  replace this:=p'.le_antisymm x y hxy this
  simp [this]
  exact p.le_refl _

/-- Any partial ordering extends to a total ordering (by Zorn's lemma). -/
theorem PartialOrder.extends_to_total (X : Type) (p : PartialOrder X) :
    ∃ q : PartialOrder X, p ≤ q ∧ @IsTotal X q := by
  let Q:Set (PartialOrder X):={q|p≤q}
  letI:Nonempty Q:=by use p; simp [Q]
  have:=Zorns_lemma (X:=Q) (by
    intro Y hY
    let p':X→X→Prop:=fun x y↦
      ∃p'∈Y,p'.1.le x y
    let q:PartialOrder X:={
      le:=p'
      lt x y:=p' x y∧¬(p' y x)
      lt_iff_le_not_ge x y:=by rfl
      le_refl x:=by
        simp [p']
        refine ⟨hY.2.some,?_⟩
        simp [Q]
        exact hY.2.some_mem
      le_antisymm x y:=by
        intro hxy hyx
        simp [p'] at hxy hyx
        obtain ⟨u,huQ,hu⟩:=hxy
        obtain ⟨v,hvQ,hv⟩:=hyx
        have:=hY.1 ⟨⟨u,huQ⟩,hu.1⟩ ⟨⟨v,hvQ⟩,hv.1⟩
        simp at this
        rcases this with h|h
        . specialize h x y hu.2
          exact v.le_antisymm _ _ h hv.2
        specialize h y x hv.2
        exact u.le_antisymm _ _ hu.2 h
      le_trans x y z:=by
        intro hxy hyz
        simp [p'] at hxy hyz ⊢
        obtain ⟨u,huQ,hu⟩:=hxy
        obtain ⟨v,hvQ,hv⟩:=hyz
        have:=hY.1 ⟨⟨u,huQ⟩,hu.1⟩ ⟨⟨v,hvQ⟩,hv.1⟩
        simp at this
        rcases this with h|h
        . specialize h x y hu.2
          refine ⟨v,hvQ,hv.1,?_⟩
          exact v.le_trans _ _ _ h hv.2
        specialize h y z hv.2
        refine ⟨u,huQ,hu.1,?_⟩
        exact u.le_trans _ _ _ hu.2 h
    }
    use ⟨q,by
      simp [Q]
      intro x y hxy
      have hψ:=hY.2.some_mem
      set ψ:=hY.2.some
      refine ⟨ψ,hψ,?_⟩
      have:=ψ.2
      simp only [Q,Set.mem_setOf] at this
      exact this _ _ hxy
    ⟩
    intro y' hy' x y hxy
    use y'
  )
  choose q hq using this
  use q
  constructor
  . intro x y hxy
    have:=q.2
    simp only [Q,Set.mem_setOf] at this
    exact this _ _ hxy
  rw [←isMax_iff_isTotal]
  simp [IsMax.iff] at hq ⊢
  contrapose! hq
  obtain ⟨r,hqr⟩:=hq
  have hpq:=q.2
  simp only [Q,Set.mem_setOf] at hpq
  refine ⟨r,by simp [Q]; exact hpq.trans hqr.le,?_⟩
  apply Subtype.coe_lt_coe.mp
  exact hqr

/-- Exercise 8.5.17: Use Zorn's lemma to reprove Exercise 8.4.2 -/
theorem exists_set_singleton_intersect' {I U : Type} {X : I → Set U}
    (hd : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
    ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by
  let Ξ:Set (Set U):={Y|∀ i,Subsingleton (Y∩X i:Set U)}
  have:Nonempty Ξ:=by use ∅; simp [Ξ]
  have:=Zorns_lemma (X:=Ξ) (by
    intro Ψ hΨ
    let Ω:Set U:=⋃₀ (Subtype.val '' Ψ)
    have hΩ:Ω∈Ξ:=by
      simp [Ξ]
      intro i p hp q hq
      simp [Ω] at hp hq
      obtain ⟨⟨P,⟨hPΞ,hPΨ⟩,hpP⟩,hp⟩:=hp
      obtain ⟨⟨Q,⟨hQΞ,hQΨ⟩,hqQ⟩,hq⟩:=hq
      have:=hΨ.1 ⟨⟨P,hPΞ⟩,hPΨ⟩ ⟨⟨Q,hQΞ⟩,hQΨ⟩
      simp only [Ξ,Set.mem_setOf] at hPΞ hQΞ
      specialize hPΞ i
      specialize hQΞ i
      simp at hPΞ hQΞ
      rcases this with h|h
      . change P⊆Q at h
        specialize h hpP
        exact hQΞ (by simp [hp,h]) (by simp [hq,hqQ])
      change Q⊆P at h
      specialize h hqQ
      exact hPΞ (by simp [hp,hpP]) (by simp [hq,h])
    use ⟨Ω,hΩ⟩
    intro Φ hΦ
    change Φ.1⊆Ω
    intro u hu
    simp [Ω]
    refine ⟨Φ.1,⟨Φ.2,hΦ⟩,hu⟩
  )
  obtain ⟨Y,hY⟩:=this
  use Y.1
  intro i
  simp
  have:=Y.2
  simp only [Ξ,Set.mem_setOf] at this
  specialize this i
  simp at this
  replace this:=Set.Subsingleton.eq_empty_or_singleton this
  rcases this with h|h
  . replace h:=Set.eq_empty_iff_forall_notMem.mp h
    simp at h
    simp [IsMax.iff] at hY
    specialize hne i
    let x₀:=hne.some
    let Y':Set U:=Y.1∪{x₀.1}
    specialize hY Y' (by
      simp [Ξ]
      intro j p hp q hq
      simp [Y'] at hp hq
      obtain ⟨hp,hpX⟩:=hp
      obtain ⟨hq,hqX⟩:=hq
      specialize hd (show i∈.univ by simp) (show j∈.univ by simp)
      by_cases hij:i=j
      . subst j
        simp [
          show ¬(p∈Y.1) by
            intro hpY
            exact h p hpY hpX
        ] at hp
        simp [
          show ¬(q∈Y.1) by
            intro hqY
            exact h q hqY hqX
        ] at hq
        rw [hp,hq]
      specialize hd hij
      rw [Function.onFun_apply,Set.disjoint_iff_forall_ne] at hd
      rcases hp with hp|hp
      . specialize hd x₀.2 hpX
        exact hd hp.symm |>.elim
      rcases hq with hq|hq
      . specialize hd x₀.2 hqX
        exact hd hq.symm |>.elim
      have:=Y.2
      simp only [Ξ,Set.mem_setOf] at this
      specialize this j
      simp at this
      exact this (by simp [hp,hpX]) (by simp [hq,hqX])
    )
    exfalso
    apply hY
    rw [lt_iff_le_not_ge]
    constructor
    . change Y.1⊆Y'
      simp [Y']
    intro h'
    specialize h' (by simp [Y']; left; rfl)
    simp at h'
    exact h x₀.1 h' x₀.2
  exact h

/-- Exercise 8.5.18 -/
theorem hausdorff_of_zorns_lemma {X : Type} [PartialOrder X] :
    ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M := by
  let Ξ:Set (Set X):={S|IsTotal S}
  have:Nonempty Ξ:=by use ∅; simp [Ξ]; intro a; exact a.2.elim
  have:=Zorns_lemma (X:=Ξ) (by
    intro Φ hΦ
    let S:Set X:=⋃₀ (Subtype.val '' Φ)
    have hS:S∈Ξ:=by
      simp [Ξ]
      intro p q
      have hp:=p.2
      have hq:=q.2
      simp [S] at hp hq
      obtain ⟨P,⟨hPΞ,hPΦ⟩,hp⟩:=hp
      obtain ⟨Q,⟨hQΞ,hQΦ⟩,hq⟩:=hq
      have:=hΦ.1 ⟨_,hPΦ⟩ ⟨_,hQΦ⟩
      simp at this
      simp [Ξ] at hPΞ hQΞ
      rcases this with h|h
      . exact hQΞ ⟨p,h hp⟩ ⟨q,hq⟩
      exact hPΞ ⟨p,hp⟩ ⟨q,h hq⟩
    use ⟨S,hS⟩
    intro Ω hΩ x
    simp
    intro hx
    simp [S]
    refine ⟨Ω,⟨Ω.2,hΩ⟩,hx⟩
  )
  obtain ⟨M,hM⟩:=this
  simp [IsMax] at hM
  use M
  constructor
  . simp
    exact M.2
  intro N hN hMN
  exact hM N (by simp [Ξ,hN]) hMN

theorem zorns_lemma_of_hausdorff {X : Type} [PartialOrder X] [hX:Nonempty X]
    (hhausdorff : ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M)
    (hchain : ∀ Y : Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) :
    ∃ x : X, IsMax x := by
  obtain ⟨M,hM⟩:=hhausdorff
  specialize hchain M ⟨hM.1,by
    by_contra! h
    subst M
    let x:=hX.some
    have:=hM.2 (y:={x}) (by
      simp
      intro a b
      have ha:=a.2
      have hb:=b.2
      grind
    )
    specialize this (by simp)
    specialize this (show x∈{x} by simp)
    simp at this
  ⟩
  obtain ⟨x,hx⟩:=hchain
  use x
  simp [IsMax.iff]
  intro y hxy
  have hyM:y∉M:=by
    intro hy
    specialize hx y hy
    order
  apply hyM
  let N:=M∪{y}
  have:=hM.2 (y:=N) (by
    simp
    intro a b
    have ha:=a.2
    have hb:=b.2
    simp only [N] at ha hb
    rcases ha with ha|ha
    . rcases hb with hb|hb
      . exact hM.1 ⟨a,ha⟩ ⟨b,hb⟩
      simp at hb
      specialize hx a ha
      left
      apply Subtype.coe_le_coe.mp
      rw [hb]
      exact hx.trans hxy.le
    simp at ha
    rcases hb with hb|hb
    . specialize hx b hb
      right
      apply Subtype.coe_le_coe.mp
      rw [ha]
      exact hx.trans hxy.le
    simp at hb
    grind
  )
  specialize this (by simp [N])
  exact this (show y∈N by simp [N])

/-- Exercise 8.5.19: A well-ordered subset of X: a subset with a linear order and
well-foundedness. -/
structure WellOrderedSubset (X : Type) where
  carrier : Set X
  ord : LinearOrder carrier
  wf : @WellFoundedLT carrier ord.toLT

/-- (W, ≤) is an initial segment of (W', ≤') if W ⊆ W', the orderings agree on W,
and W = \{y ∈ W' : y <' x\} for some x ∈ W'. -/
def WellOrderedSubset.IsInitialSegment {X : Type}
    (W W' : WellOrderedSubset X) : Prop :=
  ∃ x : W'.carrier,
    W.carrier = Subtype.val '' {z : W'.carrier | W'.ord.lt z x} ∧
    ∀ (a b : W.carrier) (ha : a.1 ∈ W'.carrier) (hb : b.1 ∈ W'.carrier),
      W.ord.le a b ↔ W'.ord.le ⟨a, ha⟩ ⟨b, hb⟩

theorem WellOrderedSubset.IsInitialSegment.subset {X : Type}
    {W W' : WellOrderedSubset X} (h : W.IsInitialSegment W') :
    W.carrier ⊂ W'.carrier := by
  obtain ⟨x,hx,h⟩:=h
  constructor
  . intro a ha
    simp [hx] at ha
    obtain ⟨ha,_⟩:=ha
    exact ha
  intro h
  specialize h x.2
  simp [hx] at h

/-- The ordering on well-ordered subsets: equal or initial segment. -/
instance WellOrderedSubset.instPartialOrder (X : Type) :
    PartialOrder (WellOrderedSubset X) where
  le W W' := W = W' ∨ W.IsInitialSegment W'
  le_refl := fun W ↦ Or.inl rfl
  le_antisymm := by
    intro W W' h1 h2
    rcases h1 with rfl | h1
    · rfl
    rcases h2 with rfl | h2
    · rfl
    exact (h1.subset.asymm h2.subset).elim
  le_trans := by
    intro x y z hxy hyz
    letI:=y.2
    letI:=z.2
    rcases hxy with hxy|hxy
    . rw [hxy]
      exact hyz
    rcases hyz with hyz|hyz
    . rw [←hyz]
      right
      exact hxy
    right
    have hsubxy:=hxy.subset
    obtain ⟨a,ha,hxy⟩:=hxy
    have hsubyz:=hyz.subset
    obtain ⟨b,hb,hyz⟩:=hyz
    refine ⟨⟨a,hsubyz.1 a.2⟩,?_⟩
    constructor
    . rw [ha]
      ext c
      simp
      constructor
      . intro h
        obtain ⟨hcy,hca⟩:=h
        refine ⟨hsubyz.1 hcy,?_⟩
        rw [lt_iff_le_not_ge] at hca ⊢
        constructor
        . exact hyz ⟨c,hcy⟩ a (hsubyz.1 hcy) (hsubyz.1 a.2) |>.mp hca.1
        contrapose! hca
        intro _
        exact hyz a ⟨c,hcy⟩ (hsubyz.1 a.2) (hsubyz.1 hcy) |>.mpr hca
      intro h
      obtain ⟨hcz,hca⟩:=h
      have hcy:c∈y.carrier:=by
        simp [hb]
        refine ⟨hcz,?_⟩
        apply lt_trans hca
        have:=a.2
        simp [hb] at this
        obtain ⟨_,hab⟩:=this
        exact hab
      refine ⟨hcy,?_⟩
      rw [lt_iff_le_not_ge] at hca ⊢
      constructor
      . exact hyz ⟨c,hcy⟩ a (hsubyz.1 hcy) (hsubyz.1 a.2) |>.mpr hca.1
      contrapose! hca
      intro _
      exact hyz a ⟨c,hcy⟩ (hsubyz.1 a.2) (hsubyz.1 hcy) |>.mp hca
    intro u v huz hvz
    constructor
    . intro huv
      replace huv:=hxy u v (hsubxy.1 u.2) (hsubxy.1 v.2) |>.mp huv
      exact hyz ⟨u,hsubxy.1 u.2⟩ ⟨v,hsubxy.1 v.2⟩ huz hvz |>.mp huv
    intro huv
    replace huv:=hyz ⟨u,hsubxy.1 u.2⟩ ⟨v,hsubxy.1 v.2⟩ huz hvz |>.mpr huv
    exact hxy u v (hsubxy.1 u.2) (hsubxy.1 v.2) |>.mpr huv

/-- The empty well-ordered subset. -/
def WellOrderedSubset.empty (X : Type) : WellOrderedSubset X where
  carrier := ∅
  ord := { PartialOrder.discrete (∅ : Set X) with
    le_total := fun ⟨_, h⟩ ↦ h.elim
    toDecidableLE := fun ⟨_, h⟩ ↦ h.elim }
  wf := ⟨⟨fun ⟨_, h⟩ ↦ h.elim⟩⟩

theorem WellOrderedSubset.empty_isMin (X : Type) :
    @IsMin (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE
      (empty X) := by
  simp [IsMin.iff]
  intro W h
  rw [lt_iff_le_not_ge] at h
  apply h.2
  by_cases hW:Nonempty W.carrier
  . letI:=W.ord
    have:=WellFoundedLT.iff _ |>.mp W.wf .univ (by simp)
    obtain ⟨x,hx⟩:=this
    simp [IsMin.iff] at hx
    right
    refine ⟨x,?_⟩
    constructor
    . change (∅:Set X)=?_
      ext a
      simp
      exact hx a
    intro a
    have:=a.2
    change _∈∅ at this
    set b:=a.1
    simp at this
  left
  cases W with
  | mk car ord wf=>
    simp at hW
    have:car=∅:=by
      ext a
      simp
      exact hW _
    subst car
    have:ord=(empty X).ord:=by
      ext a
      exact a.2.elim
    subst ord
    rfl

/-- The maximal elements are precisely the well-orderings of all of X. -/
theorem WellOrderedSubset.isMax_iff_full (X : Type) (W : WellOrderedSubset X) :
    @IsMax (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE W ↔
    W.carrier = Set.univ := by
  letI:=W.ord
  letI:=W.wf
  simp [IsMax.iff]
  constructor
  . intro h
    contrapose! h
    have:∃x,x∉W.carrier:=by
      contrapose! h
      ext x
      simp [h x]
    obtain ⟨x₀,hx₀⟩:=this
    let W':=W.carrier∪{x₀}
    classical
    let LE:W'→W'→Prop:=fun u v↦
      if h:u.1∈W.carrier∧v.1∈W.carrier then
        W.ord.le ⟨u,h.1⟩ ⟨v,h.2⟩
      else
        v.1=x₀
    let LO:LinearOrder W':={
      le:=LE
      lt u v:=LE u v∧¬(LE v u)
      lt_iff_le_not_ge u v:=by rfl
      le_refl u:=by
        simp [LE]
        intro hu
        have:=u.2
        simp only [W',Set.mem_union] at this
        simp [hu] at this
        exact this
      le_antisymm u v:=by
        intro huv hvu
        simp [LE] at huv hvu
        by_cases h:u.1∈W.carrier∧v.1∈W.carrier
        . simp [h] at huv hvu
          have:=W.ord.le_antisymm _ _ huv hvu
          simp at this
          exact Subtype.val_inj.mp this
        simp [h] at huv
        rw [and_comm] at h
        simp [h] at hvu
        rw [←huv] at hvu
        exact Subtype.val_inj.mp hvu
      le_trans u v w:=by
        intro huv hvw
        simp [LE] at huv hvw ⊢
        by_cases h1:u.1∈W.carrier∧v.1∈W.carrier
        . simp [h1] at huv hvw ⊢
          by_cases h2:w.1∈W.carrier
          . simp [h2] at hvw ⊢
            exact huv.trans hvw
          simp [h2] at hvw ⊢
          exact hvw
        simp [h1] at huv
        have hv:v.1∉W.carrier:=by
          rw [huv]
          exact hx₀
        simp [hv] at hvw
        have hw:w.1∉W.carrier:=by
          rw [hvw]
          exact hx₀
        simp [hw]
        exact hvw
      le_total u v:=by
        simp [LE]
        by_cases h:u.1∈W.carrier∧v.1∈W.carrier
        . simp [h]
          exact W.ord.le_total _ _
        simp [h]
        rw [and_comm] at h
        simp [h]
        contrapose! h
        constructor
        . have:=v.2
          simp only [W',Set.mem_union] at this
          simp [h.1] at this
          exact this
        have:=u.2
        simp only [W',Set.mem_union] at this
        simp [h.2] at this
        exact this
      toDecidableLE u v:=by
        infer_instance
    }
    use {
      carrier:=W'
      ord:=LO
      wf:=by
        rw [WellFoundedLT.iff]
        intro A hA
        let B:Set (W.carrier):={x|x.1∈(A:Set X)}
        by_cases hB:B.Nonempty
        . have:=WellFoundedLT.iff _ |>.mp W.wf B hB
          obtain ⟨x,hx⟩:=this
          have:=x.2
          simp only [B,Set.mem_setOf] at this
          simp at this
          obtain ⟨hxW',hxA⟩:=this
          use ⟨⟨x,hxW'⟩,hxA⟩
          simp [IsMin.iff] at hx ⊢
          intro a haW' haA
          change LE _ _
          simp [LE]
          have:=haW'
          simp [W'] at this
          rcases this with h|h
          . simp [h,hx₀]
          simp [h]
          exact hx a h (by simp [B,haW',haA])
        rw [Set.not_nonempty_iff_eq_empty] at hB
        simp [B] at hB
        rw [Set.eq_empty_iff_forall_notMem] at hB
        simp at hB
        replace hB:∀a:A,a=x₀:=by
          intro a
          have:=a.1.2
          simp [W'] at this
          rcases this with h|h
          . exact h
          specialize hB a h (by simp [W',h])
          simp at hB
        use ⟨⟨x₀,by simp [W']⟩,by
          contrapose! hA
          ext a
          simp
          intro ha
          specialize hB ⟨a,ha⟩
          simp at hB
          apply hA
          grind
        ⟩
        simp [IsMin.iff]
        intro a haW' haA
        specialize hB ⟨⟨a,haW'⟩,haA⟩
        simp at hB
        change LE _ _
        simp [LE,hx₀,hB]
    }
    rw [lt_iff_le_and_ne]
    constructor
    . right
      refine ⟨⟨x₀,by simp [W']⟩,?_⟩
      constructor
      . ext a
        simp [W']
        constructor
        . intro h
          simp [h]
          rw [lt_iff_le_and_ne]
          constructor
          . change LE _ _
            simp [LE,hx₀]
          grind
        intro h
        obtain ⟨h,hlt⟩:=h
        change LE _ _∧¬(LE _ _) at hlt
        simp [LE,hx₀] at hlt
        simp [hlt] at h
        exact h
      intro a b ha hb
      change _↔LE _ _
      simp [LE]
    grind
  intro h W' hWW'
  rw [lt_iff_le_and_ne] at hWW'
  rcases hWW'.1 with hWW'|hWW'
  . tauto
  obtain ⟨x,hx,_⟩:=hWW'
  simp [h] at hx
  have:x.1∈(Set.univ:Set X):=by simp
  simp [hx] at this

/-- The well-ordering principle: every set has a well-ordering. -/
theorem well_ordering_principle (X : Type) :
    ∃ (l : LinearOrder X), @WellFoundedLT X l.toLT := by
  letI:Nonempty (WellOrderedSubset X):=
    Nonempty.intro (WellOrderedSubset.empty X)
  have:=Zorns_lemma (X:=WellOrderedSubset X) (by
    intro W hW
    let U:=⋃₀ ((fun w↦w.carrier) '' W)
    have hU(u:U):∃P∈W,u.1∈P.carrier:=by
      have:=u.2
      simp [U] at this
      exact this
    have hsub{P Q:WellOrderedSubset X} (hP:P∈W) (hQ:Q∈W):
      P.carrier⊆Q.carrier∨Q.carrier⊆P.carrier:=by
      rcases (hW.1 ⟨P,hP⟩ ⟨Q,hQ⟩) with h|h
      . simp at h
        rcases h with h|h
        . subst Q
          simp
        left
        exact h.subset.1
      simp at h
      rcases h with h|h
      . subst P
        simp
      right
      exact h.subset.1
    have hcom(u v:U):∃P∈W,u.1∈P.carrier∧v.1∈P.carrier:=by
      obtain ⟨P,hP,huP⟩:=hU u
      obtain ⟨Q,hQ,hvQ⟩:=hU v
      rcases (hsub hP hQ) with h|h
      . use Q
        simp [hQ,hvQ,h huP]
      use P
      simp [hP,huP,h hvQ]
    have hiff
      {P Q:WellOrderedSubset X}
      (hP:P∈W) (hQ:Q∈W)
      {u v:X}
      (huP:u∈P.carrier)
      (hvP:v∈P.carrier)
      (hvQ:v∈Q.carrier)
      (huQ:u∈Q.carrier):
      P.ord.le ⟨u,huP⟩ ⟨v,hvP⟩↔Q.ord.le ⟨u,huQ⟩ ⟨v,hvQ⟩:=by
      rcases (hW.1 ⟨P,hP⟩ ⟨Q,hQ⟩) with h|h
      . simp at h
        rcases h with h|h
        . subst Q
          rfl
        have hsub:=h.subset
        obtain ⟨_,_,h⟩:=h
        exact h _ _ _ _
      simp at h
      rcases h with h|h
      . subst P
        rfl
      have hsub:=h.subset
      obtain ⟨_,_,h⟩:=h
      symm
      exact h _ _ _ _
    let LE:U→U→Prop:=fun u v↦by
      choose P hPW huP hvP using hcom u v
      exact P.ord.le ⟨u,huP⟩ ⟨v,hvP⟩
    let LO:LinearOrder U:={
      le:=LE
      lt u v:=LE u v∧¬(LE v u)
      lt_iff_le_not_ge u v:=by rfl
      le_refl u:=by simp [LE]
      le_antisymm u v:=by
        intro huv hvu
        simp [LE] at huv hvu
        have hP:=hcom u v |>.choose_spec
        set P:=hcom u v |>.choose
        change P.ord.le ⟨u,hP.2.1⟩ ⟨v,hP.2.2⟩ at huv
        have hQ:=hcom v u |>.choose_spec
        set Q:=hcom v u |>.choose
        change Q.ord.le ⟨v,hQ.2.1⟩ ⟨u,hQ.2.2⟩ at hvu
        specialize hiff hP.1 hQ.1 hP.2.1 hP.2.2 hQ.2.1 hQ.2.2
        replace huv:=hiff.mp huv
        have:=Q.ord.le_antisymm _ _ huv hvu
        simp at this
        exact Subtype.coe_inj.mp this
      le_trans u v w:=by
        intro huv hvw
        simp [LE] at huv hvw ⊢
        have hP:=hcom u v |>.choose_spec
        set P:=hcom u v |>.choose
        change P.ord.le ⟨u,hP.2.1⟩ ⟨v,hP.2.2⟩ at huv
        have hQ:=hcom v w |>.choose_spec
        set Q:=hcom v w |>.choose
        change Q.ord.le ⟨v,hQ.2.1⟩ ⟨w,hQ.2.2⟩ at hvw
        have hR:=hcom u w |>.choose_spec
        set R:=hcom u w |>.choose
        change R.ord.le ⟨u,hR.2.1⟩ ⟨w,hR.2.2⟩
        rcases (hsub hP.1 hQ.1) with h|h
        . replace huv:=hiff hP.1 hQ.1 hP.2.1 hP.2.2 hQ.2.1 (h hP.2.1) |>.mp huv
          have huw:=Q.ord.le_trans _ _ _ huv hvw
          exact (hiff hQ.1 hR.1 (h hP.2.1) hQ.2.2 hR.2.2 hR.2.1).mp huw
        replace hvw:=hiff hQ.1 hP.1 hQ.2.1 hQ.2.2 (h hQ.2.2) hP.2.2 |>.mp hvw
        have huw:=P.ord.le_trans _ _ _ huv hvw
        exact (hiff hP.1 hR.1 hP.2.1 (h hQ.2.2) hR.2.2 hR.2.1).mp huw
      le_total u v:=by
        simp [LE]
        have hP:=hcom u v |>.choose_spec
        set P:=hcom u v |>.choose
        rcases (P.ord.le_total ⟨u,hP.2.1⟩ ⟨v,hP.2.2⟩) with h|h
        . left
          exact h
        right
        have hQ:=hcom v u |>.choose_spec
        set Q:=hcom v u |>.choose
        exact (hiff hP.1 hQ.1 hP.2.2 hP.2.1 hQ.2.2 hQ.2.1).mp h
      toDecidableLE:=by infer_instance
    }
    have WF:WellFoundedLT U:=by
      rw [WellFoundedLT.iff]
      intro V hV
      let u:=hV.some
      obtain ⟨P,hP,huP⟩:=hU u
      letI:=P.ord
      let V':Set (P.carrier):={x|x.1∈(V:Set X)}
      have:=WellFoundedLT.iff _ |>.mp P.wf V' (by
        use ⟨u,huP⟩
        simp [V']
        exact hV.some_mem
      )
      obtain ⟨x,hx⟩:=this
      have:=x.2
      simp only [V',Set.mem_setOf] at this
      simp at this
      obtain ⟨hxU,hxV⟩:=this
      use ⟨⟨x,hxU⟩,hxV⟩
      simp [IsMin.iff] at hx ⊢
      intro y hyU hyV
      obtain ⟨Q,hQ,hyQ⟩:=hU ⟨y,hyU⟩
      letI:=Q.ord
      change LE _ _
      simp [LE]
      have hR:=hcom ⟨_,hxU⟩ ⟨_,hyU⟩ |>.choose_spec
      set R:=hcom ⟨_,hxU⟩ ⟨_,hyU⟩ |>.choose
      change R.ord.le ⟨_,hR.2.1⟩ ⟨_,hR.2.2⟩
      rcases (hW.1 ⟨P,hP⟩ ⟨Q,hQ⟩) with h|h
      . simp at h
        rcases h with h|h
        . subst Q
          specialize hx y hyQ (by simp [V',hyU,hyV])
          replace hx:=Subtype.coe_le_coe.mpr hx
          simp at hx
          exact (hiff hP hR.1 x.1.2 hyQ hR.2.2 hR.2.1).mp hx
        by_cases hy:y∈P.carrier
        . specialize hx y hy (by simp [V',hyU,hyV])
          replace hx:=Subtype.coe_le_coe.mpr hx
          simp at hx
          exact (hiff hP hR.1 x.1.2 hy hR.2.2 hR.2.1).mp hx
        obtain ⟨x₀,hx₀,_⟩:=h
        have hx₀y:Q.ord.le x₀ ⟨_,hyQ⟩:=by
          contrapose! hy
          simp [hx₀,hyQ,hy]
        have:=x.1.2
        simp [hx₀] at this
        obtain ⟨hxQ,hxx₀⟩:=this
        have hxy:=Q.ord.le_trans _ _ _ hxx₀.le hx₀y
        exact (hiff hQ hR.1 hxQ hyQ hR.2.2 hR.2.1).mp hxy
      replace h:Q.carrier⊆P.carrier:=by
        simp at h
        rcases h with h|h
        . subst Q; simp
        exact h.subset.1
      specialize hx y (h hyQ) (by simp [V',hyU,hyV])
      replace hx:=Subtype.coe_le_coe.mpr hx
      simp at hx
      exact (hiff hP hR.1 x.1.2 (h hyQ) hR.2.2 hR.2.1).mp hx
    use {
      carrier:=U
      ord:=LO
      wf:=WF
    }
    intro V hV
    by_cases hVU:V.carrier=U
    . left
      cases V with
      | mk V ord wf=>
        simp at hVU
        subst V
        have:ord=LO:=by
          ext u v
          change _↔LE _ _
          simp [LE]
          have hP:=hcom u v |>.choose_spec
          set P:=hcom u v |>.choose
          change _↔P.ord.le _ _
          exact hiff hV hP.1 u.2 v.2 hP.2.2 hP.2.1
        subst ord
        rfl
    right
    let U':Set U:={x|x.1∉V.carrier}
    have:=WellFoundedLT.iff _ |>.mp WF U' (by
      contrapose! hVU
      replace hVU:=Set.eq_empty_iff_forall_notMem.mp hVU
      simp [U'] at hVU
      ext u
      constructor
      . intro h
        simp [U]
        refine ⟨V,hV,h⟩
      intro h
      exact hVU _ h
    )
    choose x₀ hx₀ using this
    simp [IsMin.iff] at hx₀
    have hx₀U:x₀.1.1∈U:=by simp
    have hx₀V:=by
      have:=x₀.2
      simp only [U',Set.mem_setOf] at this
      exact this
    refine ⟨⟨x₀,hx₀U⟩,?_,by
      intro u v huU hvU
      simp at huU hvU
      change _↔LE _ _
      simp [LE]
      have hP:=hcom ⟨_,huU⟩ ⟨_,hvU⟩ |>.choose_spec
      set P:=hcom ⟨_,huU⟩ ⟨_,hvU⟩ |>.choose
      change _↔P.ord.le _ _
      exact hiff hV hP.1 _ _ _ _
    ⟩
    ext u
    simp
    constructor
    . intro huV
      have huU:u∈U:=by simp [U]; refine ⟨V,hV,huV⟩
      refine ⟨huU,?_⟩
      by_contra! hx₀u
      change LE _ _ at hx₀u
      simp [LE] at hx₀u
      have hP:=hcom ⟨_,hx₀U⟩ ⟨_,huU⟩ |>.choose_spec
      set P:=hcom ⟨_,hx₀U⟩ ⟨_,huU⟩ |>.choose
      change P.ord.le _ _ at hx₀u
      letI:=P.ord
      apply hx₀V
      rcases (hW.1 ⟨V,hV⟩ ⟨P,hP.1⟩) with h|h
      . simp at h
        rcases h with h|h
        . have:=hP.2.1
          rw [←h] at this
          exact this
        obtain ⟨x,hx,_⟩:=h
        simp [hx] at huV ⊢
        obtain ⟨_,hux⟩:=huV
        refine ⟨hP.2.1,?_⟩
        exact lt_of_le_of_lt hx₀u hux
      simp at h
      rcases h with h|h
      . have:=hP.2.1
        rw [h] at this
        exact this
      obtain ⟨x,hx,_⟩:=h
      have:=hP.2.1
      simp [hx] at this
      obtain ⟨h,_⟩:=this
      exact h
    intro h
    obtain ⟨huU,hux₀⟩:=h
    contrapose! hux₀
    specialize hx₀ u huU (by simp [U',hux₀])
    exact Subtype.coe_le_coe.mpr hx₀
  )
  obtain ⟨l,hl⟩:=this
  have hfull:=l.isMax_iff_full.mp hl
  letI:=l.ord
  letI:=l.ord.toPartialOrder
  let LE:X→X→Prop:=fun x y↦
    l.ord.le ⟨x,by simp [hfull]⟩ ⟨y,by simp [hfull]⟩
  let LO:LinearOrder X:={
    le:=LE
    lt x y:=LE x y∧¬(LE y x)
    lt_iff_le_not_ge x y:=by rfl
    le_refl x:=by simp [LE]
    le_antisymm x y:=by
      intro hxy hyx
      simp [LE] at hxy hyx
      have:=l.ord.le_antisymm _ _ hxy hyx
      simp at this
      exact this
    le_trans x y z:=by
      intro hxy hyz
      simp [LE] at hxy hyz ⊢
      exact l.ord.le_trans _ _ _ hxy hyz
    le_total x y:=by
      simp [LE]
      exact l.ord.le_total _ _
    toDecidableLE:=by infer_instance
  }
  use LO
  rw [WellFoundedLT.iff]
  intro A hA
  let A':Set l.carrier:={x|x.1∈A}
  have:=WellFoundedLT.iff _ |>.mp l.wf A' (by
    let x:=hA.some
    use ⟨x,by simp [hfull]⟩
    simp [A']
    exact hA.some_mem
  )
  obtain ⟨x,hx⟩:=this
  use ⟨x.1.1,by
    have:=x.2
    simp only [A',Set.mem_setOf] at this
    exact this
  ⟩
  simp [IsMin.iff] at hx ⊢
  intro y hyA
  change LE _ _
  simp [LE]
  specialize hx y (by simp [hfull]) (by simp [A',hyA])
  replace hx:=Subtype.coe_le_coe.mpr hx
  replace hx:=Subtype.coe_le_coe.mpr hx
  exact hx

/-- Well-ordering principle implies axiom of choice. Well-order the disjoint union
`Σ i, X i`, then pick the minimum of each fiber. -/
theorem axiom_of_choice_of_well_ordering
    (hwo : ∀ T : Type, ∃ (l : LinearOrder T), @WellFoundedLT T l.toLT)
    {I : Type} {X : I → Type} (hne : ∀ i, Nonempty (X i)) :
    Nonempty (∀ i, X i) := by
  specialize hwo (Σ i,X i)
  obtain ⟨l,hl⟩:=hwo
  rw [WellFoundedLT.iff] at hl
  use (fun i↦by
    let A:Set (Σ i,X i):={p|p.1=i}
    specialize hl A (by
      specialize hne i
      use ⟨i,hne.some⟩
      simp [A]
    )
    choose x _ using hl
    have hx:=x.2
    simp only [A,Set.mem_setOf] at hx
    rw [←hx]
    exact x.1.2
  )

/-- Exercise 8.5.20 -/
theorem maximal_disjoint_subcollection {X : Type} (Ω : Set (Set X)) (hne : ∅ ∉ Ω) :
    ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
      (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty) := by
  by_contra! h
  let Ξ:Set (Set (Set X)):={Ω'|Ω'⊆Ω∧Ω'.Pairwise Disjoint}
  have hΞ:Nonempty Ξ:=by
    use ∅
    simp [Ξ]
  have:=Zorns_lemma (X:=Ξ) (by
    intro P hP
    let U:=⋃₀ (Subtype.val '' P)
    have hU:U∈Ξ:=by
      simp [Ξ]
      constructor
      . intro A hAU
        simp [U] at hAU
        obtain ⟨V,⟨hVΞ,hVP⟩,hAV⟩:=hAU
        simp [Ξ] at hVΞ
        exact hVΞ.1 hAV
      intro A hAU B hBU hAB
      simp [U] at hAU hBU
      obtain ⟨V,⟨hVΞ,hVP⟩,hAV⟩:=hAU
      obtain ⟨W,⟨hWΞ,hWP⟩,hBW⟩:=hBU
      simp [Ξ] at hVΞ hWΞ
      rcases (hP.1 ⟨_,hVP⟩ ⟨_,hWP⟩) with h|h
      . simp at h
        exact hWΞ.2 (h hAV) hBW hAB
      simp at h
      exact hVΞ.2 hAV (h hBW) hAB
    use ⟨U,hU⟩
    intro V hVP
    apply Subtype.coe_le_coe.mp
    simp
    intro A hAV
    simp [U]
    refine ⟨V.1,⟨V.2,hVP⟩,hAV⟩
  )
  obtain ⟨U,hmax⟩:=this
  have hU:=U.2
  simp only [Ξ,Set.mem_setOf] at hU
  simp [IsMax.iff] at hmax
  specialize h U hU.1 hU.2
  obtain ⟨C,hC⟩:=h
  specialize hmax (U.1∪{C}) (by
    simp [Ξ]
    constructor
    . intro A hA
      simp at hA
      rcases hA with hA|hA
      . subst A
        exact hC.1
      exact hU.1 hA
    intro A hA B hB hAB
    simp at hA hB
    rcases hA with hA|hA
    . subst A
      rcases hB with hB|hB
      . subst B
        simp at hAB
      rw [Set.disjoint_iff_inter_eq_empty]
      exact hC.2 B hB
    rcases hB with hB|hB
    . subst B
      rw [Set.disjoint_iff_inter_eq_empty,Set.inter_comm]
      exact hC.2 A hA
    exact hU.2 hA hB hAB
  )
  apply hmax
  apply Subtype.coe_lt_coe.mp
  rw [lt_iff_le_and_ne]
  simp
  intro h
  have:C∈insert C U.1:=by simp
  rw [←h] at this
  replace this:=hC.2 C this
  simp at this
  subst C
  exact hne hC.1

/-- The maximal disjoint subcollection property implies Exercise 8.4.2, hence is
equivalent to the axiom of choice. -/
theorem exists_set_singleton_intersect_of_maximal_disjoint
    (hmds : ∀ (X : Type) (Ω : Set (Set X)), ∅ ∉ Ω →
      ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
        (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty))
    {I U : Type} {X : I → Set U}
    (hXd : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
    ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by
  specialize hmds (Set U) {P|∃i,∃x∈X i,(∀A∈P,A=X i∨A={x})∧X i∈P∧{x}∈P} (by simp)
  obtain ⟨O,hO,hOd,hC⟩:=hmds
  let Y:Set U:={x|∃P∈O,{x}∈P}
  use Y
  intro i
  specialize hne i
  have hinter:(Y∩(X i)).Nonempty:=by
    by_contra! h
    rw [Set.eq_empty_iff_forall_notMem] at h
    simp [Y] at h
    specialize hC ({X i}∪{{hne.some.1}}) (by
      simp
      refine ⟨i,hne.some,hne.some.2,?_⟩
      simp
    )
    obtain ⟨A,hAO,hinter⟩:=hC
    simp at hinter
    replace hO:=hO hAO
    simp at hO
    obtain ⟨j,x,hxX,hall,hXA,hxA⟩:=hO
    specialize h x A hAO hxA
    apply h
    have hij:i=j:=by
      by_contra hij
      specialize hXd (x:=i) (by simp) (y:=j) (by simp) hij
      rw [Function.onFun_apply] at hXd
      have hy:=hinter.some_mem
      set y:=hinter.some
      simp at hy
      obtain ⟨hy,hyA⟩:=hy
      specialize hall y hyA
      rcases hy with hy|hy
      . rw [Set.disjoint_iff_forall_ne] at hXd
        rcases hall with hall|hall
        . rw [hall] at hy
          specialize hXd hne.some.2 (b:=hne.some) (by rw [hy]; simp)
          simp at hXd
        simp [hall] at hy
        specialize hXd (a:=x) (by rw [hy]; exact hne.some.2) hxX
        simp at hXd
      rcases hall with hall|hall
      . rw [hall] at hy
        rw [hy] at hXd
        simp at hXd
        simp [hXd] at hne
      rw [hall] at hy
      rw [Set.disjoint_iff_forall_ne] at hXd
      specialize hXd (a:=x) (by rw [←hy]; simp) hxX
      simp at hXd
    subst j
    exact hxX
  have hx:=hinter.some_mem
  set x:=hinter.some
  obtain ⟨hxY,hxX⟩:=hx
  simp [Y] at hxY
  obtain ⟨Q,hQO,hxQ⟩:=hxY
  obtain ⟨j,y,hyX,hall,hXQ,hzQ⟩:=hO hQO
  have hij:i=j:=by
    specialize hall _ hxQ
    by_contra hij
    specialize hXd (x:=i) (by simp) (y:=j) (by simp) hij
    rw [Function.onFun_apply,Set.disjoint_iff_forall_ne] at hXd
    rcases hall with hall|hall
    . specialize hXd hxX (b:=x) (by rw [←hall]; simp)
      simp at hXd
    simp at hall
    subst y
    specialize hXd hxX hyX
    simp at hXd
  subst j
  simp
  use x
  ext a
  simp
  constructor
  . intro h
    obtain ⟨haY,haX⟩:=h
    simp [Y] at haY
    obtain ⟨P,hPO,haP⟩:=haY
    obtain ⟨j,y',hy'X,hall',hXP,hyP⟩:=hO hPO
    have hij:i=j:=by
      specialize hall' {a} haP
      by_contra hij
      specialize hXd (x:=i) (by simp) (y:=j) (by simp) hij
      rw [Function.onFun_apply,Set.disjoint_iff_forall_ne] at hXd
      rcases hall' with hall|hall
      . specialize hXd haX (b:=a) (by rw [←hall]; simp)
        simp at hXd
      simp at hall
      subst y'
      specialize hXd haX hy'X
      simp at hXd
    subst j
    have hPQ:P=Q:=by
      by_contra hPQ
      specialize hOd hPO hQO hPQ
      rw [Set.disjoint_iff_forall_ne] at hOd
      specialize hOd hXP hXQ
      simp at hOd
    subst Q
    rcases hall' _ haP with ha|ha
    rw [←ha] at hxX
    simp at hxX
    exact hxX.symm
    rcases hall _ hxQ with hx|hx
    . rw [←hx] at haX
      simp at haX
      exact haX
    rcases hall _ hyP with hy'|hy'
    . rw [←hy'] at haX hxX
      simp at haX hxX
      simp [haX,hxX]
    simp at ha hx hy'
    simp [ha,hx,hy']
  intro h
  subst a
  tauto

end Chapter8
