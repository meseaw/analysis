import Mathlib.Tactic
import Analysis.Section_3_1

/-!
# Analysis I, Section 3.2: Russell's paradox

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

This section is mostly optional, though it does make explicit the axiom of foundation which is
used in a minor role in an exercise in Section 3.5.

Main constructions and results of this section:

- Russell's paradox (ruling out the axiom of universal specification).
- The axiom of regularity (foundation) - an axiom designed to avoid Russell's paradox.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object)

variable [SetTheory]

/-- Axiom 3.8 (Universal specification) -/
abbrev axiom_of_universal_specification : Prop :=
  ∀ P : Object → Prop, ∃ A : Set, ∀ x : Object, x ∈ A ↔ P x

theorem Russells_paradox : ¬ axiom_of_universal_specification := by
  -- This proof is written to follow the structure of the original text.
  intro h
  set P : Object → Prop := fun x ↦ ∃ X:Set, x = X ∧ x ∉ X
  choose Ω hΩ using h P
  by_cases h: (Ω:Object) ∈ Ω
  . have : P (Ω:Object) := (hΩ _).mp h
    obtain ⟨ Ω', ⟨ hΩ1, hΩ2⟩ ⟩ := this
    simp at hΩ1
    rw [←hΩ1] at hΩ2
    contradiction
  have : P (Ω:Object) := by use Ω
  rw [←hΩ] at this
  contradiction

/-- Axiom 3.9 (Regularity) -/
theorem SetTheory.Set.axiom_of_regularity {A:Set} (h: A ≠ ∅) :
    ∃ x:A, ∀ S:Set, x.val = S → Disjoint S A := by
  choose x h h' using regularity_axiom A (nonempty_def h)
  use ⟨x, h⟩
  intro S hS; specialize h' S hS
  rw [disjoint_iff, eq_empty_iff_forall_notMem]
  contrapose! h'; simp at h'
  aesop

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the empty set.
-/
theorem SetTheory.Set.emptyset_exists (h: axiom_of_universal_specification):
    ∃ (X:Set), ∀ x, x ∉ X := by
  let P:Object→Prop:=fun x↦False
  choose Q hQ using h P
  use Q
  intro x hx
  exact (hQ x).mp hx

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the singleton set.
-/
theorem SetTheory.Set.singleton_exists (h: axiom_of_universal_specification) (x:Object):
    ∃ (X:Set), ∀ y, y ∈ X ↔ y = x := by
  let P:Object→Prop:=fun y↦y=x
  choose Q hQ using h P
  use Q

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the pair set.
-/
theorem SetTheory.Set.pair_exists (h: axiom_of_universal_specification) (x₁ x₂:Object):
    ∃ (X:Set), ∀ y, y ∈ X ↔ y = x₁ ∨ y = x₂ := by
  let P:Object→Prop:=fun y↦y=x₁∨y=x₂
  choose Q hQ using h P
  use Q

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the union operation.
-/
theorem SetTheory.Set.union_exists (h: axiom_of_universal_specification) (A B:Set):
    ∃ (Z:Set), ∀ z, z ∈ Z ↔ z ∈ A ∨ z ∈ B := by
  let P:Object→Prop:=fun y↦(y∈A)∨(y∈B)
  choose Q hQ using h P
  use Q

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the specify operation.
-/
theorem SetTheory.Set.specify_exists (h: axiom_of_universal_specification) (A:Set) (P: A → Prop):
    ∃ (Z:Set), ∀ z, z ∈ Z ↔ ∃ h : z ∈ A, P ⟨ z, h ⟩ := by
  let F:Object→Prop:=fun y↦∃h:y∈A,P ⟨y,h⟩
  choose Q hQ using h F
  use Q

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the replace operation.
-/
theorem SetTheory.Set.replace_exists (h: axiom_of_universal_specification) (A:Set)
  (P: A → Object → Prop) (hP: ∀ x y y', P x y ∧ P x y' → y = y') :
    ∃ (Z:Set), ∀ y, y ∈ Z ↔ ∃ a : A, P a y := by
  let F:Object→Prop:=fun y↦∃a:A,P a y
  choose Q hQ using h F
  use Q

/-- Exercise 3.2.2 (no set contains itself) -/
theorem SetTheory.Set.not_mem_self (A:Set) : (A:Object) ∉ A := by
  by_contra h
  have hA:=(mem_singleton A A).mpr (by rfl)
  have hne:=nonempty_of_inhabited hA
  obtain ⟨x,hx⟩:=axiom_of_regularity hne
  have:x=(set_to_object A):=by aesop
  rw [this] at hx
  have:=hx A (by rfl)
  rw [disjoint_iff] at this
  have hin:set_to_object A∈A∩{set_to_object A}:=by
    rw [mem_inter]
    tauto
  exact nonempty_of_inhabited hin this

/-- Exercise 3.2.2 (no two sets contain each other) -/
theorem SetTheory.Set.not_mem_mem (A B:Set) : (A:Object) ∉ B ∨ (B:Object) ∉ A := by
  by_contra h
  simp at h
  obtain ⟨hab,hba⟩:=h
  let C:Set:={set_to_object A, set_to_object B}
  have hac:=(mem_pair A A B).mpr (by tauto)
  have hne:=nonempty_of_inhabited hac
  obtain ⟨x,hx⟩:=axiom_of_regularity hne
  have:(x=set_to_object A)∨(x=set_to_object B):=by aesop
  rcases this with ha|hb
  . rw [ha] at hx
    have:=hx A (by rfl)
    rw [disjoint_iff] at this
    have hin:set_to_object B∈A∩C:=by
      dsimp [C]
      simp
      tauto
    exact nonempty_of_inhabited hin this
  . rw [hb] at hx
    have:=hx B (by rfl)
    rw [disjoint_iff] at this
    have hin:set_to_object A∈B∩C:=by
      dsimp [C]
      simp
      tauto
    exact nonempty_of_inhabited hin this

/-- Exercise 3.2.3 (universal specification) -/
theorem SetTheory.Set.univ_iff : axiom_of_universal_specification ↔
  ∃ (U:Set), ∀ x, x ∈ U := by
  constructor
  . intro h
    let F:Object→Prop:=fun y↦True
    choose Q hQ using h F
    use Q
    aesop
  . intro h
    obtain ⟨U,hU⟩:=h
    unfold axiom_of_universal_specification
    intro P
    let P':U→Prop:=fun x=>P x.val
    use specify U P'
    intro x
    simp
    constructor
    . intro h
      obtain ⟨hx,hp⟩:=h
      exact hp
    . intro h
      use hU x

/-- Exercise 3.2.3 (there is no universal set) -/
theorem SetTheory.Set.no_univ : ¬ ∃ (U:Set), ∀ (x:Object), x ∈ U := by
  by_contra
  apply Russells_paradox
  rw [univ_iff]
  exact this


end Chapter3
