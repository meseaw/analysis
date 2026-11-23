import Mathlib.Tactic
import Analysis.Section_3_1

/-!
# Analysis I, Section 3.4: Images and inverse images

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Images and inverse images of (Mathlib) functions, within the framework of Section 3.1 set
  theory. (The Section 3.3 functions are now deprecated and will not be used further.)
- Connection with Mathlib's image {syntax term}`f '' S` and preimage {syntax term}`f ⁻¹' S` notions.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

/-- Definition 3.4.1.  Interestingly, the definition does not require {lean}`S` to be a subset of {lean}`X`. -/
abbrev SetTheory.Set.image {X Y:Set} (f:X → Y) (S: Set) : Set :=
  X.replace (P := fun x y ↦ f x = y ∧ x.val ∈ S) (by simp_all)

/-- Definition 3.4.1 -/
theorem SetTheory.Set.mem_image {X Y:Set} (f:X → Y) (S: Set) (y:Object) :
    y ∈ image f S ↔ ∃ x:X, x.val ∈ S ∧ f x = y := by
  grind [replacement_axiom]

/-- Alternate definition of image using axiom of specification -/
theorem SetTheory.Set.image_eq_specify {X Y:Set} (f:X → Y) (S: Set) :
    image f S = Y.specify (fun y ↦ ∃ x:X, x.val ∈ S ∧ f x = y) := by
  ext y
  rw [mem_image]
  constructor
  . intro h
    obtain ⟨x,hx⟩:=h
    rw [←hx.2]
    simp
    constructor
    . exact (f x).property
    . use x
      simp [hx.1]
      exact x.property
  . intro h
    simp at h
    obtain ⟨hy,h⟩:=h
    obtain ⟨a,has,h⟩:=h
    obtain ⟨hax,h⟩:=h
    use ⟨a,hax⟩
    simp [has,h]

/--
  Connection with Mathlib's notion of image.  Note the need to utilize the {name}`Subtype.val` coercion
  to make everything type consistent.
-/
theorem SetTheory.Set.image_eq_image {X Y:Set} (f:X → Y) (S: Set):
    (image f S: _root_.Set Object) = Subtype.val '' (f '' {x | x.val ∈ S}) := by
  ext; simp; grind

theorem SetTheory.Set.image_in_codomain {X Y:Set} (f:X → Y) (S: Set) :
    image f S ⊆ Y := by intro _ h; rw [mem_image] at h; grind

/-- Example 3.4.2 -/
abbrev f_3_4_2 : nat → nat := fun n ↦ (2*n:ℕ)

theorem SetTheory.Set.image_f_3_4_2 : image f_3_4_2 {1,2,3} = {2,4,6} := by
  ext; simp only [mem_image, mem_triple, f_3_4_2]
  constructor
  · rintro ⟨_, (_ | _ | _), rfl⟩ <;> simp_all
  rintro (_ | _ | _); map_tacs [use 1; use 2; use 3]
  all_goals simp_all

/-- Example 3.4.3 is written using Mathlib's notion of image. -/
example : (fun n:ℤ ↦ n^2) '' {-1,0,1,2} = {0,1,4} := by aesop

theorem SetTheory.Set.mem_image_of_eval {X Y:Set} (f:X → Y) (S: Set) (x:X) :
    x.val ∈ S → (f x).val ∈ image f S := by
  intro hxs
  rw [mem_image]
  use x

theorem SetTheory.Set.mem_image_of_eval_counter :
    ∃ (X Y:Set) (f:X → Y) (S: Set) (x:X), ¬((f x).val ∈ image f S → x.val ∈ S) := by
  let X:Set:={0,1}
  let Y:Set:={0}
  let S:Set:={0}
  let f:X→Y:=fun _↦⟨0,by simp [Y]⟩
  let x:X:=⟨1,by simp [X]⟩
  refine ⟨X,Y,f,S,x,?_⟩
  rw [Classical.not_imp]
  constructor
  . rw [mem_image]
    use ⟨0,by simp [X]⟩
    simp [S,f]
  . simp [S,x]

/--
  Definition 3.4.4 (inverse images).
  Again, it is not required that {lean}`U` be a subset of {lean}`Y`.
-/
abbrev SetTheory.Set.preimage {X Y:Set} (f:X → Y) (U: Set) : Set := X.specify (P := fun x ↦ (f x).val ∈ U)

@[simp]
theorem SetTheory.Set.mem_preimage {X Y:Set} (f:X → Y) (U: Set) (x:X) :
    x.val ∈ preimage f U ↔ (f x).val ∈ U := by rw [specification_axiom']

/--
  A version of {name}`mem_preimage` that does not require {lean}`x` to be of type {lean}`X`.
-/
theorem SetTheory.Set.mem_preimage' {X Y:Set} (f:X → Y) (U: Set) (x:Object) :
    x ∈ preimage f U ↔ ∃ x': X, x'.val = x ∧ (f x').val ∈ U := by
  constructor
  . intro h; by_cases hx: x ∈ X
    . use ⟨ x, hx ⟩; have := mem_preimage f U ⟨ _, hx ⟩; simp_all
    . grind [specification_axiom]
  . rintro ⟨ x', rfl, hfx' ⟩; rwa [mem_preimage]

/-- Connection with Mathlib's notion of preimage. -/
theorem SetTheory.Set.preimage_eq {X Y:Set} (f:X → Y) (U: Set) :
    ((preimage f U): _root_.Set Object) = Subtype.val '' (f⁻¹' {y | y.val ∈ U}) := by
  ext; simp

theorem SetTheory.Set.preimage_in_domain {X Y:Set} (f:X → Y) (U: Set) :
    (preimage f U) ⊆ X := by intro _ _; aesop

/-- Example 3.4.6 -/
theorem SetTheory.Set.preimage_f_3_4_2 : preimage f_3_4_2 {2,4,6} = {1,2,3} := by
  ext; simp only [mem_preimage', mem_triple, f_3_4_2]; constructor
  · rintro ⟨x, rfl, (_ | _ | _)⟩ <;> simp_all <;> omega
  rintro (rfl | rfl | rfl); map_tacs [use 1; use 2; use 3]
  all_goals simp

theorem SetTheory.Set.image_preimage_f_3_4_2 :
    image f_3_4_2 (preimage f_3_4_2 {1,2,3}) ≠ {1,2,3} := by
  have:∀a:Object,a∈preimage f_3_4_2 {1,2,3}→a∈({1}:Set):=by
    intro a ha
    simp [preimage] at ha
    obtain ⟨l,h⟩:=ha
    rcases h with h1|h23
    . have:=congrArg nat_equiv h1
      simp at this
      have:=congrArg (fun x↦x.val) this
      simp at this
      have:a=1:=by tauto
      rw [this]
      simp
    . exfalso
      omega
  have:preimage f_3_4_2 {1,2,3}={1}:=by
    ext a
    constructor
    . exact this a
    . intro h
      simp at h
      rw [h]
      simp [preimage]
      use (1:Nat).property
      left
      rw [←nat_coe_eq_iff']
  rw [this]
  intro h
  have:image f_3_4_2 {1}={2}:=by
    ext a
    constructor
    . intro h
      rw [mem_image] at h
      obtain ⟨x,hx1,hxa⟩:=h
      have:x.val=1:=(mem_singleton x.val 1).mp hx1
      have:x=(1:Nat):=by rw [←coe_inj]; exact this
      rw [this] at hxa
      dsimp at hxa
      simp at hxa
      exact (mem_singleton a 2).mpr hxa.symm
    . intro h
      have:a=2:=(mem_singleton a 2).mp h
      rw [this,mem_image]
      use 1
      dsimp
      simp
  rw [h] at this
  have h1:1∈({2}:Set):=by rw [←this]; simp
  simp at h1

/-- Example 3.4.7 (using the Mathlib notion of preimage) -/
def examp : (fun n:ℤ ↦ n^2) ⁻¹' {0,1,4} = {-2,-1,0,1,2} := by
  ext; refine ⟨ ?_, by aesop ⟩; rintro (_ | _ | h)
  on_goal 3 => have : 2 ^ 2 = (4:ℤ) := (by norm_num); rw [←h, sq_eq_sq_iff_eq_or_eq_neg] at this
  all_goals aesop

example : (fun n:ℤ ↦ n^2) ⁻¹' ((fun n:ℤ ↦ n^2) '' {-1,0,1,2}) ≠ {-1,0,1,2} := by
  have:(fun n:ℤ↦n^2)''{-1,0,1,2}={0,1,4}:=by ext; all_goals aesop
  rw [this,examp]
  simp

instance SetTheory.Set.inst_pow : Pow Set Set where
  pow := pow

@[coe]
def SetTheory.Set.coe_of_fun {X Y:Set} (f: X → Y) : Object := function_to_object X Y f

/-- This coercion has to be a {name}`CoeOut` rather than a
{name}`Coe` because the input type {lean}`X → Y` contains
parameters not present in the output type {name}`Object` -/
instance SetTheory.Set.inst_coe_of_fun {X Y:Set} : CoeOut (X → Y) Object where
  coe := coe_of_fun

@[simp]
theorem SetTheory.Set.coe_of_fun_inj {X Y:Set} (f g:X → Y) : (f:Object) = (g:Object) ↔ f = g := by
  simp [coe_of_fun]

/-- Axiom 3.11 (Power set axiom) -/
@[simp]
theorem SetTheory.Set.powerset_axiom {X Y:Set} (F:Object) :
    F ∈ (X ^ Y) ↔ ∃ f: Y → X, f = F := SetTheory.powerset_axiom X Y F

/-- Example 3.4.9 -/
abbrev f_3_4_9_a : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 0, by simp ⟩

open Classical in
noncomputable abbrev f_3_4_9_b : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 0, by simp ⟩ else ⟨ 1, by simp ⟩

open Classical in
noncomputable abbrev f_3_4_9_c : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 1, by simp ⟩ else ⟨ 0, by simp ⟩

abbrev f_3_4_9_d : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 1, by simp ⟩

theorem SetTheory.Set.example_3_4_9 (F:Object) :
    F ∈ ({0,1}:Set) ^ ({4,7}:Set) ↔ F = f_3_4_9_a
    ∨ F = f_3_4_9_b ∨ F = f_3_4_9_c ∨ F = f_3_4_9_d := by
  rw [powerset_axiom]
  refine ⟨?_, by aesop ⟩
  rintro ⟨f, rfl⟩
  have h1 := (f ⟨4, by simp⟩).property
  have h2 := (f ⟨7, by simp⟩).property
  simp [coe_of_fun_inj] at *
  obtain _ | _ := h1 <;> obtain _ | _ := h2
  map_tacs [left; (right;left); (right;right;left); (right;right;right)]
  all_goals ext ⟨_, hx⟩; simp at hx; grind

/-- Exercise 3.4.6 (i). One needs to provide a suitable definition of the power set here. -/
def SetTheory.Set.powerset (X:Set) : Set :=
  (({0,1} ^ X): Set).replace (
    P := fun x y↦
      ∃S:Set,∃f:X→({0,1}:Set),(x:Object)=f∧y=S∧S⊆X∧
      ∀a,(f a).val=1↔a.val∈S
  ) (
    by
    intro x y y' h
    simp at h
    obtain ⟨hl,hr⟩:=h
    obtain ⟨Sl,fl,hfl,hSl,hlX,hl⟩:=hl
    obtain ⟨Sr,fr,hfr,hSr,hrX,hr⟩:=hr
    rw [hSl,hSr]
    simp
    ext a
    by_cases ha:a∈X
    . rw [←hl,←hr]
      have:=hfl.symm.trans hfr
      simp at this
      rw [this]
      exact ha
    . constructor
      . intro h
        exfalso
        exact ha (hlX a h)
      . intro h
        exfalso
        exact ha (hrX a h)
  )

open Classical in
/-- Exercise 3.4.6 (i) -/
@[simp]
theorem SetTheory.Set.mem_powerset {X:Set} (x:Object) :
    x ∈ powerset X ↔ ∃ Y:Set, x = Y ∧ Y ⊆ X := by
  rw [powerset]
  simp
  constructor
  . intro h
    obtain ⟨f,Y,hY,hYX,h⟩:=h
    use Y
  . intro h
    obtain ⟨Y,h⟩:=h
    refine ⟨?_,Y,h.1,h.2,?_⟩
    let f:X→({0,1}:Set):=fun x↦
      if x.val∈Y then
        ⟨1,by simp⟩
      else
        ⟨0,by simp⟩
    use f
    intro a ha
    simp
    by_cases hy:a∈Y
    . simp [hy]
    . simp [hy]

/-- Lemma 3.4.10 -/
theorem SetTheory.Set.exists_powerset (X:Set) :
   ∃ (Z: Set), ∀ x, x ∈ Z ↔ ∃ Y:Set, x = Y ∧ Y ⊆ X := by
  use powerset X; apply mem_powerset

/- As noted in errata, Exercise 3.4.6 (ii) is replaced by Exercise 3.5.11. -/

/-- Remark 3.4.11 -/
theorem SetTheory.Set.powerset_of_triple (a b c x:Object) :
    x ∈ powerset {a,b,c}
    ↔ x = (∅:Set)
    ∨ x = ({a}:Set)
    ∨ x = ({b}:Set)
    ∨ x = ({c}:Set)
    ∨ x = ({a,b}:Set)
    ∨ x = ({a,c}:Set)
    ∨ x = ({b,c}:Set)
    ∨ x = ({a,b,c}:Set) := by
  simp only [mem_powerset, subset_def, mem_triple]
  refine ⟨ ?_, by aesop ⟩
  rintro ⟨Y, rfl, hY⟩; by_cases a ∈ Y <;> by_cases b ∈ Y <;> by_cases c ∈ Y
  on_goal 8 => left
  on_goal 4 => right; left
  on_goal 6 => right; right; left
  on_goal 7 => right; right; right; left
  on_goal 2 => right; right; right; right; left
  on_goal 3 => right; right; right; right; right; left
  on_goal 5 => right; right; right; right; right; right; left
  on_goal 1 => right; right; right; right; right; right; right
  all_goals congr; ext; simp; grind

/-- Axiom 3.12 (Union) -/
theorem SetTheory.Set.union_axiom (A: Set) (x:Object) :
    x ∈ union A ↔ ∃ (S:Set), x ∈ S ∧ (S:Object) ∈ A := SetTheory.union_axiom A x

/-- Example 3.4.12 -/
theorem SetTheory.Set.example_3_4_12 :
    union { (({2,3}:Set):Object), (({3,4}:Set):Object), (({4,5}:Set):Object) } = {2,3,4,5} := by
  ext; simp [union_axiom]; aesop

/-- Connection with Mathlib union -/
theorem SetTheory.Set.union_eq (A: Set) :
    (union A : _root_.Set Object) =
    ⋃₀ { S : _root_.Set Object | ∃ S':Set, S = S' ∧ (S':Object) ∈ A } := by
  ext; simp [union_axiom, Set.mem_sUnion]; aesop

/-- Indexed union -/
abbrev SetTheory.Set.iUnion (I: Set) (A: I → Set) : Set :=
  union (I.replace (P := fun α S ↦ S = A α) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

theorem SetTheory.Set.mem_iUnion {I:Set} (A: I → Set) (x:Object) :
    x ∈ iUnion I A ↔ ∃ α:I, x ∈ A α := by
  rw [union_axiom]; constructor
  . simp_all [replacement_axiom]
  grind [replacement_axiom]

open Classical in
noncomputable abbrev SetTheory.Set.index_example : ({1,2,3}:Set) → Set :=
  fun i ↦ if i.val = 1 then {2,3} else if i.val = 2 then {3,4} else {4,5}

theorem SetTheory.Set.iUnion_example : iUnion {1,2,3} index_example = {2,3,4,5} := by
  apply ext; intros; simp [mem_iUnion, index_example, Insert.insert]
  refine ⟨ by aesop, ?_ ⟩; rintro (_ | _ | _); map_tacs [use 1; use 2; use 3]
  all_goals aesop

/-- Connection with Mathlib indexed union -/
theorem SetTheory.Set.iUnion_eq (I: Set) (A: I → Set) :
    (iUnion I A : _root_.Set Object) = ⋃ α, (A α: _root_.Set Object) := by
  ext; simp [mem_iUnion]

theorem SetTheory.Set.iUnion_of_empty (A: (∅:Set) → Set) : iUnion (∅:Set) A = ∅ := by
  ext; simp [mem_iUnion]

/-- Indexed intersection -/
noncomputable abbrev SetTheory.Set.nonempty_choose {I:Set} (hI: I ≠ ∅) : I :=
  ⟨(nonempty_def hI).choose, (nonempty_def hI).choose_spec⟩

abbrev SetTheory.Set.iInter' (I:Set) (β:I) (A: I → Set) : Set :=
  (A β).specify (P := fun x ↦ ∀ α:I, x.val ∈ A α)

noncomputable abbrev SetTheory.Set.iInter (I: Set) (hI: I ≠ ∅) (A: I → Set) : Set :=
  iInter' I (nonempty_choose hI) A

theorem SetTheory.Set.mem_iInter {I:Set} (hI: I ≠ ∅) (A: I → Set) (x:Object) :
    x ∈ iInter I hI A ↔ ∀ α:I, x ∈ A α := by
  simp
  intro h
  let a:=(nonempty_def hI).choose
  let ha:=(nonempty_def hI).choose_spec
  exact h a ha

/-- Exercise 3.4.1 -/
theorem SetTheory.Set.preimage_eq_image_of_inv {X Y V:Set} (f:X → Y) (f_inv: Y → X)
  (hf: Function.LeftInverse f_inv f ∧ Function.RightInverse f_inv f) (hV: V ⊆ Y) :
    image f_inv V = preimage f V := by
  simp [image,preimage]
  ext a
  simp
  constructor
  . intro h
    obtain ⟨y,h,hyv⟩:=h
    obtain ⟨hy,h⟩:=h
    have ha:=(f_inv ⟨y,hy⟩).property
    rw [h] at ha
    use ha
    have:f_inv ⟨y,hy⟩=⟨a,ha⟩:=by
      rw [←coe_inj,h]
    rw [←this,hf.2]
    exact hyv
  . intro h
    obtain ⟨ha,h⟩:=h
    use f ⟨a,ha⟩
    simp
    refine ⟨⟨hV (f ⟨a,ha⟩) h,by rw [hf.1]⟩,h⟩

/- Exercise 3.4.2.  State and prove an assertion connecting `preimage f (image f S)` and `S`. -/
theorem SetTheory.Set.preimage_of_image {X Y:Set} (f:X → Y) (S: Set) (hS: S ⊆ X) :
  S ⊆ preimage f (image f S) := by
  rw [subset_def]
  intro a ha
  simp [preimage,image]
  have:=hS a ha
  refine ⟨this,a,⟨⟨this,rfl⟩,ha⟩⟩

/- Exercise 3.4.2.  State and prove an assertion connecting `image f (preimage f U)` and `U`.
Interestingly, it is not needed for U to be a subset of Y. -/
theorem SetTheory.Set.image_of_preimage {X Y:Set} (f:X → Y) (U: Set) :
  image f (preimage f U) = U ∩ (image f X) := by
  ext a
  constructor
  . intro ha
    simp [preimage,image] at ha
    obtain ⟨b,ha⟩:=ha
    obtain ⟨hb,hf,_,hu⟩:=ha
    rw [hf] at hu
    rw [mem_inter]
    refine ⟨hu,?_⟩
    simp [image]
    refine ⟨b,hb,hf⟩
  . intro ha
    rw [mem_inter] at ha
    obtain ⟨hau,ha⟩:=ha
    simp [image] at ha
    obtain ⟨b,hbX,ha⟩:=ha
    simp [preimage,image]
    refine ⟨b,hbX,ha,hbX,by rw [ha]; exact hau⟩

/- Exercise 3.4.2.  State and prove an assertion connecting `preimage f (image f (preimage f U))` and `preimage f U`.
Interestingly, it is not needed for U to be a subset of Y. -/
theorem SetTheory.Set.preimage_of_image_of_preimage {X Y:Set} (f:X → Y) (U: Set) :
  preimage f U = preimage f (image f (preimage f U)) := by
  ext a
  constructor
  . have:preimage f U⊆X:=by
      rw [subset_def]
      intro a ha
      simp [preimage] at ha
      obtain ⟨ha,h⟩:=ha
      exact ha
    revert a
    exact preimage_of_image f (preimage f U) this
  . intro h
    rw [image_of_preimage] at h
    simp at h
    obtain ⟨haX,⟨hfU,b,⟨hbX,h⟩⟩⟩:=h
    simp
    refine ⟨haX,hfU⟩

/--
  Exercise 3.4.3.
-/
theorem SetTheory.Set.image_of_inter {X Y:Set} (f:X → Y) (A B: Set) :
    image f (A ∩ B) ⊆ (image f A) ∩ (image f B) := by
  rw [subset_def]
  intro x
  rw [mem_inter,mem_image]
  intro h
  obtain ⟨a,⟨ha,hf⟩⟩:=h
  rw [mem_inter] at ha
  constructor
  . rw [mem_image]
    refine ⟨a,⟨ha.1,hf⟩⟩
  . rw [mem_image]
    refine ⟨a,⟨ha.2,hf⟩⟩

theorem SetTheory.Set.image_of_diff {X Y:Set} (f:X → Y) (A B: Set) :
    (image f A) \ (image f B) ⊆ image f (A \ B) := by
  rw [subset_def]
  intro x
  rw [mem_sdiff,mem_image,mem_image]
  intro h
  obtain ⟨⟨a,⟨ha,hf⟩⟩,h⟩:=h
  rw [not_exists] at h
  simp at h
  rw [mem_image]
  use a
  rw [mem_sdiff]
  refine ⟨⟨ha,?_⟩,hf⟩
  intro hab
  apply h a a.property hab
  exact hf

theorem SetTheory.Set.image_of_union {X Y:Set} (f:X → Y) (A B: Set) :
    image f (A ∪ B) = (image f A) ∪ (image f B) := by
  ext X
  rw [mem_union,mem_image,mem_image,mem_image]
  constructor
  . intro h
    obtain ⟨a,⟨ha,hf⟩⟩:=h
    rw [mem_union] at ha
    rcases ha with ha|hb
    . left
      refine ⟨a,⟨ha,hf⟩⟩
    . right
      refine ⟨a,⟨hb,hf⟩⟩
  . intro h
    rcases h with ha|hb
    . obtain ⟨a,⟨ha,hf⟩⟩:=ha
      use a
      rw [mem_union]
      tauto
    . obtain ⟨a,⟨ha,hf⟩⟩:=hb
      use a
      rw [mem_union]
      tauto

open Classical in
def SetTheory.Set.image_of_inter' : Decidable (∀ X Y:Set, ∀ f:X → Y, ∀ A B: Set, image f (A ∩ B) = (image f A) ∩ (image f B)) := by
  -- The first line of this construction should be either `apply isTrue` or `apply isFalse`
  apply isFalse
  let A:Set:={0,1}
  let B:Set:={0,2}
  let X:Set:={0,1,2}
  let Y:Set:={0,1}
  let f:X→Y:=fun x↦
    if x.val=0 then
      ⟨0,by simp [Y]⟩
    else
      ⟨1,by simp [Y]⟩
  have hfa:image f A={0,1}:=by ext; all_goals aesop
  have hfb:image f B={0,1}:=by ext; all_goals aesop
  have:(image f A)∩(image f B)={0,1}:=by
    rw [hfa,hfb]
    simp
  have:image f (A∩B)≠(image f A)∩(image f B):=by
    rw [
      show A∩B={0} by ext; all_goals aesop,
      show image f {0}={0} by ext; all_goals aesop,
      this,
    ]
    intro h
    have:1∈({0}:Set):=by rw [h]; simp
    simp at this
  intro h
  apply this
  exact h X Y f A B

open Classical in
def SetTheory.Set.image_of_diff' : Decidable (∀ X Y:Set, ∀ f:X → Y, ∀ A B: Set, image f (A \ B) = (image f A) \ (image f B)) := by
  -- The first line of this construction should be either `apply isTrue` or `apply isFalse`
  apply isFalse
  let A:Set:={0,1}
  let B:Set:={0,2}
  let X:Set:={0,1,2}
  let Y:Set:={0,1}
  let f:X→Y:=fun x↦
    if x.val=0 then
      ⟨0,by simp [Y]⟩
    else
      ⟨1,by simp [Y]⟩
  have hfa:image f A={0,1}:=by ext; all_goals aesop
  have hfb:image f B={0,1}:=by ext; all_goals aesop
  have:(image f A)\(image f B)=∅:=by
    rw [hfa,hfb]
    ext
    all_goals aesop
  have:image f (A\B)≠(image f A)\(image f B):=by
    rw [
      show A\B={1} by ext; all_goals aesop,
      show image f {1}={1} by ext; all_goals aesop,
      this,
    ]
    have:1∈({1}:Set):=by simp
    exact nonempty_of_inhabited this
  intro h
  apply this
  exact h X Y f A B

/-- Exercise 3.4.4 -/
theorem SetTheory.Set.preimage_of_inter {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A ∩ B) = (preimage f A) ∩ (preimage f B) := by
  ext x
  rw [mem_inter]
  simp
  constructor
  . intro h
    obtain ⟨a,⟨ha,hb⟩⟩:=h
    refine ⟨⟨a,ha⟩,⟨a,hb⟩⟩
  . intro h
    obtain ⟨⟨hx,ha⟩,⟨_,hb⟩⟩:=h
    refine ⟨hx,⟨ha,hb⟩⟩

theorem SetTheory.Set.preimage_of_union {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A ∪ B) = (preimage f A) ∪ (preimage f B) := by
  ext x
  rw [mem_union]
  simp
  constructor
  . intro h
    obtain ⟨hx,h⟩:=h
    rcases h with ha|hb
    . left
      refine ⟨hx,ha⟩
    . right
      refine ⟨hx,hb⟩
  . intro h
    rcases h with ha|hb
    . obtain ⟨hx,ha⟩:=ha
      use hx
      tauto
    . obtain ⟨hx,hb⟩:=hb
      use hx
      tauto

theorem SetTheory.Set.preimage_of_diff {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A \ B) = (preimage f A) \ (preimage f B)  := by
  ext x
  constructor
  . intro h
    simp
    constructor
    . simp at h
      obtain ⟨hx,⟨ha,hb⟩⟩:=h
      refine ⟨hx,ha⟩
    . by_contra
      rw [not_forall] at this
      obtain ⟨hx,hf⟩:=this
      simp at hf
      simp at h
      obtain ⟨_,⟨ha,hb⟩⟩:=h
      exact hb hf
  . intro h
    simp at h
    obtain ⟨⟨hx,ha⟩,hb⟩:=h
    simp
    refine ⟨hx,⟨ha,hb hx⟩⟩

/-- Exercise 3.4.5 (image of a preimage) -/
theorem SetTheory.Set.image_preimage_of_surj {X Y:Set} (f:X → Y) :
    (∀ S, S ⊆ Y → image f (preimage f S) = S) ↔ Function.Surjective f := by
  constructor
  . intro h y
    let S:Set:={y.val}
    have:S⊆Y:=by
      rw [subset_def]
      intro x hx
      have:=(mem_singleton x y.val).mp hx
      rw [this]
      exact y.property
    have:=h S this
    have:y.val∈image f (preimage f S):=by
      rw [this]
      dsimp [S]
      simp
    rw [mem_image] at this
    obtain ⟨a,⟨ha,hf⟩⟩:=this
    rw [coe_inj] at hf
    refine ⟨a,hf⟩
  . intro h S hsy
    ext a
    simp
    constructor
    . intro h
      obtain ⟨b,⟨hbx,⟨hfa,⟨_,hfs⟩⟩⟩⟩:=h
      rw [hfa.symm]
      exact hfs
    . intro has
      have:=hsy a has
      have:=h ⟨a,this⟩
      obtain ⟨b,hb⟩:=this
      rw [←coe_inj] at hb
      refine ⟨b,b.property,⟨hb,⟨b.property,?_⟩⟩⟩
      rw [hb]
      simp
      exact has

/-- Exercise 3.4.5 (preimage of an image) -/
theorem SetTheory.Set.preimage_image_of_inj {X Y:Set} (f:X → Y) :
    (∀ S, S ⊆ X → preimage f (image f S) = S) ↔ Function.Injective f := by
  constructor
  . intro h x y hxy
    let S:Set:={x.val}
    have:S⊆X:=by
      rw [subset_def]
      intro a ha
      have:=(mem_singleton a x.val).mp ha
      rw [this]
      exact x.property
    have h:=h S this
    dsimp [S] at this
    have:image f {x.val}={(f x).val}:=by
      ext a
      rw [mem_image]
      have:=x.property
      simp [this]
      tauto
    rw [this] at h
    simp [preimage] at h
    dsimp [S] at h
    rw [Set.ext_iff,hxy] at h
    simp at h
    have h:=h y
    have h:=h.mp (by use y.property)
    rw [coe_inj] at h
    exact h.symm
  . intro h S hsx
    ext a
    simp
    constructor
    . intro h
      obtain ⟨hax,b,⟨⟨hbx,hf⟩,hbs⟩⟩:=h
      rw [coe_inj] at hf
      have:=h hf
      simp at this
      rw [this.symm]
      exact hbs
    . intro h
      have:=hsx a h
      refine ⟨this,a,⟨⟨this,rfl⟩,h⟩⟩

/-- Helper lemma for Exercise 3.4.7. -/
@[simp]
lemma SetTheory.Set.mem_powerset' {S S' : Set} : (S': Object) ∈ S.powerset ↔ S' ⊆ S := by
  simp [mem_powerset]

/-- Another helper lemma for Exercise 3.4.7. -/
lemma SetTheory.Set.mem_union_powerset_replace_iff {S : Set} {P : S.powerset → Object → Prop} {hP : _} {x : Object} :
    x ∈ union (S.powerset.replace (P := P) hP) ↔
    ∃ (S' : S.powerset) (U : Set), P S' U ∧ x ∈ U := by
  grind [union_axiom, replacement_axiom]

/-- Exercise 3.4.7 -/
theorem SetTheory.Set.partial_functions {X Y:Set} :
    ∃ Z:Set, ∀ F:Object, F ∈ Z ↔ ∃ X' Y':Set, X' ⊆ X ∧ Y' ⊆ Y ∧ ∃ f: X' → Y', F = f := by
  use union (X.powerset.replace (P:=fun x y↦
    ∃Ψ:Set,Ψ=x.val∧y=union (
      Y.powerset.replace (P:=fun y z↦
        ∃Ω Ξ:Set,Ω=y.val∧Ξ=z∧Ξ=Ω^Ψ
      ) (by
        intro F y y' h
        obtain ⟨⟨a,b,c,⟨d,e⟩⟩,⟨f,g,h,⟨i,j⟩⟩⟩:=h
        have:=c.trans h.symm
        simp at this
        rw [this] at e
        have:=e.trans j.symm
        rw [this] at d
        exact d.symm.trans i
      )
    )
  ) (by
    intro F y y' h
    obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩:=h
    rw [c,f]
    have:=b.trans e.symm
    simp at this
    rw [this]
  ))
  intro F
  rw [mem_union_powerset_replace_iff]
  simp
  constructor
  . intro h
    obtain ⟨X',hx,h⟩:=h
    rw [mem_union_powerset_replace_iff] at h
    simp at h
    obtain ⟨Y',⟨hy,⟨f,hf⟩⟩⟩:=h
    refine ⟨X',hx,Y',hy,f,hf.symm⟩
  . intro h
    obtain ⟨X',hx,Y',hy,f,hf⟩:=h
    refine ⟨X',hx,?_⟩
    rw [mem_union_powerset_replace_iff]
    simp
    refine ⟨Y',hy,f,hf.symm⟩

/--
  Exercise 3.4.8.  The point of this exercise is to prove it without using the
  pairwise union operation {kw (of := «term_∪_»)}`∪`.
-/
theorem SetTheory.Set.union_pair_exists (X Y:Set) : ∃ Z:Set, ∀ x, x ∈ Z ↔ (x ∈ X ∨ x ∈ Y) := by
  use union {(X:Object),(Y:Object)}
  simp [union_axiom]
  intro a
  constructor
  . intro h
    obtain ⟨S,⟨has,h⟩⟩:=h
    rcases h with hx|hy
    . rw [hx] at has
      tauto
    . rw [hy] at has
      tauto
  . intro h
    rcases h with hx|hy
    . use X
      tauto
    . use Y
      tauto

/-- Exercise 3.4.9 -/
theorem SetTheory.Set.iInter'_insensitive {I:Set} (β β':I) (A: I → Set) :
    iInter' I β A = iInter' I β' A := by
  ext a
  simp
  intro h
  have:=h β.val β.property
  simp at this
  have:=h β'.val β'.property
  simp at this
  tauto

/-- Exercise 3.4.10 (union over a union of index sets) -/
theorem SetTheory.Set.union_iUnion {I J:Set} (A: (I ∪ J:Set) → Set) :
    iUnion I (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    ∪ iUnion J (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    = iUnion (I ∪ J) A := by
  ext a
  simp [mem_iUnion]
  constructor
  . intro h
    rcases h with hi|hj
    . obtain ⟨b,hb,ha⟩:=hi
      refine ⟨b,by left; exact hb,ha⟩
    . obtain ⟨b,hb,ha⟩:=hj
      refine ⟨b,by right; exact hb,ha⟩
  . intro h
    obtain ⟨b,hb,ha⟩:=h
    rcases hb with hi|hj
    . left; refine ⟨b,hi,ha⟩
    . right; refine ⟨b,hj,ha⟩

/-- Exercise 3.4.10 (a union of nonempty index sets is nonempty) -/
theorem SetTheory.Set.union_of_nonempty {I J:Set} (hI: I ≠ ∅) (hJ: J ≠ ∅) : I ∪ J ≠ ∅ := by
  obtain ⟨a,ha⟩:=nonempty_def hI
  have:a∈I∪J:=by
    rw [mem_union]
    tauto
  exact nonempty_of_inhabited this

/-- Exercise 3.4.10 (intersection over a union of index sets) -/
theorem SetTheory.Set.inter_iInter {I J:Set} (hI: I ≠ ∅) (hJ: J ≠ ∅) (A: (I ∪ J:Set) → Set) :
    iInter I hI (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    ∩ iInter J hJ (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    = iInter (I ∪ J) (union_of_nonempty hI hJ) A := by
  ext a
  rw [mem_iInter,mem_inter]
  constructor
  . intro h
    obtain ⟨hi,hj⟩:=h
    rw [mem_iInter] at hi hj
    intro b
    have:=b.property
    rw [mem_union] at this
    rcases this with hbi|hbj
    . have:=hi ⟨b.val,hbi⟩
      simp at this
      exact this
    . have:=hj ⟨b.val,hbj⟩
      simp at this
      exact this
  . intro h
    constructor
    . rw [mem_iInter]
      intro b
      have:b.val∈I∪J:=by
        rw [mem_union]
        left
        exact b.property
      have:=h ⟨b.val,this⟩
      exact this
    . rw [mem_iInter]
      intro b
      have:b.val∈I∪J:=by
        rw [mem_union]
        right
        exact b.property
      have:=h ⟨b.val,this⟩
      exact this

/-- Exercise 3.4.11 (complement of a union) -/
theorem SetTheory.Set.compl_iUnion {X I: Set} (hI: I ≠ ∅) (A: I → Set) :
    X \ iUnion I A = iInter I hI (fun α ↦ X \ A α) := by
  ext a
  rw [mem_sdiff,mem_iUnion,mem_iInter]
  constructor
  . intro h
    obtain ⟨hax,haa⟩:=h
    rw [not_exists] at haa
    intro b
    rw [mem_sdiff]
    exact ⟨hax,haa b⟩
  . intro h
    obtain ⟨b,hb⟩:=nonempty_def hI
    have:=h ⟨b,hb⟩
    rw [mem_sdiff] at this
    refine ⟨this.1,?_⟩
    rw [not_exists]
    intro c
    have:=h c
    rw [mem_sdiff] at this
    exact this.2

/-- Exercise 3.4.11 (complement of an intersection) -/
theorem SetTheory.Set.compl_iInter {X I: Set} (hI: I ≠ ∅) (A: I → Set) :
    X \ iInter I hI A = iUnion I (fun α ↦ X \ A α) := by
  ext a
  rw [mem_sdiff,mem_iInter,mem_iUnion]
  constructor
  . intro h
    obtain ⟨hax,haa⟩:=h
    rw [not_forall] at haa
    obtain ⟨x,hx⟩:=haa
    use x
    rw [mem_sdiff]
    exact ⟨hax,hx⟩
  . intro h
    obtain ⟨x,hx⟩:=h
    rw [mem_sdiff] at hx
    refine ⟨hx.1,?_⟩
    rw [not_forall]
    exact ⟨x,hx.2⟩

end Chapter3
