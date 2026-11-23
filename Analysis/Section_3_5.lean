import Mathlib.Tactic
import Analysis.Section_3_1
import Analysis.Section_3_2
import Analysis.Section_3_4

/-!
# Analysis I, Section 3.5: Cartesian products

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Ordered pairs and n-tuples.
- Cartesian products and n-fold products.
- Finite choice.
- Connections with Mathlib counterparts such as {name}`Set.pi` and {name}`Set.prod`.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

open SetTheory.Set

/-- Definition 3.5.1 (Ordered pair).  One could also have used {lean}`Object × Object` to
define {name}`OrderedPair` here. -/
@[ext]
structure OrderedPair where
  fst: Object
  snd: Object

#check OrderedPair.ext

/-- Definition 3.5.1 (Ordered pair) -/
@[simp]
theorem OrderedPair.eq (x y x' y' : Object) :
    (⟨ x, y ⟩ : OrderedPair) = (⟨ x', y' ⟩ : OrderedPair) ↔ x = x' ∧ y = y' := by aesop

/-- Helper lemma for Exercise 3.5.1 -/
lemma SetTheory.Set.pair_eq_singleton_iff {a b c: Object} : {a, b} = ({c}: Set) ↔
    a = c ∧ b = c := by
  constructor
  . intro h
    rw [Set.ext_iff] at h
    simp at h
    have:=h a
    simp at this
    refine ⟨this,?_⟩
    have:=h b
    simp at this
    exact this
  . intro h
    ext x
    simp
    rw [h.1,h.2]
    simp

/-- Exercise 3.5.1, first part -/
def OrderedPair.toObject : OrderedPair ↪ Object where
  toFun p := ({ (({p.fst}:Set):Object), (({p.fst, p.snd}:Set):Object) }:Set)
  inj' := by
    unfold Function.Injective
    simp
    intro α β h
    rw [eq]
    have h:=pair_eq_pair h
    simp at h
    rcases h with hl|hr
    . have hf:=hl.1
      rw [SetTheory.Set.ext_iff] at hf
      simp at hf
      have:=pair_eq_pair hl.2
      simp [hf] at this
      rcases this with hs|h
      . tauto
      . have:=h.2.trans h.1
        tauto
    . have h1:=pair_eq_singleton_iff.mp hr.1.symm
      have h2:=pair_eq_singleton_iff.mp hr.2
      have:=h2.2.trans h1.1
      have:=this.trans h1.2.symm
      tauto

instance OrderedPair.inst_coeObject : Coe OrderedPair Object where
  coe := toObject

/--
  A technical operation, turning a object $`x` and a set $`Y` to a set $`{x} × Y`, needed to define
  the full Cartesian product
-/
abbrev SetTheory.Set.slice (x:Object) (Y:Set) : Set :=
  Y.replace (P := fun y z ↦ z = (⟨x, y⟩:OrderedPair)) (by grind)

@[simp]
theorem SetTheory.Set.mem_slice (x z:Object) (Y:Set) :
    z ∈ (SetTheory.Set.slice x Y) ↔ ∃ y:Y, z = (⟨x, y⟩:OrderedPair) := replacement_axiom _ _

/-- Definition 3.5.4 (Cartesian product) -/
abbrev SetTheory.Set.cartesian (X Y:Set) : Set :=
  union (X.replace (P := fun x z ↦ z = slice x Y) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

/-- This instance enables the ×ˢ notation for Cartesian product. -/
instance SetTheory.Set.inst_SProd : SProd Set Set Set where
  sprod := cartesian

example (X Y:Set) : X ×ˢ Y = SetTheory.Set.cartesian X Y := rfl

@[simp]
theorem SetTheory.Set.mem_cartesian (z:Object) (X Y:Set) :
    z ∈ X ×ˢ Y ↔ ∃ x:X, ∃ y:Y, z = (⟨x, y⟩:OrderedPair) := by
  simp only [SProd.sprod, union_axiom]; constructor
  . intro ⟨ S, hz, hS ⟩; rw [replacement_axiom] at hS; obtain ⟨ x, hx ⟩ := hS
    use x; simp_all
  rintro ⟨ x, y, rfl ⟩; use slice x Y; refine ⟨ by simp, ?_ ⟩
  rw [replacement_axiom]; use x

noncomputable abbrev SetTheory.Set.fst {X Y:Set} (z:X ×ˢ Y) : X :=
  ((mem_cartesian _ _ _).mp z.property).choose

noncomputable abbrev SetTheory.Set.snd {X Y:Set} (z:X ×ˢ Y) : Y :=
  (exists_comm.mp ((mem_cartesian _ _ _).mp z.property)).choose

theorem SetTheory.Set.pair_eq_fst_snd {X Y:Set} (z:X ×ˢ Y) :
    z.val = (⟨ fst z, snd z ⟩:OrderedPair) := by
  have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ y, hy: z.val = (⟨ fst z, y ⟩:OrderedPair)⟩ := this.choose_spec
  obtain ⟨ x, hx: z.val = (⟨ x, snd z ⟩:OrderedPair)⟩ := (exists_comm.mp this).choose_spec
  simp_all [EmbeddingLike.apply_eq_iff_eq]

/-- This equips an {name}`OrderedPair` with proofs that $`x ∈ X` and $`y ∈ Y`. -/
def SetTheory.Set.mk_cartesian {X Y:Set} (x:X) (y:Y) : X ×ˢ Y :=
  ⟨(⟨ x, y ⟩:OrderedPair), by simp⟩

@[simp]
theorem SetTheory.Set.fst_of_mk_cartesian {X Y:Set} (x:X) (y:Y) :
    fst (mk_cartesian x y) = x := by
  let z := mk_cartesian x y; have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ y', hy: z.val = (⟨ fst z, y' ⟩:OrderedPair) ⟩ := this.choose_spec
  simp [z, mk_cartesian, Subtype.val_inj] at *; rw [←hy.1]

@[simp]
theorem SetTheory.Set.snd_of_mk_cartesian {X Y:Set} (x:X) (y:Y) :
    snd (mk_cartesian x y) = y := by
  let z := mk_cartesian x y; have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ x', hx: z.val = (⟨ x', snd z ⟩:OrderedPair) ⟩ := (exists_comm.mp this).choose_spec
  simp [z, mk_cartesian, Subtype.val_inj] at *; rw [←hx.2]

@[simp]
theorem SetTheory.Set.mk_cartesian_fst_snd_eq {X Y: Set} (z: X ×ˢ Y) :
    (mk_cartesian (fst z) (snd z)) = z := by
  rw [mk_cartesian, Subtype.mk.injEq, pair_eq_fst_snd]

/--
  {given -show}`x : X, y : Y`
  Connections with the Mathlib set product, which consists of Lean pairs like {lean}`(x, y)`
  equipped with a proof that {name}`x` is in the left set, and {name}`y` is in the right set.
  Lean pairs like {lean}`(x, y)` are similar to our {name}`OrderedPair`, but more general.
-/
noncomputable abbrev SetTheory.Set.prod_equiv_prod (X Y:Set) :
    ((X ×ˢ Y):_root_.Set Object) ≃ (X:_root_.Set Object) ×ˢ (Y:_root_.Set Object) where
  toFun z := ⟨(fst z, snd z), by simp⟩
  invFun z := mk_cartesian ⟨z.val.1, z.prop.1⟩ ⟨z.val.2, z.prop.2⟩
  left_inv _ := by simp
  right_inv _ := by simp

/-- Example 3.5.5 -/
example : ({1, 2}: Set) ×ˢ ({3, 4, 5}: Set) = ({
  ((mk_cartesian (1: Nat) (3: Nat)): Object),
  ((mk_cartesian (1: Nat) (4: Nat)): Object),
  ((mk_cartesian (1: Nat) (5: Nat)): Object),
  ((mk_cartesian (2: Nat) (3: Nat)): Object),
  ((mk_cartesian (2: Nat) (4: Nat)): Object),
  ((mk_cartesian (2: Nat) (5: Nat)): Object)
}: Set) := by ext; aesop

/-- Example 3.5.5 / Exercise 3.6.5. There is a bijection between {lean}`X ×ˢ Y` and {lean}`Y ×ˢ X`. -/
noncomputable abbrev SetTheory.Set.prod_commutator (X Y:Set) : X ×ˢ Y ≃ Y ×ˢ X where
  toFun z:= mk_cartesian (snd z) (fst z)
  invFun z:= mk_cartesian (snd z) (fst z)
  left_inv _:=by simp
  right_inv _:=by simp

/-- Example 3.5.5. A function of two variables can be thought of as a function of a pair. -/
noncomputable abbrev SetTheory.Set.curry_equiv {X Y Z:Set} : (X → Y → Z) ≃ (X ×ˢ Y → Z) where
  toFun f z := f (fst z) (snd z)
  invFun f x y := f (mk_cartesian x y)
  left_inv _ := by ext; simp
  right_inv _ := by simp

/-- Definition 3.5.6.  The indexing set {name}`I` plays the role of $`{ i : 1 ≤ i ≤ n }` in the text.
    See Exercise 3.5.10 below for some connections between this concept and the preceding notion
    of Cartesian product and ordered pair.  -/
abbrev SetTheory.Set.tuple {I:Set} {X: I → Set} (x: ∀ i, X i) : Object :=
  ((fun i ↦ ⟨ x i, by rw [mem_iUnion]; use i; exact (x i).property ⟩):I → iUnion I X)

/-- Definition 3.5.6 (indexed product) -/
abbrev SetTheory.Set.iProd {I: Set} (X: I → Set) : Set :=
  ((iUnion I X)^I).specify (fun t ↦ ∃ x : ∀ i, X i, t = tuple x)

/-- Definition 3.5.6 (membership in an indexed product) -/
theorem SetTheory.Set.mem_iProd {I: Set} {X: I → Set} (t:Object) :
    t ∈ iProd X ↔ ∃ x: ∀ i, X i, t = tuple x := by
  simp only [iProd, specification_axiom'']; constructor
  . intro ⟨ ht, x, h ⟩; use x
  intro ⟨ x, hx ⟩
  have h : t ∈ (I.iUnion X)^I := by simp [hx]
  use h, x

theorem SetTheory.Set.tuple_mem_iProd {I: Set} {X: I → Set} (x: ∀ i, X i) :
    tuple x ∈ iProd X := by rw [mem_iProd]; use x

@[simp]
theorem SetTheory.Set.tuple_inj {I:Set} {X: I → Set} (x y: ∀ i, X i) :
    tuple x = tuple y ↔ x = y := by
  constructor
  . intro h
    rw [tuple,tuple] at h
    simp at h
    ext i
    have:=congrFun h i
    simp at this
    exact this
  . intro h
    rw [h]

/-- Example 3.5.8. There is a bijection between {lean}`(X ×ˢ Y) ×ˢ Z` and {lean}`X ×ˢ (Y ×ˢ Z)`. -/
noncomputable abbrev SetTheory.Set.prod_associator (X Y Z:Set) : (X ×ˢ Y) ×ˢ Z ≃ X ×ˢ (Y ×ˢ Z) where
  toFun p := mk_cartesian (fst (fst p)) (mk_cartesian (snd (fst p)) (snd p))
  invFun p := mk_cartesian (mk_cartesian (fst p) (fst (snd p))) (snd (snd p))
  left_inv _ := by simp
  right_inv _ := by simp


/--
  Example 3.5.10 (a). I suspect most of the equivalences will require classical reasoning and only be
  defined non-computably, but would be happy to learn of counterexamples.
-/
theorem helper_3_5_10_a (i:Object) (X:Set) (p:(iProd fun _:({i}:Set) ↦ X)):
    ∃a:X,p.val=tuple (fun _:({i}:Set)↦a):=by
  have:=p.property
  rw [mem_iProd] at this
  obtain ⟨f,hf⟩:=this
  rw [hf]
  refine ⟨f ⟨i,by simp⟩,?_⟩
  rw [tuple_inj]
  funext j
  have:=(mem_singleton j.val i).mp j.property
  have:=(coe_inj {i} j ⟨i,by simp⟩).mp this
  rw [this]

noncomputable abbrev F {i:Object} {X:Set}:iProd (fun _:({i}:Set) ↦ X)→X:=fun p↦
  (helper_3_5_10_a _ _ p).choose

noncomputable abbrev invF {i:Object} {X:Set}:X→iProd (fun _:({i}:Set) ↦ X):=fun a↦
  let p:=tuple (fun _:({i}:Set)↦a)
  have:p∈iProd (fun _:({i}:Set)↦X):=by
    rw [mem_iProd]
    let f:({i}:Set)→X:=fun _↦a
    use f
  ⟨p,this⟩

theorem injective_invF {i:Object} {X:Set}:Function.Injective (invF (i:=i) (X:=X)):=by
  intro x y hxy
  dsimp [invF] at hxy
  simp at hxy
  have:=congrFun hxy ⟨i,by simp⟩
  simp at this
  rw [coe_inj] at this
  exact this

theorem left_inv_invF {i:Object} {X:Set}:Function.LeftInverse (invF (i:=i) (X:=X)) F:=by
  unfold Function.LeftInverse
  intro p
  rw [←coe_inj]
  simp
  exact (helper_3_5_10_a _ _ p).choose_spec.symm

noncomputable abbrev SetTheory.Set.singleton_iProd_equiv (i:Object) (X:Set) :
    iProd (fun _:({i}:Set) ↦ X) ≃ X where
  toFun :=F
  invFun :=invF
  left_inv :=left_inv_invF
  right_inv :=by
    intro a
    apply injective_invF
    rw [left_inv_invF]

/-- Example 3.5.10 (b) -/
abbrev SetTheory.Set.empty_iProd_equiv (X: (∅:Set) → Set) : iProd X ≃ Unit where
  toFun := fun _↦()
  invFun := fun _↦
    ⟨tuple (fun i:(∅:Set)↦(False.elim (not_mem_empty i i.property):(X i))),by
      simp
      refine ⟨fun i↦False.elim (not_mem_empty i i.property),?_⟩
      funext i
      exfalso
      exact not_mem_empty i i.property
    ⟩
  left_inv :=by
    intro x
    have:=x.property
    rw [mem_iProd] at this
    obtain ⟨f,hf⟩:=this
    simp
    rw [←coe_inj,hf]
    simp
    funext i
    exfalso
    exact not_mem_empty i i.property
  right_inv :=by
    intro x
    simp

/-- Example 3.5.10 (c) -/
theorem helper_3_5_10_c {I:Set} {X:Set} (i:iProd (fun _:I ↦ X)):
    ∃f:I→X,i.val=tuple f:=by
  have:=i.property
  rw [mem_iProd] at this
  obtain ⟨f,hf⟩:=this
  refine ⟨f,hf⟩

noncomputable abbrev F_3_5_10_c {I:Set} {X:Set}:iProd (fun _:I ↦ X)→(I → X):=fun i↦
  (helper_3_5_10_c i).choose

noncomputable abbrev invF_3_5_10_c {I:Set} {X:Set}:(I → X)→iProd (fun _:I ↦ X):=fun f↦
  let i:=tuple f
  have:i∈iProd (fun _:I ↦ X):=by
    rw [mem_iProd]
    use f
  ⟨i,this⟩

theorem left_inv_3_5_10_c {I:Set} {X:Set}:Function.LeftInverse (invF_3_5_10_c (I:=I) (X:=X)) F_3_5_10_c:=by
  intro i
  dsimp [invF_3_5_10_c]
  rw [←coe_inj]
  simp
  exact (helper_3_5_10_c i).choose_spec.symm

theorem injective_invF_3_5_10_c {I:Set} {X:Set}:Function.Injective (invF_3_5_10_c (I:=I) (X:=X)):=by
  intro x y hxy
  dsimp [invF_3_5_10_c] at hxy
  simp at hxy
  have:=congrFun hxy
  apply funext
  intro a
  have:=this a
  simp at this
  rw [coe_inj] at this
  exact this

noncomputable abbrev SetTheory.Set.iProd_of_const_equiv (I:Set) (X: Set) :
    iProd (fun _:I ↦ X) ≃ (I → X) where
  toFun :=F_3_5_10_c
  invFun :=invF_3_5_10_c
  left_inv :=left_inv_3_5_10_c
  right_inv :=by
    intro f
    apply injective_invF_3_5_10_c
    rw [left_inv_3_5_10_c]

/-- Example 3.5.10 (d) -/
theorem helper_3_5_10_d {X: ({0,1}:Set) → Set} (i:iProd X):
    ∃f:(j:({0,1}:Set))→(X j),
    ∃g:(X ⟨0,by simp⟩)×ˢ(X ⟨1,by simp⟩),
    i.val=tuple f∧
    g.val=(⟨f ⟨0,by simp⟩,f ⟨1,by simp⟩⟩:OrderedPair):=by
  have:∃f:(j:({0,1}:Set))→(X j),i.val=tuple f:=by
    have:=i.property
    rw [mem_iProd] at this
    obtain ⟨f,hf⟩:=this
    refine ⟨f,hf⟩
  obtain ⟨f,hf⟩:=this
  let a:=f ⟨0,by simp⟩
  let b:=f ⟨1,by simp⟩
  refine ⟨f,⟨(⟨a,b⟩:OrderedPair),by simp⟩,hf,?_⟩
  dsimp [a,b]

noncomputable abbrev F_3_5_10_d {X: ({0,1}:Set) → Set}:(iProd X)→(X ⟨0,by simp⟩×ˢX ⟨1,by simp⟩):=fun i↦
  (helper_3_5_10_d i).choose_spec.choose

theorem subtype_pair (a b:Object) (j:({a,b}:Set)):j=⟨a,by simp⟩∨j=⟨b,by simp⟩:=by
  have:=(mem_pair j.val a b).mp j.property
  rcases this with h|h
  . left
    rw [←coe_inj]
    exact h
  . right
    rw [←coe_inj]
    exact h

open Classical in
noncomputable abbrev invF_3_5_10_d {X: ({0,1}:Set) → Set}:(X ⟨0,by simp⟩×ˢX ⟨1,by simp⟩)→(iProd X):=fun p↦
  let a:=fst p
  let b:=snd p
  let f:(j:({0,1}:Set))→(X j):=fun j↦
    dite (j=⟨0,by simp⟩)
      (fun h↦by
        rw [h]
        exact a
      )
      (fun h↦by
        have:=subtype_pair 0 1 j
        have:j=⟨1,by simp⟩:=by tauto
        rw [this]
        exact b
      )
  have:tuple f∈iProd X:=by
    rw [mem_iProd]
    use f
  ⟨tuple f,this⟩

theorem left_inv_3_5_10_d {X: ({0,1}:Set) → Set}:Function.LeftInverse (invF_3_5_10_d (X:=X)) F_3_5_10_d:=by
  intro i
  let h:=helper_3_5_10_d i
  let f:=h.choose
  let hf:=h.choose_spec
  let g:=hf.choose
  let hg:=hf.choose_spec
  change invF_3_5_10_d g = i
  dsimp [invF_3_5_10_d]
  rw [←coe_inj]
  simp
  rw [hg.1,tuple_inj,show h.choose=f by rfl]
  funext j
  rcases (subtype_pair 0 1 j) with h0|h1
  . rw [h0]
    simp
    have hp1:=hg.2
    rw [show hf.choose=g by rfl] at hp1
    have hp2:=pair_eq_fst_snd g
    have:=hp2.symm.trans hp1
    simp at this
    have:=this.1
    rw [coe_inj] at this
    exact this
  . rw [h1]
    simp
    have hp1:=hg.2
    rw [show hf.choose=g by rfl] at hp1
    have hp2:=pair_eq_fst_snd g
    have:=hp2.symm.trans hp1
    simp at this
    have:=this.2
    rw [coe_inj] at this
    exact this

theorem injective_invF_3_5_10_d {X: ({0,1}:Set) → Set}:Function.Injective (invF_3_5_10_d (X:=X)):=by
  intro x y hxy
  dsimp [invF_3_5_10_d] at hxy
  simp at hxy
  have:=congrFun hxy
  have h0:=this ⟨0,by simp⟩
  have h1:=this ⟨1,by simp⟩
  simp at h0 h1
  apply Subtype.ext
  rw [pair_eq_fst_snd,pair_eq_fst_snd]
  simp
  tauto

noncomputable abbrev SetTheory.Set.iProd_equiv_prod (X: ({0,1}:Set) → Set) :
    iProd X ≃ (X ⟨ 0, by simp ⟩) ×ˢ (X ⟨ 1, by simp ⟩) where
  toFun := F_3_5_10_d
  invFun := invF_3_5_10_d
  left_inv := left_inv_3_5_10_d
  right_inv := by
    intro f
    apply injective_invF_3_5_10_d
    rw [left_inv_3_5_10_d]

/-- Example 3.5.10 (e) -/
theorem subtype_triple (a b c:Object) (j:({a,b,c}:Set)):j=⟨a,by simp⟩∨j=⟨b,by simp⟩∨j=⟨c,by simp⟩:=by
  have:=(mem_triple j.val a b c).mp j.property
  rcases this with h|h|h
  . rw [←coe_inj,←coe_inj,←coe_inj]
    tauto
  . rw [←coe_inj,←coe_inj,←coe_inj]
    tauto
  . rw [←coe_inj,←coe_inj,←coe_inj]
    tauto

theorem helper_3_5_10_e {X: ({0,1,2}:Set) → Set} (i:iProd X):
    ∃f:(j:({0,1,2}:Set))→(X j),
    ∃g:(X ⟨0,by simp⟩)×ˢ(X ⟨1,by simp⟩)×ˢ(X ⟨2,by simp⟩),
    i.val=tuple f∧
    g.val=(⟨f ⟨0,by simp⟩,((⟨f ⟨1,by simp⟩,f ⟨2,by simp⟩⟩):OrderedPair)⟩:OrderedPair):=by
  have:∃f:(j:({0,1,2}:Set))→(X j),i.val=tuple f:=by
    have:=i.property
    rw [mem_iProd] at this
    obtain ⟨f,hf⟩:=this
    refine ⟨f,hf⟩
  obtain ⟨f,hf⟩:=this
  let a:=f ⟨0,by simp⟩
  let b:=f ⟨1,by simp⟩
  let c:=f ⟨2,by simp⟩
  refine ⟨f,⟨(⟨a,((⟨b,c⟩):OrderedPair)⟩:OrderedPair),by simp; exact ⟨b.property,c.property⟩⟩,hf,?_⟩
  dsimp [a,b]

noncomputable abbrev F_3_5_10_e {X: ({0,1,2}:Set) → Set}:
    (iProd X)→(X ⟨0,by simp⟩×ˢX ⟨1,by simp⟩×ˢX ⟨2,by simp⟩):=fun i↦
  (helper_3_5_10_e i).choose_spec.choose

open Classical in
noncomputable abbrev invF_3_5_10_e {X: ({0,1,2}:Set) → Set}:
    (X ⟨0,by simp⟩×ˢX ⟨1,by simp⟩×ˢX ⟨2,by simp⟩)→(iProd X):=fun p↦
  let a:=fst p
  let b:=fst (snd p)
  let c:=snd (snd p)
  let f:(j:({0,1,2}:Set))→(X j):=fun j↦
    dite (j=⟨0,by simp⟩)
      (fun h↦by
        rw [h]
        exact a
      )
      (fun h↦
        dite (j=⟨1,by simp⟩)
          (
            fun h↦by
              rw [h]
              exact b
          )
          (
            fun h↦by
              have:=subtype_triple 0 1 2 j
              have:j=⟨2,by simp⟩:=by tauto
              rw [this]
              exact c
          )
      )
  have:tuple f∈iProd X:=by
    rw [mem_iProd]
    use f
  ⟨tuple f,this⟩

theorem left_inv_3_5_10_e {X: ({0,1,2}:Set) → Set}:Function.LeftInverse (invF_3_5_10_e (X:=X)) F_3_5_10_e:=by
  intro i
  let h:=helper_3_5_10_e i
  let f:=h.choose
  let hf:=h.choose_spec
  let g:=hf.choose
  let hg:=hf.choose_spec
  change invF_3_5_10_e g = i
  dsimp [invF_3_5_10_e]
  rw [←coe_inj]
  simp
  rw [hg.1,tuple_inj,show h.choose=f by rfl]
  funext j
  rcases (subtype_triple 0 1 2 j) with h0|h1|h2
  . rw [h0]
    simp
    have hp1:=hg.2
    rw [show hf.choose=g by rfl] at hp1
    have hp2:=pair_eq_fst_snd g
    have:=hp2.symm.trans hp1
    simp at this
    have:=this.1
    rw [coe_inj] at this
    exact this
  . rw [h1]
    simp
    have hp1:=hg.2
    rw [show hf.choose=g by rfl] at hp1
    have hp2:=pair_eq_fst_snd g
    have:=hp2.symm.trans hp1
    simp at this
    have hp3:=pair_eq_fst_snd (snd g)
    have:=hp3.symm.trans this.2
    simp at this
    have:=this.1
    rw [coe_inj] at this
    exact this
  . rw [h2]
    simp
    have hp1:=hg.2
    rw [show hf.choose=g by rfl] at hp1
    have hp2:=pair_eq_fst_snd g
    have:=hp2.symm.trans hp1
    simp at this
    have hp3:=pair_eq_fst_snd (snd g)
    have:=hp3.symm.trans this.2
    simp at this
    have:=this.2
    rw [coe_inj] at this
    exact this

theorem injective_invF_3_5_10_e {X: ({0,1,2}:Set) → Set}:Function.Injective (invF_3_5_10_e (X:=X)):=by
  intro x y hxy
  dsimp [invF_3_5_10_e] at hxy
  simp at hxy
  have:=congrFun hxy
  have h0:=this ⟨0,by simp⟩
  have h1:=this ⟨1,by simp⟩
  have h2:=this ⟨2,by simp⟩
  simp at h0 h1 h2
  apply Subtype.ext
  rw [pair_eq_fst_snd,pair_eq_fst_snd,pair_eq_fst_snd,pair_eq_fst_snd,]
  simp
  tauto

noncomputable abbrev SetTheory.Set.iProd_equiv_prod_triple (X: ({0,1,2}:Set) → Set) :
    iProd X ≃ (X ⟨ 0, by simp ⟩) ×ˢ (X ⟨ 1, by simp ⟩) ×ˢ (X ⟨ 2, by simp ⟩) where
  toFun := F_3_5_10_e
  invFun := invF_3_5_10_e
  left_inv := left_inv_3_5_10_e
  right_inv := by
    intro f
    apply injective_invF_3_5_10_e
    rw [left_inv_3_5_10_e]

/-- Connections with Mathlib's {name}`Set.pi` -/
noncomputable abbrev SetTheory.Set.iProd_equiv_pi (I:Set) (X: I → Set) :
    iProd X ≃ Set.pi .univ (fun i:I ↦ ((X i):_root_.Set Object)) where
  toFun t := ⟨fun i ↦ ((mem_iProd _).mp t.property).choose i, by simp⟩
  invFun x :=
    ⟨tuple fun i ↦ ⟨x.val i, by have := x.property i; simpa⟩, by apply tuple_mem_iProd⟩
  left_inv t := by ext; rw [((mem_iProd _).mp t.property).choose_spec, tuple_inj]
  right_inv x := by
    ext; dsimp
    generalize_proofs _ h
    rw [←(tuple_inj _ _).mp h.choose_spec]


/-
remark: there are also additional relations between these equivalences, but this begins to drift
into the field of higher order category theory, which we will not pursue here.
-/

/--
  Here we set up some an analogue of Mathlib {lean}`Fin n` types within the Chapter 3 Set Theory,
  with rudimentary API.
-/
abbrev SetTheory.Set.Fin (n:ℕ) : Set := nat.specify (fun m ↦ (m:ℕ) < n)

theorem SetTheory.Set.mem_Fin (n:ℕ) (x:Object) : x ∈ Fin n ↔ ∃ m, m < n ∧ x = m := by
  rw [specification_axiom'']; constructor
  . intro ⟨ h1, h2 ⟩; use ↑(⟨ x, h1 ⟩:nat); simp [h2]
  intro ⟨ m, hm, h ⟩
  use (by rw [h, ←Object.ofnat_eq]; exact (m:nat).property)
  grind [Object.ofnat_eq''']

abbrev SetTheory.Set.Fin_mk (n m:ℕ) (h: m < n): Fin n := ⟨ m, by rw [mem_Fin]; use m ⟩

theorem SetTheory.Set.mem_Fin' {n:ℕ} (x:Fin n) : ∃ m, ∃ h : m < n, x = Fin_mk n m h := by
  choose m hm this using (mem_Fin _ _).mp x.property; use m, hm
  simp [Fin_mk, ←Subtype.val_inj, this]

@[coe]
noncomputable abbrev SetTheory.Set.Fin.toNat {n:ℕ} (i: Fin n) : ℕ := (mem_Fin' i).choose

noncomputable instance SetTheory.Set.Fin.inst_coeNat {n:ℕ} : CoeOut (Fin n) ℕ where
  coe := toNat

theorem SetTheory.Set.Fin.toNat_spec {n:ℕ} (i: Fin n) :
    ∃ h : i < n, i = Fin_mk n i h := (mem_Fin' i).choose_spec

theorem SetTheory.Set.Fin.toNat_lt {n:ℕ} (i: Fin n) : i < n := (toNat_spec i).choose

@[simp]
theorem SetTheory.Set.Fin.coe_toNat {n:ℕ} (i: Fin n) : ((i:ℕ):Object) = (i:Object) := by
  set j := (i:ℕ); obtain ⟨ h, h':i = Fin_mk n j h ⟩ := toNat_spec i; rw [h']

@[simp low]
lemma SetTheory.Set.Fin.coe_inj {n:ℕ} {i j: Fin n} : i = j ↔ (i:ℕ) = (j:ℕ) := by
  constructor
  · simp_all
  obtain ⟨_, hi⟩ := toNat_spec i
  obtain ⟨_, hj⟩ := toNat_spec j
  grind

@[simp]
theorem SetTheory.Set.Fin.coe_eq_iff {n:ℕ} (i: Fin n) {j:ℕ} : (i:Object) = (j:Object) ↔ i = j := by
  constructor
  · intro h
    rw [Subtype.coe_eq_iff] at h
    obtain ⟨_, rfl⟩ := h
    simp [←Object.natCast_inj]
  aesop

@[simp]
theorem SetTheory.Set.Fin.coe_eq_iff' {n m:ℕ} (i: Fin n) (hi : ↑i ∈ Fin m) : ((⟨i, hi⟩ : Fin m):ℕ) = (i:ℕ) := by
  obtain ⟨val, property⟩ := i
  simp only [toNat, Subtype.mk.injEq, exists_prop]
  generalize_proofs h1 h2
  suffices : (h1.choose: Object) = h2.choose
  · aesop
  have := h1.choose_spec
  have := h2.choose_spec
  grind

@[simp]
theorem SetTheory.Set.Fin.toNat_mk {n:ℕ} (m:ℕ) (h: m < n) : (Fin_mk n m h : ℕ) = m := by
  have := coe_toNat (Fin_mk n m h)
  rwa [Object.natCast_inj] at this

abbrev SetTheory.Set.Fin_embed (n N:ℕ) (h: n ≤ N) (i: Fin n) : Fin N := ⟨ i.val, by
  have := i.property; rw [mem_Fin] at *; grind
⟩

/-- Connections with Mathlib's {lean}`Fin n` -/
noncomputable abbrev SetTheory.Set.Fin.Fin_equiv_Fin (n:ℕ) : Fin n ≃ _root_.Fin n where
  toFun m := _root_.Fin.mk m (toNat_lt m)
  invFun m := Fin_mk n m.val m.isLt
  left_inv m := (toNat_spec m).2.symm
  right_inv m := by simp

/-- Lemma 3.5.11 (finite choice) -/
theorem SetTheory.Set.finite_choice {n:ℕ} {X: Fin n → Set} (h: ∀ i, X i ≠ ∅) : iProd X ≠ ∅ := by
  -- This proof broadly follows the one in the text
  -- (although it is more convenient to induct from 0 rather than 1)
  induction' n with n hn
  . have : Fin 0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      grind [specification_axiom'']
    have empty (i:Fin 0) : X i := False.elim (by rw [this] at i; exact not_mem_empty i i.property)
    apply nonempty_of_inhabited (x := tuple empty); rw [mem_iProd]; use empty
  set X' : Fin n → Set := fun i ↦ X (Fin_embed n (n+1) (by linarith) i)
  have hX' (i: Fin n) : X' i ≠ ∅ := h _
  choose x'_obj hx' using nonempty_def (hn hX')
  rw [mem_iProd] at hx'; obtain ⟨ x', rfl ⟩ := hx'
  set last : Fin (n+1) := Fin_mk (n+1) n (by linarith)
  choose a ha using nonempty_def (h last)
  have x : ∀ i, X i := fun i =>
    if h : i = n then
      have : i = last := by ext; simpa [←Fin.coe_toNat, last]
      ⟨a, by grind⟩
    else
      have : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Fin.toNat_lt i)) h
      let i' := Fin_mk n i this
      have : X i = X' i' := by simp [X', i', Fin_embed]
      ⟨x' i', by grind⟩
  exact nonempty_of_inhabited (tuple_mem_iProd x)

/-- Exercise 3.5.1, second part (requires axiom of regularity) -/
abbrev OrderedPair.toObject' : OrderedPair ↪ Object where
  toFun p := ({ p.fst, (({p.fst, p.snd}:Set):Object) }:Set)
  inj' := by
    intro x y hxy
    rw [eq]
    simp at hxy
    have:=pair_eq_pair hxy
    rcases this with h|h
    . have:=h.2
      simp at this
      have:=pair_eq_pair this
      rcases this with hl|hr
      . tauto
      . refine ⟨h.1,?_⟩
        have:= hr.2.trans h.1.symm
        have:=this.trans hr.1
        tauto
    . have:∃s:Set,s=x.fst∧y.fst∈s:=by
        use {y.fst,y.snd}
        refine ⟨h.1.symm,?_⟩
        simp
      obtain ⟨s,hsx,hsy⟩:=this
      have:∃s:Set,s=y.fst∧x.fst∈s:=by
        use {x.fst,x.snd}
        refine ⟨h.2,?_⟩
        simp
      obtain ⟨t,htx,hty⟩:=this
      rw [htx.symm] at hsy
      rw [hsx.symm] at hty
      have:=not_mem_mem s t
      exfalso
      tauto

/-- An alternate definition of a tuple, used in Exercise 3.5.2 -/
structure SetTheory.Set.Tuple (n:ℕ) where
  X: Set
  x: Fin n → X
  surj: Function.Surjective x

/--
  Custom extensionality lemma for Exercise 3.5.2.
  Placing {attr}`@[ext]` on the structure would generate a lemma requiring proof of {lit}`t.x = t'.x`,
  but these functions have different types when {lean}`t.X ≠ t'.X`. This lemma handles that part.
-/
@[ext]
lemma SetTheory.Set.Tuple.ext {n:ℕ} {t t':Tuple n}
    (hX : t.X = t'.X)
    (hx : ∀ n : Fin n, ((t.x n):Object) = ((t'.x n):Object)) :
    t = t' := by
  have ⟨_, _, _⟩ := t; have ⟨_, _, _⟩ := t'; subst hX; congr; ext; grind

/-- Exercise 3.5.2 -/
theorem SetTheory.Set.Tuple.eq {n:ℕ} (t t':Tuple n) :
    t = t' ↔ ∀ n : Fin n, ((t.x n):Object) = ((t'.x n):Object) := by
  constructor
  . intro h i
    rw [h]
  . intro h
    ext a
    . constructor
      . intro ha
        obtain ⟨b,hb⟩:=t.surj ⟨a,ha⟩
        have:=h b
        rw [hb] at this
        simp at this
        rw [this]
        have:=(t'.x b).property
        tauto
      . intro ha
        obtain ⟨b,hb⟩:=t'.surj ⟨a,ha⟩
        have:=h b
        rw [hb] at this
        simp at this
        rw [this.symm]
        have:=(t.x b).property
        tauto
    . exact h a

theorem SetTheory.Set.helper_3_5_2 {n:ℕ} {X:Fin n→Set} (i:iProd X):
    ∃f:(j:Fin n)→X j,
    ∃g:{t:Tuple n//∀ i,(t.x i:Object)∈X i},
    i.val=tuple f∧(∀j:Fin n,(g.val.x j).val=(f j).val):=by
  have:∃f:(j:Fin n)→X j,i.val=tuple f:=by
    have:=i.property
    rw [mem_iProd] at this
    obtain ⟨f,hf⟩:=this
    refine ⟨f,hf⟩
  obtain ⟨f,hf⟩:=this
  let g:Tuple n:={
    X:=(Fin n).replace (
      P:=fun j v↦v=(f j).val
    ) (
      by
      intro j x y hxy
      simp at hxy
      rw [hxy.1,hxy.2]
    )
    x j:=⟨(f j).val,
      by
      rw [replacement_axiom]
      use j
    ⟩
    surj:=by
      intro b
      have:=b.property
      rw [replacement_axiom] at this
      obtain ⟨x,hx⟩:=this
      use x
      rw [←coe_inj]
      simp
      exact hx.symm
  }
  have hg:∀j:Fin n,(g.x j).val∈X j:=by
    intro j
    change (f j).val∈X j
    exact (f j).property
  refine ⟨f,⟨g,hg⟩,hf,?_⟩
  intro j
  simp
  rfl

noncomputable abbrev SetTheory.Set.F_3_5_2 {n:ℕ} {X:Fin n→Set}:
    (iProd X)→{t:Tuple n//∀(i:(Fin n)),↑(t.x i)∈X i}:=fun i↦
  (helper_3_5_2 i).choose_spec.choose

noncomputable abbrev SetTheory.Set.invF_3_5_2 {n:ℕ} {X:Fin n→Set}:
    {t:Tuple n//∀(i:(Fin n)),↑(t.x i)∈X i}→(iProd X):=fun g↦
  have hg:=g.property
  let f:(j:Fin n)→X j:=fun j↦
    ⟨(g.val.x j).val,hg j⟩
  have:tuple f∈iProd X:=by
    rw [mem_iProd]
    use f
  ⟨tuple f,this⟩

theorem SetTheory.Set.left_inv_3_5_2 {n:ℕ} {X:Fin n→Set}:
    Function.LeftInverse (invF_3_5_2 (n:=n) (X:=X)) F_3_5_2:=by
  intro i
  let h:=helper_3_5_2 i
  let f:=h.choose
  let g:=h.choose_spec.choose
  let hg:=h.choose_spec.choose_spec
  dsimp [invF_3_5_2]
  rw [←coe_inj]
  simp
  rw [hg.1,show h.choose=f by rfl]
  simp
  funext j
  dsimp [F_3_5_2]
  simp
  have:=hg.2 j
  rw [this]

theorem SetTheory.Set.injective_invF_3_5_2 {n:ℕ} {X:Fin n→Set}:
    Function.Injective (invF_3_5_2 (n:=n) (X:=X)):=by
  intro x y hxy
  dsimp [invF_3_5_2] at hxy
  simp at hxy
  have:=congrFun hxy
  apply Subtype.ext
  rw [Tuple.eq]
  intro j
  have:=this j
  simp at this
  exact this

noncomputable abbrev SetTheory.Set.iProd_equiv_tuples (n:ℕ) (X: Fin n → Set) :
    iProd X ≃ { t:Tuple n // ∀ i, (t.x i:Object) ∈ X i } where
  toFun := F_3_5_2
  invFun := invF_3_5_2
  left_inv := left_inv_3_5_2
  right_inv := by
    intro g
    apply injective_invF_3_5_2
    rw [left_inv_3_5_2]

/--
  Exercise 3.5.3. The spirit here is to avoid direct rewrites (which make all of these claims
  trivial), and instead use {name}`OrderedPair.eq` or {name}`SetTheory.Set.tuple_inj`
-/
theorem OrderedPair.refl (p: OrderedPair) : p = p := by
  rw [OrderedPair.eq]
  simp

theorem OrderedPair.symm (p q: OrderedPair) : p = q ↔ q = p := by
  constructor
  . intro h
    rw [OrderedPair.eq] at h
    rw [OrderedPair.eq]
    tauto
  . intro h
    rw [OrderedPair.eq] at h
    rw [OrderedPair.eq]
    tauto

theorem OrderedPair.trans {p q r: OrderedPair} (hpq: p=q) (hqr: q=r) : p=r := by
  rw [OrderedPair.eq] at hpq hqr
  rw [OrderedPair.eq]
  refine ⟨hpq.1.trans hqr.1,hpq.2.trans hqr.2⟩

theorem SetTheory.Set.tuple_refl {I:Set} {X: I → Set} (a: ∀ i, X i) :
    tuple a = tuple a := by
  rw [tuple_inj]

theorem SetTheory.Set.tuple_symm {I:Set} {X: I → Set} (a b: ∀ i, X i) :
    tuple a = tuple b ↔ tuple b = tuple a := by
  constructor
  . intro h
    rw [tuple_inj] at h
    rw [tuple_inj]
    tauto
  . intro h
    rw [tuple_inj] at h
    rw [tuple_inj]
    tauto

theorem SetTheory.Set.tuple_trans {I:Set} {X: I → Set} {a b c: ∀ i, X i}
  (hab: tuple a = tuple b) (hbc : tuple b = tuple c) :
    tuple a = tuple c := by
  rw [tuple_inj] at hab hbc
  rw [tuple_inj]
  exact hab.trans hbc

/-- Exercise 3.5.4 (a) -/
theorem SetTheory.Set.prod_union (A B C:Set) : A ×ˢ (B ∪ C) = (A ×ˢ B) ∪ (A ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_union,mem_cartesian,mem_cartesian]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have:=y.property
    rw [mem_union] at this
    rcases this with hy|hy
    . left
      refine ⟨x,⟨y,hy⟩,h⟩
    . right
      refine ⟨x,⟨y,hy⟩,h⟩
  . intro h
    rcases h with h|h
    . obtain ⟨x,y,h⟩:=h
      refine ⟨x,⟨y,by simp;left;exact y.property⟩,h⟩
    . obtain ⟨x,y,h⟩:=h
      refine ⟨x,⟨y,by simp;right;exact y.property⟩,h⟩

/-- Exercise 3.5.4 (b) -/
theorem SetTheory.Set.prod_inter (A B C:Set) : A ×ˢ (B ∩ C) = (A ×ˢ B) ∩ (A ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_inter,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have:=y.property
    rw [mem_inter] at this
    refine ⟨⟨x,⟨y.val,this.1⟩,h⟩,⟨x,⟨y.val,this.2⟩,h⟩⟩
  . intro h
    obtain ⟨⟨x0,y0,h0⟩,⟨x1,y1,h1⟩⟩:=h
    have:=h0.symm.trans h1
    simp at this
    have:y0.val∈B∩C:=by
      rw [mem_inter]
      refine ⟨y0.property,?_⟩
      rw [this.2]
      exact y1.property
    refine ⟨x0,⟨y0,this⟩,h0⟩

/-- Exercise 3.5.4 (c) -/
theorem SetTheory.Set.prod_diff (A B C:Set) : A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_sdiff,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have hy:=y.property
    rw [mem_sdiff] at hy
    refine ⟨⟨x,⟨y.val,hy.1⟩,h⟩,?_⟩
    rw [not_exists]
    intro x'
    rw [not_exists]
    intro y' h'
    have:=h.symm.trans h'
    simp at this
    rw [this.2] at hy
    exact hy.2 y'.property
  . intro h
    obtain ⟨⟨x0,y0,h0⟩,h⟩:=h
    have:y0.val∉C:=by
      by_contra
      apply h
      refine ⟨x0,⟨y0.val,this⟩,h0⟩
    have:y0.val∈B\C:=by
      rw [mem_sdiff]
      refine ⟨y0.property,this⟩
    refine ⟨x0,⟨y0.val,this⟩,h0⟩

/-- Exercise 3.5.4 (d) -/
theorem SetTheory.Set.union_prod (A B C:Set) : (A ∪ B) ×ˢ C = (A ×ˢ C) ∪ (B ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_union,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have:=x.property
    rw [mem_union] at this
    rcases this with hx|hx
    . left
      refine ⟨⟨x.val,hx⟩,y,h⟩
    . right
      refine ⟨⟨x.val,hx⟩,y,h⟩
  . intro h
    rcases h with h|h
    . obtain ⟨x,y,h⟩:=h
      refine ⟨⟨x.val,by simp;left;exact x.property⟩,y,h⟩
    . obtain ⟨x,y,h⟩:=h
      refine ⟨⟨x.val,by simp;right;exact x.property⟩,y,h⟩

/-- Exercise 3.5.4 (e) -/
theorem SetTheory.Set.inter_prod (A B C:Set) : (A ∩ B) ×ˢ C = (A ×ˢ C) ∩ (B ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_inter,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have:=x.property
    rw [mem_inter] at this
    refine ⟨⟨⟨x.val,this.1⟩,y,h⟩,⟨⟨x.val,this.2⟩,y,h⟩⟩
  . intro h
    obtain ⟨⟨x0,y0,h0⟩,⟨x1,y1,h1⟩⟩:=h
    have:=h0.symm.trans h1
    simp at this
    have:x0.val∈A∩B:=by
      rw [mem_inter]
      refine ⟨x0.property,?_⟩
      rw [this.1]
      exact x1.property
    refine ⟨⟨x0,this⟩,y0,h0⟩

/-- Exercise 3.5.4 (f) -/
theorem SetTheory.Set.diff_prod (A B C:Set) : (A \ B) ×ˢ C = (A ×ˢ C) \ (B ×ˢ C) := by
  ext a
  rw [mem_cartesian,mem_sdiff,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨x,y,h⟩:=h
    have hx:=x.property
    rw [mem_sdiff] at hx
    refine ⟨⟨⟨x.val,hx.1⟩,y,h⟩,?_⟩
    rw [not_exists]
    intro x'
    rw [not_exists]
    intro y' h'
    have:=h.symm.trans h'
    simp at this
    rw [this.1] at hx
    exact hx.2 x'.property
  . intro h
    obtain ⟨⟨x0,y0,h0⟩,h⟩:=h
    have:x0.val∉B:=by
      by_contra
      apply h
      refine ⟨⟨x0.val,this⟩,y0,h0⟩
    have:x0.val∈A\B:=by
      rw [mem_sdiff]
      refine ⟨x0.property,this⟩
    refine ⟨⟨x0.val,this⟩,y0,h0⟩

/-- Exercise 3.5.5 (a) -/
theorem SetTheory.Set.inter_of_prod (A B C D:Set) :
    (A ×ˢ B) ∩ (C ×ˢ D) = (A ∩ C) ×ˢ (B ∩ D) := by
  ext a
  rw [mem_cartesian,mem_inter,mem_cartesian,mem_cartesian,]
  constructor
  . intro h
    obtain ⟨⟨x0,y0,h0⟩,⟨x1,y1,h1⟩⟩:=h
    have h:=h0.symm.trans h1
    simp at h
    have:x0.val∈C:=by
      rw [h.1]
      exact x1.property
    have:x0.val∈A∩C:=by
      rw [mem_inter]
      refine ⟨x0.property,this⟩
    refine ⟨⟨x0,this⟩,?_⟩
    have:y0.val∈D:=by
      rw [h.2]
      exact y1.property
    have:y0.val∈B∩D:=by
      rw [mem_inter]
      refine ⟨y0.property,this⟩
    refine ⟨⟨y0,this⟩,h0⟩
  . intro h
    obtain ⟨x,y,h⟩:=h
    refine ⟨
      ⟨
        ⟨x.val,by
          have:=x.property
          rw [mem_inter] at this
          tauto
        ⟩,⟨y.val,by
          have:=y.property
          rw [mem_inter] at this
          tauto
        ⟩,h
      ⟩,
      ⟨
        ⟨x.val,by
          have:=x.property
          rw [mem_inter] at this
          tauto
        ⟩,⟨y.val,by
          have:=y.property
          rw [mem_inter] at this
          tauto
        ⟩,h
      ⟩
    ⟩

/-- Exercise 3.5.5 (b) -/
def SetTheory.Set.union_of_prod :
  Decidable (∀ (A B C D:Set), (A ×ˢ B) ∪ (C ×ˢ D) = (A ∪ C) ×ˢ (B ∪ D)) := by
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  rw [not_forall]
  let A:Set:={0}
  use A
  rw [not_forall]
  let B:Set:=∅
  use B
  rw [not_forall]
  let C:Set:={1}
  use C
  rw [not_forall]
  let D:Set:={0}
  use D
  have hab:A×ˢB=∅:=by
    ext; aesop
  have hcd:C×ˢD=({
    ((mk_cartesian (1: Nat) (0: Nat)): Object)
  }:Set):=by
    ext;aesop
  have h:(A∪C)×ˢ(B∪D)=({
    ((mk_cartesian (0: Nat) (0: Nat)): Object),
    ((mk_cartesian (1: Nat) (0: Nat)): Object)
  }:Set):=by
    ext;aesop
  rw [hab,hcd,h]
  simp
  intro h
  symm at h
  rw [Set.pair_eq_singleton_iff] at h
  simp at h
  rw [coe_inj] at h
  have:=congrArg fst h
  simp at this

/-- Exercise 3.5.5 (c) -/
theorem sdiff_empty {A:Set} {B:Set}:A\B=∅→A⊆B:=by
  intro h
  rw [subset_def]
  by_contra
  rw [not_forall] at this
  obtain ⟨x,hx⟩:=this
  rw [Classical.not_imp] at hx
  have:x∈A\B:=by
    rw [mem_sdiff]
    exact hx
  exact nonempty_of_inhabited this h

def SetTheory.Set.diff_of_prod :
  Decidable (∀ (A B C D:Set), (A ×ˢ B) \ (C ×ˢ D) = (A \ C) ×ˢ (B \ D)) := by
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  rw [not_forall]
  let A:Set:={0}
  use A
  rw [not_forall]
  let B:Set:={1}
  use B
  rw [not_forall]
  let C:Set:={0}
  use C
  rw [not_forall]
  let D:Set:={0}
  use D
  have hab:A×ˢB=({
    ((mk_cartesian (0: Nat) (1: Nat)): Object)
  }:Set):=by
    ext;aesop
  have hcd:C×ˢD=({
    ((mk_cartesian (0: Nat) (0: Nat)): Object)
  }:Set):=by
    ext;aesop
  have h:(A\C)×ˢ(B\D)=∅:=by
    ext;aesop
  rw [hab,hcd,h]
  simp
  intro h
  have:=sdiff_empty h
  rw [subset_def] at this
  have:=this (mk_cartesian (0: Nat) (1: Nat))
  simp at this
  rw [coe_inj] at this
  have:=congrArg snd this
  simp at this

/--
  Exercise 3.5.6.
-/
theorem SetTheory.Set.prod_subset_prod {A B C D:Set}
  (hA: A ≠ ∅) (hB: B ≠ ∅) (hC: C ≠ ∅) (hD: D ≠ ∅) :
    A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D := by
  constructor
  . intro h
    rw [subset_def,] at h
    constructor
    . rw [subset_def]
      by_contra
      rw [not_forall] at this
      obtain ⟨a,ha⟩:=this
      rw [Classical.not_imp] at ha
      obtain ⟨b,hb⟩:=nonempty_def hB
      let p:=OrderedPair.toObject {fst:=a,snd:=b}
      have:p∈A×ˢB:=by
        rw [mem_cartesian]
        refine ⟨⟨a,ha.1⟩,⟨b,hb⟩,rfl⟩
      have:=h p this
      rw [mem_cartesian] at this
      obtain ⟨c,d,hp⟩:=this
      dsimp [p] at hp
      simp at hp
      have:a∈C:=by
       rw [hp.1]
       exact c.property
      exact ha.2 this
    . rw [subset_def]
      by_contra
      rw [not_forall] at this
      obtain ⟨b,hb⟩:=this
      rw [Classical.not_imp] at hb
      obtain ⟨a,ha⟩:=nonempty_def hA
      let p:=OrderedPair.toObject {fst:=a,snd:=b}
      have:p∈A×ˢB:=by
        rw [mem_cartesian]
        refine ⟨⟨a,ha⟩,⟨b,hb.1⟩,rfl⟩
      have:=h p this
      rw [mem_cartesian] at this
      obtain ⟨c,d,hp⟩:=this
      dsimp [p] at hp
      simp at hp
      have:b∈D:=by
       rw [hp.2]
       exact d.property
      exact hb.2 this
  . intro h
    rw [subset_def]
    intro p hp
    rw [mem_cartesian] at hp
    rw [mem_cartesian]
    obtain ⟨a,b,hp⟩:=hp
    refine ⟨
      ⟨a.val,h.1 a.val a.property⟩,
      ⟨b.val,h.2 b.val b.property⟩,
      hp
    ⟩

def SetTheory.Set.prod_subset_prod' :
  Decidable (∀ (A B C D:Set), A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D) := by
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  rw [not_forall]
  let A:Set:={0}
  use A
  rw [not_forall]
  let B:Set:=∅
  use B
  rw [not_forall]
  let C:Set:=∅
  use C
  rw [not_forall]
  let D:Set:=∅
  use D
  have hab:A×ˢB=∅:=by
    ext;aesop
  have hcd:C×ˢD=∅:=by
    ext;aesop
  rw [hab,hcd]
  simp
  intro h
  exfalso
  have:=h 0 (by simp [A])
  dsimp [C] at this
  exact not_mem_empty 0 this

/-- Exercise 3.5.7 -/
theorem SetTheory.Set.direct_sum {X Y Z:Set} (f: Z → X) (g: Z → Y) :
    ∃! h: Z → X ×ˢ Y, fst ∘ h = f ∧ snd ∘ h = g := by
  have:∃h,fst∘h=f∧snd∘h=g:=by
    let h:Z→X×ˢY:=fun z↦
      let p:=OrderedPair.toObject {fst:=(f z).val,snd:=(g z).val}
      have:p∈X×ˢY:=by
        rw [mem_cartesian]
        refine ⟨f z,g z,?_⟩
        dsimp [p]
      ⟨p,this⟩
    use h
    constructor
    . ext z
      simp
      have:=pair_eq_fst_snd (h z)
      change OrderedPair.toObject {fst:=(f z).val,snd:=(g z).val}=?_ at this
      simp at this
      tauto
    . ext z
      simp
      have:=pair_eq_fst_snd (h z)
      change OrderedPair.toObject {fst:=(f z).val,snd:=(g z).val}=?_ at this
      simp at this
      tauto
  obtain ⟨h,hh⟩:=this
  refine ⟨h,hh,?_⟩
  intro i hi
  ext z
  rw [
    pair_eq_fst_snd,
    pair_eq_fst_snd,
  ]
  simp
  constructor
  . rw [
    coe_inj,
    show fst (i z)=(fst∘i) z by rfl,
    show fst (h z)=(fst∘h) z by rfl,
    hh.1,
    hi.1
  ]
  . rw [
    coe_inj,
    show snd (i z)=(snd∘i) z by rfl,
    show snd (h z)=(snd∘h) z by rfl,
    hh.2,
    hi.2
  ]

/-- Exercise 3.5.8 -/
@[simp]
theorem SetTheory.Set.iProd_empty_iff {n:ℕ} {X: Fin n → Set} :
    iProd X = ∅ ↔ ∃ i, X i = ∅ := by
  constructor
  . intro h
    rw [Set.ext_iff] at h
    simp at h
    by_contra
    apply h
    rw [not_exists] at this
    have:∀i:Fin n,∃x:Object,x∈X i:=by
      intro i
      have:=this i
      exact nonempty_def this
    let f:(i:Fin n)→X i:=fun i↦
      ⟨(this i).choose,(this i).choose_spec⟩
    exact f
  . intro h
    obtain ⟨i,hi⟩:=h
    ext a
    constructor
    . intro ha
      rw [mem_iProd] at ha
      obtain ⟨f,hf⟩:=ha
      have:=f i
      rw [hi] at this
      exfalso
      exact not_mem_empty this.val this.property
    . intro ha
      exfalso
      exact not_mem_empty a ha

/-- Exercise 3.5.9 -/
theorem SetTheory.Set.iUnion_inter_iUnion {I J: Set} (A: I → Set) (B: J → Set) :
    (iUnion I A) ∩ (iUnion J B) = iUnion (I ×ˢ J) (fun p ↦ (A (fst p)) ∩ (B (snd p))) := by
  ext a
  constructor
  . intro h
    rw [mem_inter,mem_iUnion,mem_iUnion] at h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=h
    rw [mem_iUnion]
    let p:=OrderedPair.toObject {fst:=i,snd:=j}
    have hp:p∈I×ˢJ:=by
      rw [mem_cartesian]
      refine ⟨i,j,by dsimp [p]⟩
    use ⟨p,hp⟩
    have:=pair_eq_fst_snd ⟨p,hp⟩
    change OrderedPair.toObject {fst:=i,snd:=j}=?_ at this
    simp at this
    rw [coe_inj,coe_inj] at this
    rw [this.1.symm,this.2.symm,mem_inter]
    tauto
  . intro h
    rw [mem_iUnion] at h
    obtain ⟨p,hp⟩:=h
    rw [mem_inter] at hp
    let i:=fst p
    let j:=snd p
    rw [mem_inter,mem_iUnion,mem_iUnion]
    constructor
    . use i
      dsimp [i]
      tauto
    . use j
      dsimp [j]
      tauto

abbrev SetTheory.Set.graph {X Y:Set} (f: X → Y) : Set :=
  (X ×ˢ Y).specify (fun p ↦ (f (fst p) = snd p))

/-- Exercise 3.5.10 -/
theorem SetTheory.Set.graph_inj {X Y:Set} (f f': X → Y) :
    graph f = graph f' ↔ f = f' := by
  constructor
  . intro h
    dsimp [graph] at h
    rw [Set.ext_iff] at h
    have:∀p:X×ˢY,f (fst p)=snd p↔f' (fst p)=snd p:=by
      intro p
      obtain ⟨x,y,hp⟩:=(mem_cartesian p X Y).mp p.property
      have:=h p
      simp at this
      have:=this x x.property y y.property hp
      exact this
    funext x
    let y:=f x
    let p:=OrderedPair.toObject {fst:=x.val,snd:=y.val}
    have hp:p∈X×ˢY:=by
      rw [mem_cartesian]
      refine ⟨x,y,rfl⟩
    have:=this ⟨p,hp⟩
    let x':=fst ⟨p,hp⟩
    let y':=snd ⟨p,hp⟩
    have hp:=pair_eq_fst_snd ⟨p,hp⟩
    simp at hp
    change OrderedPair.toObject {fst:=x.val,snd:=y.val}=?_ at hp
    simp at hp
    rw [coe_inj,coe_inj] at hp
    rw [hp.1.symm,hp.2.symm] at this
    have:=this.mp rfl
    dsimp [y] at this
    exact this.symm
  . intro h
    rw [h]

theorem SetTheory.Set.is_graph {X Y G:Set} (hG: G ⊆ X ×ˢ Y)
  (hvert: ∀ x:X, ∃! y:Y, ((⟨x,y⟩:OrderedPair):Object) ∈ G) :
    ∃! f: X → Y, G = graph f := by
  have:∃f:X→Y,G=graph f:=by
    let f:X→Y:=fun x↦
      (hvert x).choose
    use f
    ext p
    constructor
    . intro h
      have:=hG p h
      let x:=fst ⟨p,this⟩
      let y:=snd ⟨p,this⟩
      have hp:=pair_eq_fst_snd ⟨p,this⟩
      simp at hp
      rw [
        show fst ⟨p,this⟩=x by rfl,
        show snd ⟨p,this⟩=y by rfl,
      ] at hp
      dsimp [graph]
      simp
      refine ⟨⟨x,x.property,y,y.property,hp⟩,?_⟩
      change f x=y
      dsimp [f]
      have:=hvert x
      let y':=this.choose
      change y'=y
      let hy:=this.choose_spec.2 y (by simp;rw [hp.symm];exact h)
      rw [hy]
    . intro h
      simp at h
      have:p∈X×ˢY:=by
        rw [mem_cartesian]
        obtain ⟨⟨x,hx,y,hy,hp⟩,h⟩:=h
        refine ⟨⟨x,hx⟩,⟨y,hy⟩,hp⟩
      have hp:=pair_eq_fst_snd ⟨p,this⟩
      simp at hp
      let x:=fst ⟨p,this⟩
      let y:=snd ⟨p,this⟩
      change p=OrderedPair.toObject {fst:=x.val,snd:=y.val} at hp
      obtain ⟨⟨x',hx',y',hy',hp'⟩,h⟩:=h
      change f x=y at h
      dsimp [f] at h
      let hx:=hvert x
      change hx.choose=y at h
      have:=hx.choose_spec.1
      rw [h] at this
      rw [hp]
      exact this
  obtain ⟨f,hf⟩:=this
  refine ⟨f,hf,?_⟩
  intro g hg
  have:=hg.symm.trans hf
  exact (graph_inj g f).mp this

/--
  Exercise 3.5.11. This trivially follows from {name}`SetTheory.Set.powerset_axiom`, but the
  exercise is to derive it from {name}`SetTheory.Set.exists_powerset` instead.
-/
theorem SetTheory.Set.powerset_axiom' (X Y:Set) :
    ∃! S:Set, ∀(F:Object), F ∈ S ↔ ∃ f: X → Y, f = F :=by
  have:∃S':Set,∀(F:Object),F∈S'↔∃f:X→Y,f=F:=by
    have:∃S:Set,∀(F:Object),F∈S↔∃f:X→Y,graph f=F:=by
      obtain ⟨Z,hZ⟩:=exists_powerset (X×ˢY)
      let S:Set:=Z.specify fun z↦
        ∃G:Set,z.val=G∧∀x:X,∃!y:Y,((⟨x,y⟩:OrderedPair):Object)∈G
      have:∀F∈S,∃G:Set,G=F∧G⊆X×ˢY:=by
        intro F hF
        dsimp [S] at hF
        simp at hF
        have:=(hZ F).mp hF.1
        obtain ⟨G,hG⟩:=this
        use G
        tauto
      use S
      intro F
      constructor
      . intro h
        have:=this F h
        obtain ⟨G,hG⟩:=this
        have:=is_graph hG.2 (by
          dsimp [S] at h
          simp at h
          obtain ⟨_,G',hG',h⟩:=h
          have:=hG.1.trans hG'
          simp at this
          rw [this]
          intro x
          have:=h x.val x.property
          simp at this
          exact this
        )
        obtain ⟨f,hf⟩:=this
        simp at hf
        use f
        rw [hf.1.symm,hG.1]
      intro h
      obtain ⟨f,hf⟩:=h
      dsimp [S]
      simp
      constructor
      . exact (hZ F).mpr (by
          use graph f;
          refine ⟨hf.symm,?_⟩
          rw [subset_def]
          intro p hp
          dsimp [graph] at hp
          simp at hp
          obtain ⟨⟨x,hx,y,hy,hp⟩,_⟩:=hp
          rw [mem_cartesian]
          refine ⟨⟨x,hx⟩,⟨y,hy⟩,hp⟩
        )
      use graph f
      refine ⟨hf.symm,?_⟩
      intro x hx
      let x':X:=⟨x,hx⟩
      let p:=OrderedPair.toObject {fst:=x',snd:=f x'}
      have hp:p∈X×ˢY:=by
        rw [mem_cartesian]
        refine ⟨x',f x',rfl⟩
      let p':X×ˢY:=⟨p,hp⟩
      have:=pair_eq_fst_snd p'
      simp at this
      change p=?_ at this
      dsimp [p] at this
      simp at this
      rw [coe_inj,coe_inj] at this
      obtain ⟨hx',hy⟩:=this
      have:p∈graph f:=by
        dsimp [graph]
        simp
        refine ⟨⟨x,hx,f x',(f x').property,rfl⟩,?_⟩
        rw [hx'.symm,hy.symm]
      refine ⟨f x',by change p∈graph f;exact this,?_⟩
      intro y' hy'
      change OrderedPair.toObject {fst:=x'.val,snd:=y'.val}∈graph f at hy'
      dsimp [graph] at hy'
      simp at hy'
      let p'':=OrderedPair.toObject {fst:=x',snd:=y'}
      have:p''∈X×ˢY:=by
        rw [mem_cartesian]
        refine ⟨x',y',rfl⟩
      have:=pair_eq_fst_snd ⟨p'',this⟩
      dsimp [p''] at this
      simp at this
      rw [coe_inj,coe_inj] at this
      rw [this.1.symm,this.2.symm] at hy'
      rw [hy'.symm]
    obtain ⟨S,hS⟩:=this
    let S':Set:=S.replace (P:=fun F F'↦
      ∃f:X→Y,set_to_object (graph f)=F∧f=F'
    ) (by
      intro s x y hxy
      simp at hxy
      obtain ⟨⟨f,⟨hfs,hfx⟩⟩,⟨f',⟨hf's,hfy⟩⟩⟩:=hxy
      have:=hfs.trans hf's.symm
      simp at this
      rw [graph_inj] at this
      rw [hfx.symm,hfy.symm,this]
    )
    use S'
    intro F'
    dsimp [S']
    simp
    constructor
    . intro h
      tauto
    intro h
    obtain ⟨f,hf⟩:=h
    use f
    refine ⟨?_,hf⟩
    have:=(hS (set_to_object (graph f))).mpr (by use f)
    exact this
  obtain ⟨s,hs⟩:=this
  refine ⟨s,hs,?_⟩
  intro t ht
  ext F
  rw [hs F,ht F]

def recurse {X:Set} (F:ℕ→X→X) (c:X):ℕ→X
| 0=>c
| n+1=>F n (recurse F c n)

/-- Exercise 3.5.12, with errata from web site incorporated -/
theorem SetTheory.Set.recursion (X: Set) (f: nat → X → X) (c:X) :
    ∃! a: nat → X, a 0 = c ∧ ∀ n, a (n + 1:ℕ) = f n (a n) := by
  have:∃a:nat→X,a 0=c∧∀ n,a (n+1:ℕ)=f n (a n):=by
    let F:ℕ→X→X:=fun n x↦
      f (n:nat) x
    let A:ℕ→X:=fun n↦
      recurse F c n
    let a:nat→X:=fun n↦
      A (nat_equiv.symm n)
    use a
    constructor
    . dsimp [a]
      simp
      dsimp [A]
      rfl
    . intro n
      dsimp [a]
      simp
      rfl
  obtain ⟨a,ha⟩:=this
  refine ⟨a,ha,?_⟩
  intro b hb
  ext x
  let n:=nat_equiv.symm x
  rw [
    show x=(n:nat) by dsimp [n];simp,
  ]
  induction n with
  | zero=>
    change (b 0).val=(a 0).val
    rw [ha.1,hb.1]
  | succ n ih=>
    rw [coe_inj] at ih
    rw [ha.2,hb.2,ih]

/-- Exercise 3.5.13 -/
theorem SetTheory.Set.nat_unique (nat':Set) (zero:nat') (succ:nat' → nat')
  (succ_ne: ∀ n:nat', succ n ≠ zero) (succ_of_ne: ∀ n m:nat', n ≠ m → succ n ≠ succ m)
  (ind: ∀ P: nat' → Prop, P zero → (∀ n, P n → P (succ n)) → ∀ n, P n) :
    ∃! f : nat → nat', Function.Bijective f ∧ f 0 = zero
    ∧ ∀ (n:nat) (n':nat'), f n = n' ↔ f (n+1:ℕ) = succ n' := by
  have nat_coe_eq {m:nat} {n} : (m:ℕ) = n → m = n := by aesop
  have nat_coe_eq_zero {m:nat} : (m:ℕ) = 0 → m = 0 := nat_coe_eq
  obtain ⟨f, hf⟩ := recursion nat' (
    -- nat.toSubtype → nat'.toSubtype → nat'.toSubtype
    fun _ n↦
      succ n
  ) (
    -- nat'.toSubtype
    zero
  )
  simp at hf
  apply existsUnique_of_exists_of_unique
  · use f
    constructor
    · constructor
      · intro x1 x2 heq
        induction' hx1: (x1:ℕ) with i ih generalizing x1 x2
        · have:=nat_coe_eq_zero hx1
          rw [this]
          rw [this,hf.1.1] at heq
          symm
          rw [←nat_equiv_symm_inj]
          simp
          by_contra h
          obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h
          have hk:=nat_coe_eq hk
          simp at hk
          rw [hk] at heq
          have:=hf.1.2 k
          rw [this] at heq
          exact succ_ne (f (k:nat)) heq.symm
        have:=nat_coe_eq hx1
        rw [this]
        rw [this,hf.1.2] at heq
        symm
        have:nat_equiv.symm x2≠nat_equiv.symm 0:=by
          by_contra
          rw [nat_equiv_symm_inj] at this
          rw [this,hf.1.1] at heq
          exact succ_ne (f (i:nat)) heq
        simp at this
        obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero this
        have hk:=nat_coe_eq hk
        simp at hk
        rw [hk]
        simp
        rw [hk,hf.1.2] at heq
        have:f (i:nat)=f (k:nat):=by
          by_contra
          exact succ_of_ne _ _ this heq
        have:=ih this (by simp)
        rw [nat_equiv_inj] at this
        exact this.symm
      apply ind
      . use 0
        exact hf.1.1
      . intro n ih
        obtain ⟨a,ha⟩:=ih
        let b:=nat_equiv.symm a
        use ((b.succ):nat)
        simp
        rw [hf.1.2]
        dsimp [b]
        simp
        rw [ha]
    refine ⟨hf.1.1,?_⟩
    intro n n'
    constructor
    . intro h
      rw [hf.1.2]
      simp
      rw [h]
    . intro h
      rw [hf.1.2] at h
      simp at h
      by_contra
      exact succ_of_ne _ _ this h
  intro F G hF hG
  have:∀(n:ℕ),F ↑(n+1)=succ (F ↑n):=by
    intro n
    have:=hF.2.2 (n:nat)
    let n':=F n
    have:=this n'
    dsimp [n'] at this
    simp at this
    exact this
  have:=hf.2 F hF.2.1 this
  rw [this]
  have:∀(n:ℕ),G ↑(n+1)=succ (G ↑n):=by
    intro n
    have:=hG.2.2 (n:nat)
    let n':=G n
    have:=this n'
    dsimp [n'] at this
    simp at this
    exact this
  have:=hf.2 G hG.2.1 this
  rw [this]


end Chapter3
