import Mathlib.Tactic
import Analysis.Section_2_3

/-!
# Analysis I, Chapter 2 epilogue: Isomorphism with the Mathlib natural numbers

In this (technical) epilogue, we show that the "Chapter 2" natural numbers {name}`Chapter2.Nat` are
isomorphic in various senses to the standard natural numbers {lean}`ℕ`.

After this epilogue, {name}`Chapter2.Nat` will be deprecated, and we will instead use the standard
natural numbers {lean}`ℕ` throughout.  In particular, one should use the full Mathlib API for {lean}`ℕ` for
all subsequent chapters, in lieu of the {name}`Chapter2.Nat` API.

Filling the sorries here requires both the {name}`Chapter2.Nat` API and the Mathlib API for the standard
natural numbers {lean}`ℕ`.  As such, they are excellent exercises to prepare you for the aforementioned
transition.

In second half of this section we also give a fully axiomatic treatment of the natural numbers
via the Peano axioms. The treatment in the preceding three sections was only partially axiomatic,
because we used a specific construction {name}`Chapter2.Nat` of the natural numbers that was an inductive
type, and used that inductive type to construct a recursor.  Here, we give some exercises to show
how one can accomplish the same tasks directly from the Peano axioms, without knowing the specific
implementation of the natural numbers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

/-- Converting a Chapter 2 natural number to a Mathlib natural number. -/
abbrev Chapter2.Nat.toNat (n : Chapter2.Nat) : ℕ := match n with
  | zero => 0
  | succ n' => n'.toNat + 1

lemma Chapter2.Nat.zero_toNat : (0 : Chapter2.Nat).toNat = 0 := rfl

lemma Chapter2.Nat.succ_toNat (n : Chapter2.Nat) : (n++).toNat = n.toNat + 1 := rfl

/-- The conversion is a bijection. Here we use the existing capability (from Section 2.1) to map
the Mathlib natural numbers to the Chapter 2 natural numbers. -/
abbrev Chapter2.Nat.equivNat : Chapter2.Nat ≃ ℕ where
  toFun := toNat
  invFun n := (n:Chapter2.Nat)
  left_inv n := by
    induction' n with n hn; rfl
    simp [hn]
    rw [succ_eq_add_one]
  right_inv n := by
    induction' n with n hn; rfl
    simp [←succ_eq_add_one, hn]

/-- The conversion preserves addition. -/
abbrev Chapter2.Nat.map_add : ∀ (n m : Nat), (n + m).toNat = n.toNat + m.toNat := by
  intro n m
  induction' n with n hn
  · rw [show zero = 0 from rfl, zero_add, _root_.Nat.zero_add]
  rw [
    Nat.succ_add,
    Nat.succ_toNat,
    hn,
    Nat.succ_toNat,
    _root_.Nat.add_assoc,
    _root_.Nat.add_comm m.toNat 1,
    ←_root_.Nat.add_assoc,
  ]

/-- The conversion preserves multiplication. -/
abbrev Chapter2.Nat.map_mul : ∀ (n m : Nat), (n * m).toNat = n.toNat * m.toNat := by
  intro n m
  induction' n with n hn
  . --
    rw [
      show zero=0 from rfl,
      Nat.zero_mul,
      _root_.Nat.zero_mul,
    ]
  rw [
    Nat.succ_mul,
    Nat.succ_toNat,
    _root_.Nat.add_mul,
    _root_.Nat.one_mul,
    map_add,
    hn
  ]

/-- The conversion preserves order. -/
abbrev Chapter2.Nat.map_le_map_iff : ∀ {n m : Nat}, n.toNat ≤ m.toNat ↔ n ≤ m := by
  intro n m
  constructor
  . intro h
    obtain ⟨K,hK⟩:=Nat.le.dest h
    rw [
      Nat.le_iff
    ]
    let k:Nat:=equivNat.symm K
    use k
    apply equivNat.injective
    change m.toNat=(n+k).toNat
    rw [
      map_add,
    ]
    have:K=k.toNat:=by
      change K=equivNat (equivNat.symm K)
      exact (equivNat.apply_symm_apply K).symm
    rw [
      this
    ] at hK
    exact hK.symm
  . intro h
    obtain ⟨k,hk⟩:=(Nat.le_iff n m).mp h
    rw [
      hk,
      map_add
    ]
    exact _root_.Nat.le_add_right n.toNat k.toNat

abbrev Chapter2.Nat.equivNat_ordered_ring : Chapter2.Nat ≃+*o ℕ where
  toEquiv := equivNat
  map_add' := map_add
  map_mul' := map_mul
  map_le_map_iff' := map_le_map_iff

/-- The conversion preserves exponentiation. -/
lemma Chapter2.Nat.pow_eq_pow (n m : Chapter2.Nat) :
    n.toNat ^ m.toNat = (n^m).toNat := by
  induction' m with m hm
  . --
    rw [
      show zero=0 by rfl,
      Nat.pow_zero,
      _root_.Nat.pow_zero,
    ]
  rw [
    Nat.pow_succ,
    map_mul,
    _root_.Nat.pow_succ,
    hm
  ]


/-- The Peano axioms for an abstract type {name}`Nat` -/
@[ext]
structure PeanoAxioms where
  Nat : Type
  zero : Nat -- Axiom 2.1
  succ : Nat → Nat -- Axiom 2.2
  succ_ne : ∀ n : Nat, succ n ≠ zero -- Axiom 2.3
  succ_cancel : ∀ {n m : Nat}, succ n = succ m → n = m -- Axiom 2.4
  induction : ∀ (P : Nat → Prop),
    P zero → (∀ n : Nat, P n → P (succ n)) → ∀ n : Nat, P n -- Axiom 2.5

namespace PeanoAxioms

/-- The Chapter 2 natural numbers obey the Peano axioms. -/
def Chapter2_Nat : PeanoAxioms where
  Nat := Chapter2.Nat
  zero := Chapter2.Nat.zero
  succ := Chapter2.Nat.succ
  succ_ne := Chapter2.Nat.succ_ne
  succ_cancel := Chapter2.Nat.succ_cancel
  induction := Chapter2.Nat.induction

/-- The Mathlib natural numbers obey the Peano axioms. -/
def Mathlib_Nat : PeanoAxioms where
  Nat := ℕ
  zero := 0
  succ := Nat.succ
  succ_ne := Nat.succ_ne_zero
  succ_cancel := Nat.succ_inj.mp
  induction _ := Nat.rec

/-- One can map the Mathlib natural numbers into any other structure obeying the Peano axioms. -/
abbrev natCast (P : PeanoAxioms) : ℕ → P.Nat := fun n ↦ match n with
  | Nat.zero => P.zero
  | Nat.succ n => P.succ (natCast P n)

/-- One can start the proof here with {syntax tactic}`unfold Function.Injective`, although it is not strictly necessary. -/
theorem natCast_injective (P : PeanoAxioms) : Function.Injective P.natCast := by
  unfold Function.Injective
  intro x
  induction' x with x hx
  . intro y h
    cases y with
    | zero=>
      rfl
    | succ y=>
      rw [
        ←_root_.Nat.succ_eq_add_one,
        show P.natCast 0=P.zero by rfl,
        show P.natCast y.succ=P.succ (P.natCast y) by rfl,
      ] at h
      exact ((P.succ_ne (P.natCast y)) h.symm).elim
  intro y h
  cases y with
  | zero=>
    rw [
      ←_root_.Nat.succ_eq_add_one,
      show P.natCast 0=P.zero by rfl,
      show P.natCast x.succ=P.succ (P.natCast x) by rfl,
    ] at h
    exact ((P.succ_ne (P.natCast x)) h).elim
  | succ y=>
    rw [
      ←_root_.Nat.succ_eq_add_one,
      ←_root_.Nat.succ_eq_add_one,
      show P.natCast x.succ=P.succ (P.natCast x) by rfl,
      show P.natCast y.succ=P.succ (P.natCast y) by rfl,
    ] at h
    have:P.natCast x=P.natCast y:=P.succ_cancel h
    have:x=y:=hx this
    exact _root_.Nat.add_right_cancel_iff.mpr this

/-- One can start the proof here with {syntax tactic}`unfold Function.Surjective`, although it is not strictly necessary. -/
theorem natCast_surjective (P : PeanoAxioms) : Function.Surjective P.natCast := by
  unfold Function.Surjective
  intro x
  revert x; apply P.induction
  . use 0
  intro x hx
  obtain ⟨y,hy⟩:=hx
  have:P.natCast y.succ=P.succ x:=by
    rw [
      show P.natCast y.succ=P.succ (P.natCast y) by rfl,
      hy
    ]
  use y.succ

/-- The notion of an equivalence between two structures obeying the Peano axioms.
    The symbol {kw (of := «term_≃_»)}`≃` is an alias for Mathlib's {name}`Equiv` class; for instance {lean}`P.Nat ≃ Q.Nat` is
    an alias for {lean}`_root_.Equiv P.Nat Q.Nat`. -/
class Equiv (P Q : PeanoAxioms) where
  equiv : P.Nat ≃ Q.Nat
  equiv_zero : equiv P.zero = Q.zero
  equiv_succ : ∀ n : P.Nat, equiv (P.succ n) = Q.succ (equiv n)

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.symm {P Q: PeanoAxioms} (equiv : Equiv P Q) : Equiv Q P where
  equiv := equiv.equiv.symm
  equiv_zero := by
    rw [
      equiv.equiv_zero.symm,
    ]
    simp
  equiv_succ n := by
    rw [
      show n=equiv.equiv (equiv.equiv.symm n) by simp,
      (equiv.equiv_succ (equiv.equiv.symm n)).symm
    ]
    simp

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.trans {P Q R: PeanoAxioms} (equiv1 : Equiv P Q) (equiv2 : Equiv Q R) : Equiv P R where
  equiv := equiv1.equiv.trans equiv2.equiv
  equiv_zero := by
    rw [
      equiv2.equiv_zero.symm,
      equiv1.equiv_zero.symm,
    ]
    simp
  equiv_succ n := by
    -- equiv1 (P.succ n)=Q.succ (equiv1 n)
    -- equiv2 (Q.succ n)=R.succ (equiv2 n)
    change equiv2.equiv (equiv1.equiv (P.succ n))=
        R.succ ((equiv2.equiv (equiv1.equiv n)))
    rw [
      equiv1.equiv_succ,
      equiv2.equiv_succ
    ]
    -- have:P.succ n=equiv1.equiv.symm (Q.succ (equiv n)):=by
    --   rw [
    --     (equiv1.equiv_succ n).symm,
    --   ]
    --   simp
    -- rw [
    --   this
    -- ]
    -- simp
    -- have:Q.succ (equiv1.equiv n)=equiv2.equiv.symm (R.succ (equiv2.equiv (equiv1.equiv n))):=by
    --   rw [
    --     (equiv2.equiv_succ (equiv n)).symm,
    --   ]
    --   simp
    -- rw [
    --   this
    -- ]
    -- simp

/-- Useful Mathlib tools for inverting bijections include {name}`Function.surjInv` and {name}`Function.invFun`. -/
noncomputable abbrev Equiv.fromNat (P : PeanoAxioms) : Equiv Mathlib_Nat P where
  equiv := {
    toFun := P.natCast
    invFun := by
      exact Function.surjInv (natCast_surjective P)
    left_inv := by
      unfold Function.LeftInverse
      intro x
      apply natCast_injective P
      exact Function.surjInv_eq (natCast_surjective P) (P.natCast x)
    right_inv := by
      unfold Function.RightInverse
      unfold Function.LeftInverse
      exact Function.surjInv_eq (natCast_surjective P)
  }
  equiv_zero := by rfl
  equiv_succ n := by rfl

/-- The task here is to establish that any two structures obeying the Peano axioms are equivalent. -/
noncomputable abbrev Equiv.mk' (P Q : PeanoAxioms) : Equiv P Q := by
  exact Equiv.trans (Equiv.symm (fromNat P)) (fromNat Q)

/-- There is only one equivalence between any two structures obeying the Peano axioms. -/
theorem Equiv.uniq {P Q : PeanoAxioms} (equiv1 equiv2 : PeanoAxioms.Equiv P Q) :
    equiv1 = equiv2 := by
  obtain ⟨equiv1, equiv_zero1, equiv_succ1⟩ := equiv1
  obtain ⟨equiv2, equiv_zero2, equiv_succ2⟩ := equiv2
  congr
  ext n
  revert n; apply P.induction
  . --
    rw [
      equiv_zero1,
      equiv_zero2
    ]
  intro n ih
  rw [
    equiv_succ1,
    equiv_succ2,
    ih,
  ]

def recurse(F:ℕ→ℕ→ℕ)(C:ℕ):ℕ→ℕ
| 0=>C
| Nat.succ n=>F n (recurse F C n)

/-- A sample result: recursion is well-defined on any structure obeying the Peano axioms -/
theorem Nat.recurse_uniq {P : PeanoAxioms} (f: P.Nat → P.Nat → P.Nat) (c: P.Nat) :
    ∃! (a: P.Nat → P.Nat), a P.zero = c ∧ ∀ n, a (P.succ n) = f n (a n) := by
  let inv:=Function.surjInv (natCast_surjective P)
  have hinv_x:∀x,inv (P.natCast x)=x:=by
    intro x
    apply natCast_injective P
    rw [
      Function.surjInv_eq (natCast_surjective P)
    ]
  have hinv_succ:∀x,inv (P.succ (P.natCast x))=x.succ:=by
    intro x
    apply natCast_injective P
    rw [
      Function.surjInv_eq (natCast_surjective P)
    ]
  let C:ℕ:=inv c
  let F:ℕ→ℕ→ℕ:=fun x y=>
    inv (f (P.natCast x) (P.natCast y))
  let a:P.Nat→P.Nat:=fun n=>P.natCast (recurse F C (inv n))
  use a
  simp
  have h0:a P.zero=c:=by
    rw [
      show a P.zero=P.natCast (recurse F C (inv P.zero)) by rfl,
      hinv_x 0,
      show recurse F C 0=C by rfl,
      Function.surjInv_eq (natCast_surjective P)
    ]
  have hsucc:∀n,a (P.succ n)=f n (a n):=by
    intro n
    revert n; apply P.induction
    . --
      rw [
        h0,
        show a (P.succ P.zero)=P.natCast (recurse F C (inv (P.succ (P.natCast 0)))) by rfl,
        hinv_succ,
        recurse,
        recurse,
        show F 0 C=inv (f (P.natCast 0) (P.natCast C)) by rfl,
        show P.natCast 0=P.zero by rfl,
        show P.natCast C=c by exact Function.surjInv_eq (natCast_surjective P) c,
        Function.surjInv_eq (natCast_surjective P)
      ]
    intro n ih
    have:∃x,P.natCast x=P.succ n:=natCast_surjective P (P.succ n)
    obtain ⟨x,hx⟩:=this
    rw [
      hx.symm,
      show a (P.succ (P.natCast x))=P.natCast (recurse F C (inv (P.succ (P.natCast x)))) by rfl,
      hinv_succ,
      recurse,
      show F x (recurse F C x)=inv (f (P.natCast x) (P.natCast (recurse F C x))) by rfl,
      show a (P.natCast x)=P.natCast (recurse F C (inv (P.natCast x))) by rfl,
      hinv_x,
      Function.surjInv_eq (natCast_surjective P)
    ]
  constructor
  . exact ⟨h0,hsucc⟩
  . intro y hy0 hysucc
    ext n
    revert n; apply P.induction
    . --
      rw [
        h0,
        hy0
      ]
    intro n ih
    rw [
      hsucc,
      hysucc,
      ih
    ]

end PeanoAxioms
