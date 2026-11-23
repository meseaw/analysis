import Mathlib.Tactic
import Analysis.Section_2_1

/-!
# Analysis I, Section 2.2: Addition

This file is a translation of Section 2.2 of Analysis I to Lean 4.  All numbering refers to the
original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of addition and order for the "Chapter 2" natural numbers, {name}`Chapter2.Nat`.
- Establishment of basic properties of addition and order.

Note: at the end of this chapter, the {name}`Chapter2.Nat` class will be deprecated in favor of the
standard Mathlib class {name}`_root_.Nat`, or {lean}`ℕ`.  However, we will develop the properties of
{name}`Chapter2.Nat` "by hand" for pedagogical purposes.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their
tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter2

/-- Definition 2.2.1. (Addition of natural numbers).
    Compare with Mathlib's {name}`Nat.add` -/
abbrev Nat.add (n m : Nat) : Nat := Nat.recurse (fun _ sum ↦ sum++) m n

/-- This instance allows for the {kw (of := «term_+_»)}`+` notation to be used for natural number
    addition. -/
instance Nat.instAdd : Add Nat where add := add

/-- Compare with Mathlib's {name}`Nat.zero_add`. -/
@[simp]
theorem Nat.zero_add (m: Nat) : 0 + m = m := recurse_zero (fun _ sum ↦ sum++) _

/-- Compare with Mathlib's {name}`Nat.succ_add`. -/
theorem Nat.succ_add (n m: Nat) : n++ + m = (n+m)++ := by rfl

/-- Compare with Mathlib's {name}`Nat.one_add`. -/
theorem Nat.one_add (m:Nat) : 1 + m = m++ := by
  rw [show 1 = 0++ from rfl, succ_add, zero_add]

theorem Nat.two_add (m:Nat) : 2 + m = (m++)++ := by
  rw [show 2 = 1++ from rfl, succ_add, one_add]

example : (2:Nat) + 3 = 5 := by
  rw [Nat.two_add, show 3++=4 from rfl, show 4++=5 from rfl]

-- The sum of two natural numbers is again a natural number.
#check (fun (n m:Nat) ↦ n + m)

/-- Lemma 2.2.2 ({lean}`n + 0 = n`). Compare with Mathlib's {name}`Nat.add_zero`. -/
@[simp]
lemma Nat.add_zero (n:Nat) : n + 0 = n := by
  -- This proof is written to follow the structure of the original text.
  revert n; apply induction
  . exact zero_add 0
  intro n ih
  calc
    (n++) + 0 = (n + 0)++ := by rfl
    _ = n++ := by rw [ih]

/-- Lemma 2.2.3 ({lean}`n+(m++) = (n+m)++`). Compare with Mathlib's {name}`Nat.add_succ`. -/
lemma Nat.add_succ (n m:Nat) : n + (m++) = (n + m)++ := by
  -- this proof is written to follow the structure of the original text.
  revert n; apply induction
  . rw [zero_add, zero_add]
  intro n ih
  rw [succ_add, ih]
  rw [succ_add]


/-- {lean}`n++ = n + 1` (Why?). Compare with Mathlib's {name}`Nat.succ_eq_add_one` -/
theorem Nat.succ_eq_add_one (n:Nat) : n++ = n + 1 := by
  revert n; apply induction
  . exact Nat.zero_succ
  intro n ih
  calc
   (n++)++=(n+1)++:=by rw [ih]
   _=(n++)+1:=by rw [Nat.succ_add]

/-- Proposition 2.2.4 (Addition is commutative). Compare with Mathlib's {name}`Nat.add_comm` -/
theorem Nat.add_comm (n m:Nat) : n + m = m + n := by
  -- this proof is written to follow the structure of the original text.
  revert n; apply induction
  . rw [zero_add, add_zero]
  intro n ih
  rw [succ_add]
  rw [add_succ, ih]

/-- Proposition 2.2.5 (Addition is associative) / Exercise 2.2.1
    Compare with Mathlib's {name}`Nat.add_assoc`. -/
theorem Nat.add_assoc (a b c:Nat) : (a + b) + c = a + (b + c) := by
  revert a; apply induction
  . rw [zero_add,zero_add]
  intro a ih
  calc
    ((a++)+b)+c=((a+b)++)+c:=by rw [Nat.succ_add]
    _=((a+b)+c)++:=by rw [Nat.succ_add]
    _=(a+(b+c))++:=by rw [ih]
    _=(a++)+(b+c):=by rw [Nat.succ_add]

/-- Proposition 2.2.6 (Cancellation law).
    Compare with Mathlib's {name}`Nat.add_left_cancel`. -/
theorem Nat.add_left_cancel (a b c:Nat) (habc: a + b = a + c) : b = c := by
  -- This proof is written to follow the structure of the original text.
  revert a; apply induction
  . intro hbc
    rwa [zero_add, zero_add] at hbc
  intro a ih hbc
  rw [succ_add, succ_add] at hbc
  replace hbc := succ_cancel hbc
  exact ih hbc


/-- (Not from textbook) {name}`Nat` can be given the structure of a commutative additive monoid.
    This permits tactics such as {tactic}`abel` to apply to the Chapter 2 natural numbers. -/
instance Nat.addCommMonoid : AddCommMonoid Nat where
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec

/-- This illustration of the {tactic}`abel` tactic is not from the
    textbook. -/
example (a b c d:Nat) : (a+b)+(c+0+d) = (b+c)+(d+a) := by abel

/-- Definition 2.2.7 (Positive natural numbers). -/
def Nat.IsPos (n:Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n:Nat) : n.IsPos ↔ n ≠ 0 := by rfl

/-- Proposition 2.2.8 (positive plus natural number is positive).
    Compare with Mathlib's {name}`Nat.add_pos_left`. -/
theorem Nat.add_pos_left {a:Nat} (b:Nat) (ha: a.IsPos) : (a + b).IsPos := by
  -- This proof is written to follow the structure of the original text.
  revert b; apply induction
  . rwa [add_zero]
  intro b hab
  rw [add_succ]
  have : (a+b)++ ≠ 0 := succ_ne _
  exact this

/-- Compare with Mathlib's {name}`Nat.add_pos_right`.

This theorem is a consequence of the previous theorem and {name}`add_comm`, and {tactic}`grind` can
automatically discover such proofs. -/
theorem Nat.add_pos_right {a:Nat} (b:Nat) (ha: a.IsPos) : (b + a).IsPos := by
  grind [add_comm, add_pos_left]

/-- Corollary 2.2.9 (if sum vanishes, then summands vanish).
    Compare with Mathlib's {name}`Nat.add_eq_zero`. -/
theorem Nat.add_eq_zero (a b:Nat) (hab: a + b = 0) : a = 0 ∧ b = 0 := by
  -- This proof is written to follow the structure of the original text.
  by_contra h
  simp only [not_and_or, ←ne_eq] at h
  obtain ha | hb := h
  . rw [← isPos_iff] at ha
    observe : (a + b).IsPos
    contradiction
  rw [← isPos_iff] at hb
  observe : (a + b).IsPos
  contradiction

/-
The API in `Tools/ExistsUnique.Lean`, and the method `existsUnique_of_exists_of_unique` in
particular, may be useful for the next problem.  Also, the `obtain` tactic is
useful for extracting witnesses from existential statements; for instance, `obtain ⟨ x, hx ⟩ := h`
extracts a witness `x` and a proof `hx : P x` of the property from a hypothesis `h : ∃ x, P x`.
-/

#check existsUnique_of_exists_of_unique

/-- Lemma 2.2.10 (unique predecessor) / Exercise 2.2.2 -/
lemma Nat.uniq_succ_eq (a:Nat) (ha: a.IsPos) : ∃! b, b++ = a := by
  have hex(a:Nat)(ha:a.IsPos):∃b:Nat,b++=a:=by
    revert a; apply induction
    . intro ha
      contradiction
    intro a ih ha
    exact ⟨a,rfl⟩
  have heq(a:Nat)(ha:a.IsPos):∀x y:Nat,x++=a→y++=a→x=y:=by
    intro x y hx hy
    have hxy:x++=y++:=hx.trans hy.symm
    exact Nat.succ_cancel hxy
  exact existsUnique_of_exists_of_unique (hex a ha) (heq a ha)

/-- Definition 2.2.11 (Ordering of the natural numbers).
    This defines the {kw (of := «term_≤_»)}`≤` notation on the natural numbers. -/
instance Nat.instLE : LE Nat where
  le n m := ∃ a:Nat, m = n + a

/-- Definition 2.2.11 (Ordering of the natural numbers).
    This defines the {kw (of := «term_<_»)}`<` notation on the natural numbers. -/
instance Nat.instLT : LT Nat where
  lt n m := n ≤ m ∧ n ≠ m

/-- Compare with Mathlib's {name}`le_iff_exists_add`. -/
lemma Nat.le_iff (n m:Nat) : n ≤ m ↔ ∃ a:Nat, m = n + a := by rfl

lemma Nat.lt_iff (n m:Nat) : n < m ↔ (∃ a:Nat, m = n + a) ∧ n ≠ m := by rfl

/-- Compare with Mathlib's {name}`ge_iff_le`. -/
@[symm]
lemma Nat.ge_iff_le (n m:Nat) : n ≥ m ↔ m ≤ n := by rfl

/-- Compare with Mathlib's {name}`gt_iff_lt`. -/
@[symm]
lemma Nat.gt_iff_lt (n m:Nat) : n > m ↔ m < n := by rfl

/-- Compare with Mathlib's {name}`Nat.le_of_lt`. -/
lemma Nat.le_of_lt {n m:Nat} (hnm: n < m) : n ≤ m := hnm.1

/-- Compare with Mathlib's {name}`Nat.le_iff_lt_or_eq`. -/
lemma Nat.le_iff_lt_or_eq (n m:Nat) : n ≤ m ↔ n < m ∨ n = m := by
  rw [Nat.le_iff, Nat.lt_iff]
  by_cases h : n = m
  . simp [h]
    use 0
    rw [add_zero]
  simp [h]

example : (8:Nat) > 5 := by
  rw [Nat.gt_iff_lt, Nat.lt_iff]
  constructor
  . have : (8:Nat) = 5 + 3 := by rfl
    rw [this]
    use 3
  decide

/-- Compare with Mathlib's {name}`Nat.lt_succ_self`. -/
theorem Nat.succ_gt_self (n:Nat) : n++ > n := by
  have h1:∃x:Nat,n++=n+x:=by
    use 1
    exact Nat.succ_eq_add_one n
  have h2(x:Nat):x++≠x:=by
    revert x; apply induction
    . intro h
      have h01:0++=1:=by rfl
      rw [h01] at h
      contradiction
    intro x ih hx
    have h:x++=x:=by
      exact Nat.succ_cancel hx
    contradiction
  rw [Nat.gt_iff_lt,Nat.lt_iff]
  exact ⟨h1,fun h=>h2 n h.symm⟩

/-- Proposition 2.2.12 (Basic properties of order for natural numbers) / Exercise 2.2.3

(a) (Order is reflexive). Compare with Mathlib's {name}`Nat.le_refl`. -/
theorem Nat.ge_refl (a:Nat) : a ≥ a := by
  rw [Nat.ge_iff_le,Nat.le_iff]
  use 0
  rw [add_zero]

@[refl]
theorem Nat.le_refl (a:Nat) : a ≤ a := a.ge_refl

/-- The refl tag allows for the {tactic}`rfl` tactic to work for inequalities. -/
example (a b:Nat): a+b ≥ a+b := by rfl

/-- (b) (Order is transitive).  The {tactic}`obtain` tactic will be useful here.
    Compare with Mathlib's {name}`Nat.le_trans`. -/
theorem Nat.ge_trans {a b c:Nat} (hab: a ≥ b) (hbc: b ≥ c) : a ≥ c := by
  obtain ⟨x,hx⟩ :=(Nat.le_iff b a).mp hab
  obtain ⟨y,hy⟩ :=(Nat.le_iff c b).mp hbc
  rw [hy,Nat.add_assoc] at hx
  rw [Nat.ge_iff_le,Nat.le_iff]
  exact ⟨y+x,hx⟩

theorem Nat.le_trans {a b c:Nat} (hab: a ≤ b) (hbc: b ≤ c) : a ≤ c := Nat.ge_trans hbc hab

/-- (c) (Order is anti-symmetric). Compare with Mathlib's {name}`Nat.le_antisymm`. -/
theorem Nat.ge_antisymm {a b:Nat} (hab: a ≥ b) (hba: b ≥ a) : a = b := by
  have h0(x y:Nat):x+y=x→y=0:=by
    revert x; apply induction
    . intro h
      rw [Nat.zero_add] at h
      exact h
    intro z ih hz
    rw [Nat.succ_add] at hz
    exact ih (Nat.succ_cancel hz)
  obtain ⟨x,hx⟩ :=(Nat.le_iff b a).mp hab
  obtain ⟨y,hy⟩ :=(Nat.le_iff a b).mp hba
  rw [hx,Nat.add_assoc] at hy
  have hxy:x+y=0:=h0 b (x+y) hy.symm
  have hx0y0:x=0∧y=0:=Nat.add_eq_zero x y hxy
  rcases hx0y0 with ⟨hx0,hy0⟩
  rw [hx0,Nat.add_zero] at hx
  exact hx

/-- (d) (Addition preserves order, ≥).  Compare with Mathlib's {name}`Nat.add_le_add_right`. -/
theorem Nat.add_ge_add_right (a b c:Nat) : a ≥ b ↔ a + c ≥ b + c := by
  constructor
  . intro h
    obtain ⟨x,hx⟩ :=(Nat.le_iff b a).mp h
    rw [
      hx,
      Nat.add_assoc,
      Nat.add_comm x c,
      ←Nat.add_assoc,
      Nat.ge_iff_le,
      Nat.le_iff
    ]
    exact ⟨x,rfl⟩
  . intro h
    obtain ⟨x,hx⟩ :=(Nat.le_iff (b+c) (a+c)).mp h
    rw [
      Nat.add_assoc,
      Nat.add_comm c x,
      ←Nat.add_assoc,
      Nat.add_comm a c,
      Nat.add_comm (b+x) c,
    ] at hx
    rw [Nat.ge_iff_le,Nat.le_iff]
    have:a=b+x:=Nat.add_left_cancel c a (b+x) hx
    exact ⟨x,this⟩

/-- (d) (Addition preserves order, ≥).  Compare with Mathlib's {name}`Nat.add_le_add_left`.  -/
theorem Nat.add_ge_add_left (a b c:Nat) : a ≥ b ↔ c + a ≥ c + b := by
  simp only [add_comm]
  exact add_ge_add_right _ _ _

/-- (d) (Addition preserves order, ≤).  Compare with Mathlib's {name}`Nat.add_le_add_right`.  -/
theorem Nat.add_le_add_right (a b c:Nat) : a ≤ b ↔ a + c ≤ b + c := add_ge_add_right _ _ _

/-- (d) (Addition preserves order, ≤).  Compare with Mathlib's {name}`Nat.add_le_add_left`.  -/
theorem Nat.add_le_add_left (a b c:Nat) : a ≤ b ↔ c + a ≤ c + b := add_ge_add_left _ _ _

/-- (e) a < b iff a++ ≤ b.  Compare with Mathlib's {name}`Nat.succ_le_iff`. -/
theorem Nat.lt_iff_succ_le (a b:Nat) : a < b ↔ a++ ≤ b := by
  constructor
  . intro h
    rw [
      Nat.succ_eq_add_one,
      Nat.le_iff,
    ]
    rw [Nat.lt_iff] at h
    obtain ⟨hba,hne⟩:=h
    obtain ⟨x,hbax⟩:=hba
    have hxnz:x≠0:=by
      by_contra hxez
      rw [
        hxez,
        Nat.add_zero
      ] at hbax
      exact hne hbax.symm
    have hpre(z:Nat)(hz:z.IsPos):∃y,y+1=z:=by
      revert z; apply induction
      . intro hz
        contradiction
      intro z ih hz
      exact ⟨z,(Nat.succ_eq_add_one z).symm⟩
    obtain ⟨y,hy⟩:=hpre x hxnz
    rw [
      hbax,
      hy.symm,
      Nat.add_comm y 1,
      ←Nat.add_assoc
    ]
    exact ⟨y,rfl⟩
  . intro h
    rw [
      Nat.succ_eq_add_one,
      Nat.le_iff
    ] at h
    obtain ⟨y,hy⟩:=h
    rw [
      Nat.add_assoc
    ] at hy
    have hab:a≤b:=by
      rw [
        Nat.le_iff
      ]
      exact ⟨(1+y),hy⟩
    have hne:a≠b:=by
      by_contra heq
      rw [
        ←Nat.add_zero b,
        heq,
      ] at hy
      have h0:1+y=0:=(Nat.add_left_cancel b 0 (1+y) hy).symm
      rw [
        Nat.add_comm,
        ←Nat.succ_eq_add_one
      ] at h0
      exact Nat.succ_ne y h0
    exact ⟨hab,hne⟩

/-- (f) a < b if and only if b = a + d for positive d. -/
theorem Nat.lt_iff_add_pos (a b:Nat) : a < b ↔ ∃ d:Nat, d.IsPos ∧ b = a + d := by
  constructor
  . intro h
    rw [Nat.lt_iff] at h
    obtain ⟨hba,hne⟩:=h
    obtain ⟨x,hbax⟩:=hba
    have hxnz:x≠0:=by
      by_contra hxez
      rw [
        hxez,
        Nat.add_zero
      ] at hbax
      exact hne hbax.symm
    exact ⟨x,hxnz,hbax⟩
  . intro h
    rw [Nat.lt_iff]
    obtain ⟨x,hx⟩ :=h
    obtain ⟨hxnz,hbax⟩ :=hx
    have hne:a≠b:=by
      by_contra heq
      rw [
        ←Nat.add_zero b,
        heq
      ] at hbax
      have x0:x=0:=(Nat.add_left_cancel b 0 x hbax).symm
      exact hxnz x0
    exact ⟨⟨x,hbax⟩,hne⟩

/-- If a < b then a ̸= b, -/
theorem Nat.ne_of_lt (a b:Nat) : a < b → a ≠ b := by
  intro h; exact h.2

/-- if a > b then a ̸= b. -/
theorem Nat.ne_of_gt (a b:Nat) : a > b → a ≠ b := by
  intro h; exact h.2.symm

/-- If a > b and a < b then contradiction -/
theorem Nat.not_lt_of_gt (a b:Nat) : a < b ∧ a > b → False := by
  intro h
  have := (ge_antisymm (le_of_lt h.1) (le_of_lt h.2)).symm
  have := ne_of_lt _ _ h.1
  contradiction

theorem Nat.not_lt_self {a: Nat} (h : a < a) : False := by
  apply not_lt_of_gt a a
  simp [h]

theorem Nat.lt_of_le_of_lt {a b c : Nat} (hab: a ≤ b) (hbc: b < c) : a < c := by
  rw [lt_iff_add_pos] at *
  choose d hd using hab
  choose e he1 he2 using hbc
  use d + e; split_ands
  . exact add_pos_right d he1
  . rw [he2, hd, add_assoc]

/-- This lemma was a {lit}`why?` statement from Proposition 2.2.13,
but is more broadly useful, so is extracted here. -/
theorem Nat.zero_le (a:Nat) : 0 ≤ a := by
  rw [
    Nat.le_iff,
    ←Nat.add_zero a,
    Nat.add_comm a 0,
  ]
  exact ⟨a,rfl⟩

/-- Proposition 2.2.13 (Trichotomy of order for natural numbers) / Exercise 2.2.4
    Compare with Mathlib's {name}`trichotomous`.  Parts of this theorem have been placed
    in the preceding Lean theorems. -/
theorem Nat.trichotomous (a b:Nat) : a < b ∨ a = b ∨ a > b := by
  -- This proof is written to follow the structure of the original text.
  revert a; apply induction
  . observe why : 0 ≤ b
    rw [le_iff_lt_or_eq] at why
    tauto
  intro a ih
  obtain case1 | case2 | case3 := ih
  . rw [lt_iff_succ_le] at case1
    rw [le_iff_lt_or_eq] at case1
    tauto
  . have why : a++ > b := by
      rw [case2]
      exact Nat.succ_gt_self b
    tauto
  have why : a++ > b := by
    have:a<a++:=(Nat.succ_gt_self a)
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt case3) this
  tauto

/--
  (Not from textbook) Establish the decidability of this order computably.  The portion of the proof
  involving decidability has been provided; the remaining sorries involve claims about the natural
  numbers.  One could also have established this result by the {tactic}`classical` tactic followed
  by {syntax tactic}`exact Classical.decRel _`, but this would make this definition (as well as some
  instances below) noncomputable.

  Compare with Mathlib's {name}`Nat.decLe`.
-/
def Nat.decLe : (a b : Nat) → Decidable (a ≤ b)
  | 0, b => by
    apply isTrue
    exact Nat.zero_le b
  | a++, b => by
    cases decLe a b with
    | isTrue h =>
      cases decEq a b with
      | isTrue h =>
        apply isFalse
        by_contra hc
        rw [h] at hc
        have hb:b<b++:=Nat.succ_gt_self b
        have:b++<b++:=Nat.lt_of_le_of_lt hc hb
        exact Nat.not_lt_self this
      | isFalse hne =>
        apply isTrue
        have:a<b:=(Nat.lt_iff a b).mpr ⟨h,hne⟩
        exact (Nat.lt_iff_succ_le a b).mp this
    | isFalse h =>
      apply isFalse
      by_contra hc
      have ha:a≤a++:=Nat.le_of_lt (Nat.succ_gt_self a)
      have:a≤b:=Nat.le_trans ha hc
      exact h this

instance Nat.decidableRel : DecidableRel (· ≤ · : Nat → Nat → Prop) := Nat.decLe

/-- (Not from textbook) {name}`Nat` has the structure of a linear ordering. This allows for tactics
such as {tactic}`order` and {tactic}`calc` to be applicable to the Chapter 2 natural numbers. -/
instance Nat.instLinearOrder : LinearOrder Nat where
  le_refl := ge_refl
  le_trans a b c hab hbc := ge_trans hbc hab
  lt_iff_le_not_ge a b := by
    constructor
    . intro h; refine ⟨ le_of_lt h, ?_ ⟩
      by_contra h'
      exact not_lt_self (lt_of_le_of_lt h' h)
    rintro ⟨ h1, h2 ⟩
    rw [lt_iff, ←le_iff]; refine ⟨ h1, ?_ ⟩
    by_contra h
    subst h
    contradiction
  le_antisymm a b hab hba := ge_antisymm hba hab
  le_total a b := by
    obtain h | rfl | h := trichotomous a b
    . left; exact le_of_lt h
    . simp [ge_refl]
    . right; exact le_of_lt h
  toDecidableLE := decidableRel

/-- This illustration of the {tactic}`order` tactic is not from the
    textbook. -/
example (a b c d:Nat) (hab: a ≤ b) (hbc: b ≤ c) (hcd: c ≤ d)
        (hda: d ≤ a) : a = c := by order

/-- An illustration of the {tactic}`calc` tactic with {kw (of := «term_≤_»)}`≤`/
    {kw (of :=«term_<_»)}`<`. -/
example (a b c d e:Nat) (hab: a ≤ b) (hbc: b < c) (hcd: c ≤ d)
        (hde: d ≤ e) : a + 0 < e := by
  calc
    a + 0 = a := by simp
        _ ≤ b := hab
        _ < c := hbc
        _ ≤ d := hcd
        _ ≤ e := hde

/-- (Not from textbook) {name}`Nat` has the structure of an ordered monoid. This allows for tactics
    such as {tactic}`gcongr` to be applicable to the Chapter 2 natural numbers. -/
instance Nat.isOrderedAddMonoid : IsOrderedAddMonoid Nat where
  add_le_add_left a b hab c := (Nat.add_le_add_right a b c).mp hab

/-- This illustration of the {tactic}`gcongr` tactic is not from the
    textbook. -/
example (a b c d e:Nat) (hab: a ≤ b) (hbc: b < c) (hde: d < e) :
  a + d ≤ c + e := by
  gcongr
  order

/-- Proposition 2.2.14 (Strong principle of induction) / Exercise 2.2.5
    Compare with Mathlib's {name}`Nat.strong_induction_on`.
-/
theorem Nat.strong_induction {m₀:Nat} {P: Nat → Prop}
  (hind: ∀ m, m ≥ m₀ → (∀ m', m₀ ≤ m' ∧ m' < m → P m') → P m) :
    ∀ m, m ≥ m₀ → P m := by
  have:∀m,m≥m₀→(∀m',m₀≤m'∧m'<m→P m'):=by
    intro m
    revert m; apply induction
    . intro hm₀ m' hm'
      obtain ⟨h0',h'0⟩:=hm'
      have:zero<zero:=Nat.lt_of_le_of_lt (Nat.zero_le m') h'0
      exact (Nat.not_lt_self this).elim
    intro n ih hn m' hm'
    obtain ⟨h0',h'n⟩:=hm'
    rw [
      Nat.lt_iff_succ_le,
      Nat.succ_eq_add_one,
      Nat.succ_eq_add_one,
      ←Nat.add_le_add_right,
      Nat.le_iff_lt_or_eq
    ] at h'n
    rcases h'n with hlt|heq
    . apply hind m' h0'
      intro l hl
      apply ih (Nat.le_trans h0' (Nat.le_of_lt hlt)) l
      exact ⟨hl.1,Nat.lt_of_le_of_lt (Nat.le_of_lt hl.2) hlt⟩
    apply hind m' h0'
    intro l hl
    rw [heq] at h0'
    apply ih h0' l
    rw [heq.symm]
    exact hl
  intro m hm
  exact hind m hm (this m hm)

/-- Exercise 2.2.6 (backwards induction)
    Compare with Mathlib's {name}`Nat.decreasingInduction`. -/
theorem Nat.backwards_induction {n:Nat} {P: Nat → Prop}
  (hind: ∀ m, P (m++) → P m) (hn: P n) :
    ∀ m, m ≤ n → P m := by
  have:(∀m≤n,P m)↔(∀k≤n,∃m,n=m+k∧P m):=by
    constructor
    . intro h k hk
      rw [
        Nat.le_iff
      ] at hk
      obtain ⟨m,hm⟩:=hk
      rw [
        Nat.add_comm
      ] at hm
      have:m≤n:=by
        rw [
          Nat.le_iff
        ]
        exact ⟨k,hm⟩
      use m
      exact ⟨hm,(h m this)⟩
    . intro h m hm
      rw [
        Nat.le_iff
      ] at hm
      obtain ⟨k,hk⟩:=hm
      have:k≤n:=by
        rw [
          Nat.le_iff,
          hk,
          Nat.add_comm
        ]
        exact ⟨m,rfl⟩
      obtain ⟨l,hl⟩:=h k this
      obtain ⟨hlk,hpl⟩:=hl
      have:l=m:=by
        rw [
          hk,
          Nat.add_comm,
          Nat.add_comm l k
        ] at hlk
        exact (Nat.add_left_cancel k m l hlk).symm
      rw [
        this
      ] at hpl
      exact hpl
  rw [this]
  intro k
  revert k; apply induction
  . intro h
    use n
    exact ⟨by rw [Nat.add_zero],hn⟩
  . intro k ih hk
    have:k≤n:=Nat.le_of_lt ((Nat.lt_iff_succ_le k n).mpr hk)
    obtain ⟨r,hr⟩:=ih this
    obtain ⟨hrk,hpr⟩:=hr
    have hrpos:r≠0:=by
      by_contra h
      rw [
        h,
        Nat.zero_add
      ] at hrk
      have:k<n:=(Nat.lt_iff_succ_le k n).mpr hk
      rw [
        hrk
      ] at this
      exact Nat.not_lt_self this
    obtain ⟨l,hl,_⟩:=Nat.uniq_succ_eq r hrpos
    rw [
      hl.symm,
      Nat.succ_add,
      ←Nat.add_succ
    ] at hrk
    rw [
      hl.symm
    ] at hpr
    exact ⟨l,⟨hrk,hind l hpr⟩⟩

/-- Exercise 2.2.7 (induction from a starting point)
    Compare with Mathlib's {name}`Nat.le_induction`. -/
theorem Nat.induction_from {n:Nat} {P: Nat → Prop} (hind: ∀ m, P m → P (m++)) :
    P n → ∀ m, m ≥ n → P m := by
  intro hn
  have:(∀m≥n,P m)↔(∀k,P (n+k)):=by
    constructor
    . intro h k
      apply h (n+k)
      rw [
        Nat.ge_iff_le,
        Nat.le_iff
      ]
      exact ⟨k,rfl⟩
    . intro h m hm
      rw [
        Nat.ge_iff_le,
        Nat.le_iff
      ] at hm
      obtain ⟨k,hk⟩:=hm
      rw [hk]
      exact h k
  rw [this]
  intro k
  revert k; apply induction
  . rw [Nat.add_zero]
    exact hn
  intro k hk
  rw [
    Nat.add_succ
  ]
  exact hind (n+k) hk

/-- a<b===c+a<c+b -/
theorem Nat.add_lt_add_left(a b c:Nat):a<b↔c+a<c+b:=by
  constructor
  . intro hab
    have hle:c+a≤c+b:=(Nat.add_le_add_left a b c).mp (Nat.le_of_lt hab)
    have hne:c+a≠c+b:=by
      by_contra h
      have:a=b:=Nat.add_left_cancel c a b h
      have:a≠b:=Nat.ne_of_lt a b hab
      contradiction
    exact ⟨hle,hne⟩
  . intro hab
    have hle:a≤b:=(Nat.add_le_add_left a b c).mpr (Nat.le_of_lt hab)
    have hne:a≠b:=by
      by_contra h
      rw [
        h
      ] at hab
      exact Nat.not_lt_self hab
    exact ⟨hle,hne⟩

end Chapter2
