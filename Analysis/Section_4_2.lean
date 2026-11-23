import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 4.2

This file is a translation of Section 4.2 of Analysis I to Lean 4.
All numbering refers to the original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of the "Section 4.2" rationals, `Section_4_2.Rat`, as formal quotients `a // b` of
  integers `a b:ℤ`, up to equivalence.  (This is a quotient of a scaffolding type
  `Section_4_2.PreRat`, which consists of formal quotients without any equivalence imposed.)

- Field operations and order on these rationals, as well as an embedding of {lean}`ℕ` and {lean}`ℤ`.

- Equivalence with the Mathlib rationals {name}`_root_.Rat` (or {lean}`ℚ`), which we will use going forward.

Note: here (and in the sequel) we use Mathlib's natural numbers {lean}`ℕ` and integers {lean}`ℤ` rather than
the Chapter 2 natural numbers and Section 4.1 integers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Section_4_2

structure PreRat where
  numerator : ℤ
  denominator : ℤ
  nonzero : denominator ≠ 0

/-- Exercise 4.2.1 -/
instance PreRat.instSetoid : Setoid PreRat where
  r a b := a.numerator * b.denominator = b.numerator * a.denominator
  iseqv := {
    refl := by
      intro x
      rfl
    symm := by
      intro x y h
      exact h.symm
    trans := by
      intro x y z hxy hyz
      have:=congrArg (fun x:ℤ↦z.denominator*x) hxy
      simp only at this
      symm at this
      rw [←mul_assoc,mul_comm z.denominator,hyz,←mul_assoc,mul_assoc,mul_comm y.denominator,←mul_assoc] at this
      symm at this
      rw [mul_comm z.denominator] at this
      have hy:=y.nonzero
      exact mul_right_cancel₀ hy this
    }

@[simp]
theorem PreRat.eq (a b c d:ℤ) (hb: b ≠ 0) (hd: d ≠ 0) :
    (⟨ a,b,hb ⟩: PreRat) ≈ ⟨ c,d,hd ⟩ ↔ a * d = c * b := by rfl

abbrev Rat := Quotient PreRat.instSetoid

/-- We give division a "junk" value of 0//1 if the denominator is zero -/
abbrev Rat.formalDiv (a b:ℤ) : Rat :=
  Quotient.mk PreRat.instSetoid (if h:b ≠ 0 then ⟨ a,b,h ⟩ else ⟨ 0, 1, by decide ⟩)

infix:100 " // " => Rat.formalDiv

/-- Definition 4.2.1 (Rationals, equality) -/
theorem Rat.eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0): a // b = c // d ↔ a * d = c * b := by
  simp [formalDiv, hb, hd, Quotient.eq, PreRat.instSetoid]

/-- Definition 4.2.1 (Rationals, existence of a representation) -/
theorem Rat.eq_diff (n:Rat) : ∃ a b, b ≠ 0 ∧ n = a // b := by
  apply Quotient.ind _ n; intro ⟨ a, b, h ⟩
  refine ⟨ a, b, h, ?_ ⟩
  simp [formalDiv, h]

/--
  Decidability of equality. Hint: modify the proof of {lean}`DecidableEq Int` from the previous
  section. However, because formal division handles the case of zero denominator separately, it
  may be more convenient to avoid that operation and work directly with the {name}`Quotient` API.

-/
instance Rat.decidableEq : DecidableEq Rat := by
  intro x y
  refine Quotient.recOnSubsingleton x ?_
  intro x
  refine Quotient.recOnSubsingleton y ?_
  intro y
  by_cases h:x.numerator*y.denominator=y.numerator*x.denominator
  . apply isTrue
    exact Quotient.sound h
  apply isFalse
  by_contra
  have:=Quotient.exact this
  tauto

/-- Lemma 4.2.3 (Addition well-defined) -/
instance Rat.add_inst : Add Rat where
  add := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*d+b*c) // (b*d)) (by
    intro ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ⟨ a', b', h1' ⟩ ⟨ c', d', h2' ⟩ h3 h4
    simp_all [Quotient.eq]
    linear_combination d * d' * h3 + b * b' * h4
  )

/-- Definition 4.2.2 (Addition of rationals) -/
theorem Rat.add_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) + (c // d) = (a*d + b*c) // (b*d) := by
  convert Quotient.lift₂_mk _ _ _ _ <;> simp [hb, hd]

/-- Lemma 4.2.3 (Multiplication well-defined) -/
instance Rat.mul_inst : Mul Rat where
  mul := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*c) // (b*d)) (by
  intro p q r s hpr hqs
  simp
  have hpr:=hpr.symm
  have hqs:=hqs.symm
  apply (eq (p.numerator*q.numerator) (r.numerator*s.numerator) (
    mul_ne_zero p.nonzero q.nonzero
  ) (
    mul_ne_zero r.nonzero s.nonzero
  )).mpr
  rw [←mul_assoc,mul_comm p.numerator,mul_assoc q.numerator,hpr.symm,]
  ring_nf
  rw [mul_assoc (r.numerator*p.denominator),hqs]
  ring
  )

/-- Definition 4.2.2 (Multiplication of rationals) -/
theorem Rat.mul_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) * (c // d) = (a*c) // (b*d) := by
  convert Quotient.lift₂_mk _ _ _ _ <;> simp [hb, hd]

/-- Lemma 4.2.3 (Negation well-defined) -/
instance Rat.neg_inst : Neg Rat where
  neg := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ (-a) // b) (by
    intro a b h
    simp
    have:=h.symm
    apply (eq (-a.numerator) (-b.numerator) (a.nonzero) (b.nonzero)).mpr
    ring_nf
    rw [this]
  )

/-- Definition 4.2.2 (Negation of rationals) -/
theorem Rat.neg_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : - (a // b) = (-a) // b := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

/-- Embedding the integers in the rationals -/
instance Rat.instIntCast : IntCast Rat where
  intCast a := a // 1

instance Rat.instNatCast : NatCast Rat where
  natCast n := (n:ℤ) // 1

instance Rat.instOfNat {n:ℕ} : OfNat Rat n where
  ofNat := (n:ℤ) // 1

theorem Rat.coe_Int_eq (a:ℤ) : (a:Rat) = a // 1 := rfl

theorem Rat.coe_Nat_eq (n:ℕ) : (n:Rat) = n // 1 := rfl

theorem Rat.of_Nat_eq (n:ℕ) : (ofNat(n):Rat) = (ofNat(n):Nat) // 1 := rfl

/-- natCast distributes over successor -/
theorem Rat.natCast_succ (n: ℕ) : ((n + 1: ℕ): Rat) = (n: Rat) + 1 := by
  change ?_=(n:Rat)+((1:ℕ):Rat)
  simp [coe_Nat_eq,]
  have:=add_eq (n:ℤ) 1 (b:=1) (d:=1) (by simp) (by simp)
  rw [this]
  simp

/-- intCast distributes over addition -/
lemma Rat.intCast_add (a b:ℤ) : (a:Rat) + (b:Rat) = (a+b:ℤ) := by
  simp [coe_Int_eq]
  have:=add_eq a b (b:=1) (d:=1) (by simp) (by simp)
  rw [this]
  simp

/-- intCast distributes over multiplication -/
lemma Rat.intCast_mul (a b:ℤ) : (a:Rat) * (b:Rat) = (a*b:ℤ) := by
  simp [coe_Int_eq]
  have:=mul_eq a b (b:=1) (d:=1) (by simp) (by simp)
  rw [this]
  simp

/-- intCast commutes with negation -/
lemma Rat.intCast_neg (a:ℤ) : - (a:Rat) = (-a:ℤ) := rfl

theorem Rat.coe_Int_inj : Function.Injective (fun n:ℤ ↦ (n:Rat)) := by
  intro a b h
  simp [coe_Int_eq,eq] at h
  exact h

/--
  Whereas the book leaves the inverse of 0 undefined, it is more convenient in Lean to assign a
  "junk" value to this inverse; we arbitrarily choose this junk value to be 0.
-/
instance Rat.instInv : Inv Rat where
  inv := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ b // a) (by
    intro a b h
    have h:=h.symm
    by_cases ha:a.numerator=0
    . have:b.numerator=0:=by
        rw [ha] at h
        have:=a.nonzero
        simp [this] at h
        exact h
      simp [ha,this,formalDiv]
    simp
    rw [eq]
    . rw [mul_comm,mul_comm b.denominator]
      exact h
    . exact ha
    . by_contra
      simp [this,ha] at h
      exact b.nonzero h
    -- hint: split into the `a=0` and `a≠0` cases
)

lemma Rat.inv_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a // b)⁻¹ = b // a := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

@[simp]
theorem Rat.inv_zero : (0:Rat)⁻¹ = 0 := rfl

/-- Proposition 4.2.4 (laws of algebra, additive group) / Exercise 4.2.3 -/
instance Rat.addGroup_inst : AddGroup Rat :=
AddGroup.ofLeftAxioms (by
  -- this proof is written to follow the structure of the original text.
  intro x y z
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
  obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
  have hbd : b*d ≠ 0 := Int.mul_ne_zero hb hd     -- can also use `observe hbd : b*d ≠ 0` here
  have hdf : d*f ≠ 0 := Int.mul_ne_zero hd hf     -- can also use `observe hdf : d*f ≠ 0` here
  have hbdf : b*d*f ≠ 0 := Int.mul_ne_zero hbd hf -- can also use `observe hbdf : b*d*f ≠ 0` here
  rw [add_eq _ _ hb hd, add_eq _ _ hbd hf, add_eq _ _ hd hf,
      add_eq _ _ hb hdf, ←mul_assoc b, eq _ _ hbdf hbdf]
  ring
)
 (by
  intro a
  change ((0:ℤ):Rat)+a=a
  refine Quotient.recOnSubsingleton a ?_
  intro a
  apply Quotient.sound
  simp [a.nonzero]
 ) (by
  intro a
  refine Quotient.recOnSubsingleton a ?_
  intro a
  have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
    apply Quotient.sound
    simp [a.nonzero]
  rw [this,neg_eq a.numerator a.nonzero,add_eq (-a.numerator) a.numerator a.nonzero a.nonzero]
  change ?_=((0:ℤ):Rat)
  rw [coe_Int_eq,eq _ _ (by
    by_contra
    simp at this
    exact a.nonzero this
  ) (by simp)]
  ring
  )

/-- Proposition 4.2.4 (laws of algebra, additive commutative group) / Exercise 4.2.3 -/
instance Rat.instAddCommGroup : AddCommGroup Rat where
  add_comm := by
    intro a b
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this,add_eq _ _ a.nonzero b.nonzero]
    symm
    rw [add_eq _ _ b.nonzero a.nonzero,eq _ _ (by
      by_contra
      simp [b.nonzero,a.nonzero] at this
    ) (by
      by_contra
      simp [b.nonzero,a.nonzero] at this
    )]
    ring

/-- Proposition 4.2.4 (laws of algebra, commutative monoid) / Exercise 4.2.3 -/
instance Rat.instCommMonoid : CommMonoid Rat where
  mul_comm := by
    intro a b
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this,mul_eq _ _ a.nonzero b.nonzero]
    symm
    rw [mul_eq _ _ b.nonzero a.nonzero,eq _ _ (by
      by_contra
      simp [b.nonzero,a.nonzero] at this
    ) (by
      by_contra
      simp [b.nonzero,a.nonzero] at this
    )]
    ring
  mul_assoc := by
    intro a b c
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    refine Quotient.recOnSubsingleton c ?_
    intro c
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid c=c.numerator//c.denominator:=by
      apply Quotient.sound
      simp [c.nonzero]
    rw [this,mul_eq _ _ a.nonzero b.nonzero,mul_eq _ _ (by
      exact mul_ne_zero a.nonzero b.nonzero
    ) c.nonzero,mul_eq _ _ b.nonzero c.nonzero,mul_eq _ _ a.nonzero (by
      exact mul_ne_zero b.nonzero c.nonzero
    ),eq _ _ (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    ) (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    )]
    ring
  one_mul := by
    intro a
    change ((1:ℤ):Rat)*a=a
    refine Quotient.recOnSubsingleton a ?_
    intro a
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this,coe_Int_eq,mul_eq _ _ (by simp) a.nonzero]
    simp
  mul_one := by
    intro a
    change a*((1:ℤ):Rat)=a
    refine Quotient.recOnSubsingleton a ?_
    intro a
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this,coe_Int_eq,mul_eq _ _ a.nonzero (by simp)]
    simp

/-- Proposition 4.2.4 (laws of algebra, commutative ring) / Exercise 4.2.3 -/
instance Rat.instCommRing : CommRing Rat where
  left_distrib := by
    intro a b c
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    refine Quotient.recOnSubsingleton c ?_
    intro c
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid c=c.numerator//c.denominator:=by
      apply Quotient.sound
      simp [c.nonzero]
    rw [this,add_eq _ _ b.nonzero c.nonzero,mul_eq _ _ a.nonzero (by
      exact mul_ne_zero b.nonzero c.nonzero
    ),mul_eq _ _ a.nonzero b.nonzero,mul_eq _ _ a.nonzero c.nonzero,add_eq _ _ (by
      exact mul_ne_zero a.nonzero b.nonzero
    ) (by
      exact mul_ne_zero a.nonzero c.nonzero
    ),eq _ _ (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    ) (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    )]
    ring
  right_distrib := by
    intro a b c
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    refine Quotient.recOnSubsingleton c ?_
    intro c
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid c=c.numerator//c.denominator:=by
      apply Quotient.sound
      simp [c.nonzero]
    rw [this,add_eq _ _ a.nonzero b.nonzero,mul_eq _ _ a.nonzero c.nonzero
    ,mul_eq _ _ (by
      exact mul_ne_zero a.nonzero b.nonzero
    ) c.nonzero,mul_eq _ _ b.nonzero c.nonzero,add_eq _ _ (by
      exact mul_ne_zero a.nonzero c.nonzero
    ) (by
      exact mul_ne_zero b.nonzero c.nonzero
    ),eq _ _ (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    ) (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    )]
    ring
  zero_mul := by
    intro a
    change ((0:ℤ):Rat)*a=((0:ℤ):Rat)
    refine Quotient.recOnSubsingleton a ?_
    intro a
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this,coe_Int_eq,mul_eq _ _ (by simp) a.nonzero,eq _ _ (by simp [a.nonzero]) (by simp)]
    ring
  mul_zero := by
    intro a
    change a*((0:ℤ):Rat)=((0:ℤ):Rat)
    refine Quotient.recOnSubsingleton a ?_
    intro a
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this,coe_Int_eq,mul_eq _ _ a.nonzero (by simp),eq _ _ (by simp [a.nonzero]) (by simp)]
    ring
  mul_assoc := by
    intro a b c
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    refine Quotient.recOnSubsingleton c ?_
    intro c
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator:=by
      apply Quotient.sound
      simp [b.nonzero]
    rw [this]
    have:Quotient.mk PreRat.instSetoid c=c.numerator//c.denominator:=by
      apply Quotient.sound
      simp [c.nonzero]
    rw [this,mul_eq _ _ a.nonzero b.nonzero,mul_eq _ _ (by
      exact mul_ne_zero a.nonzero b.nonzero
    ) c.nonzero,mul_eq _ _ b.nonzero c.nonzero,mul_eq _ _ a.nonzero (by
      exact mul_ne_zero b.nonzero c.nonzero
    ),eq _ _ (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    ) (by
      by_contra
      simp [a.nonzero,b.nonzero,c.nonzero] at this
    )]
    ring
  -- Usually CommRing will generate a natCast instance and a proof for this.
  -- However, we are using a custom natCast for which `natCast_succ` cannot
  -- be proven automatically by `rfl`. Luckily we have proven it already.
  natCast_succ := natCast_succ

instance Rat.instRatCast : RatCast Rat where
  ratCast q := q.num // q.den

theorem Rat.ratCast_inj : Function.Injective (fun n:ℚ ↦ (n:Rat)) := by
  intro a b h
  simp at h
  change a.num//a.den=b.num//b.den at h
  rw [eq _ _ (by simp) (by simp)] at h
  rw [Rat.eq_iff_mul_eq_mul]
  exact h

theorem Rat.coe_Rat_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a/b:ℚ) = a // b := by
  set q := (a/b:ℚ)
  set num :ℤ := q.num
  set den :ℤ := (q.den:ℤ)
  have hden : den ≠ 0 := by simp [den, q.den_nz]
  change num // den = a // b
  rw [eq _ _ hden hb]
  qify
  have hq : num / den = q := Rat.num_div_den q
  rwa [div_eq_div_iff] at hq <;> simp [hden, hb]

/-- Default definition of division -/
instance Rat.instDivInvMonoid : DivInvMonoid Rat where

theorem Rat.div_eq (q r:Rat) : q/r = q * r⁻¹ := by rfl

/-- Proposition 4.2.4 (laws of algebra, field) / Exercise 4.2.3 -/
instance Rat.instField : Field Rat where
  exists_pair_ne := by
    use 0//1
    use 1//1
    intro h
    rw [eq _ _ (by simp) (by simp)] at h
    simp at h
  mul_inv_cancel := by
    intro a
    refine Quotient.recOnSubsingleton a ?_
    intro a ha
    have:Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator:=by
      apply Quotient.sound
      simp [a.nonzero]
    rw [this] at ha
    have ha:a.numerator≠0:=by
      by_contra
      apply ha
      rw [this]
      change 0//a.denominator=0//1
      rw [eq _ _ a.nonzero (by simp)]
      ring
    rw [this,inv_eq _ a.nonzero,mul_eq _ _ a.nonzero ha]
    change ?_=1//1
    rw [eq _ _ (by exact mul_ne_zero a.nonzero ha) (by simp)]
    ring
  inv_zero := rfl
  ratCast_def := by
    intro q
    set num := q.num
    set den := q.den
    have hden : (den:ℤ) ≠ 0 := by simp [den, q.den_nz]
    rw [← Rat.num_div_den q]
    convert coe_Rat_eq _ hden
    rw [coe_Int_eq, coe_Nat_eq, div_eq, inv_eq, mul_eq, eq] <;> simp [num, den, q.den_nz]
  qsmul := _
  nnqsmul := _

example : (3//4) / (5//6) = 9 // 10 := by
  rw [Rat.div_eq,Rat.inv_eq _ (by simp),Rat.mul_eq _ _ (by simp) (by simp),Rat.eq _ _ (by simp) (by simp)]
  simp

/-- Definition of subtraction (rationals). -/
theorem Rat.sub_eq (a b:Rat) : a - b = a + (-b) := by rfl

def Rat.coe_int_hom : ℤ →+* Rat where
  toFun n := (n:Rat)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    intro x y
    simp only [coe_Int_eq]
    rw [add_eq _ _ (by simp) (by simp),eq _ _ (by simp) (by simp)]
    ring
  map_mul' := by
    intro x y
    simp only [coe_Int_eq]
    rw [mul_eq _ _ (by simp) (by simp),eq _ _ (by simp) (by simp)]
    ring

/-- Definition 4.2.6 (positivity) -/
def Rat.isPos (q:Rat) : Prop := ∃ a b:ℤ, a > 0 ∧ b > 0 ∧ q = a/b

/-- Definition 4.2.6 (negativity) -/
def Rat.isNeg (q:Rat) : Prop := ∃ r:Rat, r.isPos ∧ q = -r

/-- Lemma 4.2.7 (trichotomy of rationals, trichotomy) / Exercise 4.2.4 -/
theorem Rat.trichotomous (x:Rat) : x = 0 ∨ x.isPos ∨ x.isNeg := by
  refine Quotient.recOnSubsingleton x ?_
  intro x
  have:Quotient.mk PreRat.instSetoid x=x.numerator//x.denominator:=by
    apply Quotient.sound
    simp [x.nonzero]
  rw [this]
  by_cases h0:x.numerator=0
  . left
    change ?_=0//1
    rw [h0,eq _ _ x.nonzero (by simp)]
    ring
  right
  by_cases h:x.numerator*x.denominator>0
  . left
    have:=mul_pos_iff.mp h
    rcases this with h|h
    . refine ⟨x.numerator,x.denominator,h.1,h.2,?_⟩
      simp only [coe_Int_eq]
      rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) x.nonzero,eq _ _ (x.nonzero) (by simp [x.nonzero])]
      ring
    refine ⟨-x.numerator,-x.denominator,(neg_pos.mpr h.1),(neg_pos.mpr h.2),?_⟩
    simp only [coe_Int_eq]
    rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) (by simp [x.nonzero]),eq _ _ (x.nonzero) (by simp [x.nonzero])]
    ring
  right
  have:=mul_ne_zero h0 x.nonzero
  have h:x.numerator*x.denominator<0:=by omega
  have:=mul_neg_iff.mp h
  rcases this with h|h
  . have:(x.numerator//(-x.denominator)).isPos:=by
      refine ⟨x.numerator,-x.denominator,h.1,(neg_pos.mpr h.2),?_⟩
      simp only [coe_Int_eq]
      rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) (by simp [x.nonzero]),eq _ _ (by simp [x.nonzero]) (by simp [x.nonzero])]
      ring
    refine ⟨(x.numerator//(-x.denominator)),this,?_⟩
    rw [neg_eq _ (by simp [x.nonzero]),eq _ _ x.nonzero (by simp [x.nonzero])]
    ring
  have:((-x.numerator)//(x.denominator)).isPos:=by
    refine ⟨-x.numerator,x.denominator,(neg_pos.mpr h.1),(h.2),?_⟩
    simp only [coe_Int_eq]
    rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) (by simp [x.nonzero]),eq _ _ (by simp [x.nonzero]) (by simp [x.nonzero])]
    ring
  refine ⟨((-x.numerator)//(x.denominator)),this,?_⟩
  rw [neg_eq _ (by simp [x.nonzero]),eq _ _ x.nonzero (by simp [x.nonzero])]
  ring

/-- Lemma 4.2.7 (trichotomy of rationals, zero vs positive) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_pos (x:Rat) : ¬(x = 0 ∧ x.isPos) := by
  intro h
  choose a b hx using h.2
  rw [h.1] at hx
  have:=hx.2.2
  change 0//1=?_ at this
  simp only [coe_Int_eq] at this
  rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) (by omega),eq _ _ (by simp) (by omega)] at this
  simp at this
  omega

/-- Lemma 4.2.7 (trichotomy of rationals, zero vs negative) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_neg (x:Rat) : ¬(x = 0 ∧ x.isNeg) := by
  intro h
  choose r hr hxr using h.2
  choose a b hx using hr
  have:r=0:=by rw [h.1] at hxr; exact neg_eq_zero.mp hxr.symm
  rw [this] at hx
  have:=hx.2.2
  change 0//1=?_ at this
  simp only [coe_Int_eq] at this
  rw [div_eq _ _,inv_eq _ (by simp),mul_eq _ _ (by simp) (by omega),eq _ _ (by simp) (by omega)] at this
  simp at this
  omega

/-- Lemma 4.2.7 (trichotomy of rationals, positive vs negative) / Exercise 4.2.4 -/
theorem Rat.not_pos_and_neg (x:Rat) : ¬(x.isPos ∧ x.isNeg) := by
  intro h
  choose a b hx using h.1
  choose r hr hxr using h.2
  choose c d hr using hr
  rw [hx.2.2,hr.2.2] at hxr
  simp only [coe_Int_eq,div_eq,] at hxr
  rw [inv_eq _ (by simp),inv_eq _ (by simp),mul_eq _ _ (by simp) (by omega),mul_eq _ _ (by simp) (by omega),
    neg_eq _ (by omega),eq _ _ (by omega) (by omega)] at hxr
  simp at hxr
  have:=mul_pos hx.1 hr.2.1
  have:=mul_pos hr.1 hx.2.1
  omega

/-- Definition 4.2.8 (Ordering of the rationals, strict) -/
instance Rat.instLT : LT Rat where
  lt x y := (x-y).isNeg

/-- Definition 4.2.8 (Ordering of the rationals, non-strict) -/
instance Rat.instLE : LE Rat where
  le x y := (x < y) ∨ (x = y)

theorem Rat.lt_iff (x y:Rat) : x < y ↔ (x-y).isNeg := by rfl
theorem Rat.le_iff (x y:Rat) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl

lemma Rat.pos_neg_antisymm (x:Rat):x.isPos↔(-x).isNeg:=by
  constructor
  . intro h
    use x
  intro h
  choose r hr h using h
  simp at h
  rw [h]
  simp [hr]

theorem Rat.gt_iff (x y:Rat) : x > y ↔ (x-y).isPos := by
  rw [gt_iff_lt,pos_neg_antisymm]
  simp
  exact lt_iff _ _
theorem Rat.ge_iff (x y:Rat) : x ≥ y ↔ (x > y) ∨ (x = y) := by
  rw [ge_iff_le]
  have:(x>y)∨(x=y)↔(y<x)∨(y=x):=by rw [gt_iff_lt,eq_comm]
  rw [this]
  exact le_iff _ _

/-- Proposition 4.2.9(a) (order trichotomy, trichotomy) / Exercise 4.2.5 -/
theorem Rat.trichotomous' (x y:Rat) : x > y ∨ x < y ∨ x = y := by
  rw [gt_iff,lt_iff,]
  have:=trichotomous (x-y)
  rcases this with h|h
  . have:=sub_eq_zero.mp h
    tauto
  tauto

/-- Proposition 4.2.9(a) (order trichotomy, greater vs less) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_lt (x y:Rat) : ¬ (x > y ∧ x < y):= by
  intro h
  rw [gt_iff,lt_iff] at h
  exact not_pos_and_neg (x-y) h

/-- Proposition 4.2.9(a) (order trichotomy, greater vs equal) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_eq (x y:Rat) : ¬ (x > y ∧ x = y):= by
  intro h
  rw [gt_iff] at h
  have:=not_zero_and_pos (x-y)
  apply this
  refine ⟨?_,h.1⟩
  exact sub_eq_zero.mpr h.2

/-- Proposition 4.2.9(a) (order trichotomy, less vs equal) / Exercise 4.2.5 -/
theorem Rat.not_lt_and_eq (x y:Rat) : ¬ (x < y ∧ x = y):= by
  intro h
  rw [lt_iff] at h
  have:=not_zero_and_neg (x-y)
  apply this
  refine ⟨?_,h.1⟩
  exact sub_eq_zero.mpr h.2

/-- Proposition 4.2.9(b) (order is anti-symmetric) / Exercise 4.2.5 -/
theorem Rat.antisymm (x y:Rat) : x < y ↔ y > x := by
  rw [lt_iff,gt_iff,pos_neg_antisymm]
  simp

lemma Rat.Int_div_eq (a:ℤ) {b:ℤ} (hb:b≠0):(a:Rat)/(b:Rat)=a//b:=by
  simp only [coe_Int_eq]
  rw [div_eq,inv_eq _ (by simp),mul_eq _ _ (by simp) hb,eq _ _ (by simp [hb]) hb]
  ring

/-- Proposition 4.2.9(c) (order is transitive) / Exercise 4.2.5 -/
theorem Rat.lt_trans {x y z:Rat} (hxy: x < y) (hyz: y < z) : x < z := by
  have hyx:y>x:=hxy
  have hzy:z>y:=hyz
  rw [gt_iff] at hyx hzy
  choose a b hab using hyx
  choose c d hcd using hzy
  rw [Int_div_eq] at hab hcd
  have:z>x:=by
    rw [gt_iff]
    refine ⟨a*d+b*c,b*d,by
      exact add_pos (mul_pos hab.1 hcd.2.1) (mul_pos hab.2.1 hcd.1)
    ,by
      exact mul_pos hab.2.1 hcd.2.1
    ,?_⟩
    rw [Int_div_eq,←sub_add_sub_cancel z y x,hcd.2.2,hab.2.2,add_eq _ _ (by omega) (by omega)]
    ring_nf
    exact mul_ne_zero (by omega) (by omega)
  exact this
  omega
  omega

/-- Proposition 4.2.9(d) (addition preserves order) / Exercise 4.2.5 -/
theorem Rat.add_lt_add_right {x y:Rat} (z:Rat) (hxy: x < y) : x + z < y + z := by
  have hxy:y>x:=hxy
  rw [gt_iff] at hxy
  choose a b hab using hxy
  have:y+z>x+z:=by
    rw [gt_iff]
    refine ⟨a,b,hab.1,hab.2.1,?_⟩
    simp [hab.2.2]
  exact this

/-- Proposition 4.2.9(e) (positive multiplication preserves order) / Exercise 4.2.5 -/
theorem Rat.mul_lt_mul_right {x y z:Rat} (hxy: x < y) (hz: z.isPos) : x * z < y * z := by
  have hxy:y>x:=hxy
  rw [gt_iff] at hxy
  choose a b hab using hxy
  choose c d hcd using hz
  have hb:b≠0:=by omega
  have hd:d≠0:=by omega
  rw [Int_div_eq] at hab hcd
  have:y*z>x*z:=by
    rw [gt_iff]
    refine ⟨a*c,b*d,mul_pos hab.1 hcd.1,mul_pos hab.2.1 hcd.2.1,?_⟩
    rw [Int_div_eq _ (mul_ne_zero hb hd),←mul_sub_right_distrib,hab.2.2,hcd.2.2,
      mul_eq _ _ hb hd]
  exact this
  exact hd
  exact hb

/-- (Not from textbook) Establish the decidability of this order. -/
instance Rat.decidableRel : DecidableRel (· ≤ · : Rat → Rat → Prop) := by
  intro n m
  have : ∀ (n:PreRat) (m: PreRat),
      Decidable (Quotient.mk PreRat.instSetoid n ≤ Quotient.mk PreRat.instSetoid m) := by
    intro ⟨ a,b,hb ⟩ ⟨ c,d,hd ⟩
    -- at this point, the goal is morally `Decidable(a//b ≤ c//d)`, but there are technical
    -- issues due to the junk value of formal division when the denominator vanishes.
    -- It may be more convenient to avoid formal division and work directly with `Quotient.mk`.
    cases (0:ℤ).decLe (b*d) with
      | isTrue hbd =>
        have hbd:0<b*d:=by
          rw [le_iff_eq_or_lt] at hbd
          have:=mul_ne_zero hb hd
          simp [this.symm] at hbd
          exact hbd
        cases (a * d).decLe (b * c) with
          | isTrue h =>
            apply isTrue
            rw [le_iff]
            rw [le_iff_eq_or_lt] at h
            rcases h with h|h
            . right
              rw [mul_comm b] at h
              apply Quotient.sound
              simp [h]
            left
            change _>_
            rw [gt_iff]
            refine ⟨b*c-a*d,b*d,by simp [h],hbd,?_⟩
            rw [Int_div_eq _ (by omega)]
            have:Quotient.mk PreRat.instSetoid ⟨c,d,hd⟩=c//d:=by
              apply Quotient.sound
              simp [hd]
            rw [this]
            have:Quotient.mk PreRat.instSetoid ⟨a,b,hb⟩=a//b:=by
              apply Quotient.sound
              simp [hb]
            rw [this,sub_eq,neg_eq _ hb,add_eq _ _ hd hb,mul_comm,mul_comm d,mul_comm d,sub_eq_add_neg,neg_mul]
          | isFalse h =>
            apply isFalse
            simp at h
            intro hle
            have:Quotient.mk PreRat.instSetoid ⟨c,d,hd⟩=c//d:=by
              apply Quotient.sound
              simp [hd]
            rw [this] at hle
            have:Quotient.mk PreRat.instSetoid ⟨a,b,hb⟩=a//b:=by
              apply Quotient.sound
              simp [hb]
            rw [this,le_iff] at hle
            have:a//b>c//d:=by
              rw [gt_iff]
              refine ⟨a*d-b*c,b*d,by simp [h],hbd,?_⟩
              rw [Int_div_eq _ (by omega)]
              rw [sub_eq,neg_eq _ hd,add_eq _ _ hb hd,mul_comm,mul_comm d,sub_eq_add_neg,mul_neg]
            rcases hle with h|h
            . exact not_gt_and_lt _ _ ⟨this,h⟩
            exact not_gt_and_eq _ _ ⟨this,h⟩
      | isFalse hbd =>
        simp at hbd
        cases (b * c).decLe (a * d) with
          | isTrue h =>
            apply isTrue
            rw [le_iff]
            rw [le_iff_lt_or_eq] at h
            rcases h with h|h
            . left
              change _>_
              rw [gt_iff]
              refine ⟨a*d-b*c,-(b*d),by simp [h],by simp [hbd],?_⟩
              rw [Int_div_eq _ (by omega)]
              have:Quotient.mk PreRat.instSetoid ⟨c,d,hd⟩=c//d:=by
                apply Quotient.sound
                simp [hd]
              rw [this]
              have:Quotient.mk PreRat.instSetoid ⟨a,b,hb⟩=a//b:=by
                apply Quotient.sound
                simp [hb]
              rw [this,sub_eq,neg_eq _ hb,add_eq _ _ hd hb,mul_comm,mul_comm d,mul_comm d,sub_eq_add_neg,neg_mul]
              rw [eq _ _ (by omega) (by omega)]
              ring
            right
            apply Quotient.sound
            rw [mul_comm] at h
            symm at h
            simp [h]
          | isFalse h =>
            apply isFalse
            simp at h
            intro hle
            have:Quotient.mk PreRat.instSetoid ⟨c,d,hd⟩=c//d:=by
              apply Quotient.sound
              simp [hd]
            rw [this] at hle
            have:Quotient.mk PreRat.instSetoid ⟨a,b,hb⟩=a//b:=by
              apply Quotient.sound
              simp [hb]
            rw [this,le_iff] at hle
            have:a//b>c//d:=by
              rw [gt_iff]
              refine ⟨b*c-a*d,-(b*d),by simp [h],by simp [hbd],?_⟩
              rw [Int_div_eq _ (by omega)]
              rw [sub_eq,neg_eq _ hd,add_eq _ _ hb hd,mul_comm,mul_comm d,sub_eq_add_neg,mul_neg]
              rw [eq _ _ (by omega) (by omega)]
              ring
            rcases hle with h|h
            . exact not_gt_and_lt _ _ ⟨this,h⟩
            exact not_gt_and_eq _ _ ⟨this,h⟩
  exact Quotient.recOnSubsingleton₂ n m this

/-- (Not from textbook) Rat has the structure of a linear ordering. -/
instance Rat.instLinearOrder : LinearOrder Rat where
  le_refl :=by
    intro a
    rw [le_iff]
    right
    rfl
  le_trans :=by
    intro a b c hab hbc
    rw [le_iff]
    rw [le_iff] at hab hbc
    rcases hab with hab|hab
    . rcases hbc with hbc|hbc
      . left
        exact lt_trans hab hbc
      rw [hbc] at hab
      left
      exact hab
    rw [hab]
    exact hbc
  lt_iff_le_not_ge :=by
    intro a b
    constructor
    . intro h
      rw [le_iff]
      simp [h]
      intro hba
      rw [le_iff] at hba
      rcases hba with hba|hba
      . exact not_gt_and_lt _ _ ⟨hba,h⟩
      exact not_lt_and_eq _ _ ⟨h,hba.symm⟩
    intro h
    rw [le_iff] at h
    have:¬(a=b):=by
      intro hab
      have:b≤a:=by rw [hab,le_iff]; right; rfl
      exact h.2 this
    simp [this] at h
    exact h.1
  le_antisymm :=by
    intro a b hab hba
    rw [le_iff] at hab hba
    rcases hab with hab|hab
    . rcases hba with hba|hba
      . exfalso
        exact not_gt_and_lt _ _ ⟨hab,hba⟩
      exfalso
      exact not_lt_and_eq _ _ ⟨hab,hba.symm⟩
    exact hab
  le_total :=by
    intro a b
    have:=trichotomous' a b
    rcases this with h|h|h
    . right
      rw [le_iff]
      left
      exact h
    . left
      rw [le_iff]
      left
      exact h
    . rw [le_iff]
      left
      right
      exact h
  toDecidableLE := decidableRel

/-- (Not from textbook) Rat has the structure of a strict ordered ring. -/
instance Rat.instIsStrictOrderedRing : IsStrictOrderedRing Rat where
  add_le_add_left := by
    intro a b hab c
    rw [le_iff] at hab
    rcases hab with h|h
    . rw [le_iff]
      left
      exact add_lt_add_right c h
    rw [h]
  add_le_add_right := by
    intro a b hab c
    rw [add_comm,add_comm c]
    rw [le_iff] at hab
    rcases hab with h|h
    . rw [le_iff]
      left
      exact add_lt_add_right c h
    rw [h]
  mul_lt_mul_of_pos_left := by
    intro a ha b c hbc
    have ha:(a-0).isPos:=by
      rw [←gt_iff]
      exact ha
    simp at ha
    rw [mul_comm,mul_comm a]
    exact mul_lt_mul_right hbc ha
  mul_lt_mul_of_pos_right := by
    intro a ha b c hbc
    have ha:(a-0).isPos:=by
      rw [←gt_iff]
      exact ha
    simp at ha
    exact mul_lt_mul_right hbc ha
  le_of_add_le_add_left := by
    intro a b c h
    rw [le_iff] at h
    rw [le_iff]
    rcases h with h|h
    . left
      change _>_ at h
      rw [gt_iff] at h
      choose p q h using h
      simp at h
      change _>_
      rw [gt_iff]
      refine ⟨p,q,h.1,h.2.1,h.2.2⟩
    right
    simp at h
    exact h
  zero_le_one := by
    rw [le_iff]
    left
    change _>_
    rw [gt_iff]
    refine ⟨1,1,by simp,by simp,by simp⟩

/-- Exercise 4.2.6 -/
theorem Rat.mul_lt_mul_right_of_neg (x y z:Rat) (hxy: x < y) (hz: z.isNeg) : x * z > y * z := by
  choose r hr hz using hz
  rw [hz,gt_iff]
  have:x*(-r)-y*(-r)=(y-x)*r:=by ring
  rw [this]
  change _>_ at hxy
  rw [gt_iff] at hxy
  choose a b h using hxy
  choose c d hr using hr
  have hab:=h.2.2
  rw [Int_div_eq _ (by omega)] at hab
  have hcd:=hr.2.2
  rw [Int_div_eq _ (by omega)] at hcd
  refine ⟨a*c,b*d,mul_pos h.1 hr.1,mul_pos h.2.1 hr.2.1,?_⟩
  rw [Int_div_eq _ (mul_ne_zero (by omega) (by omega)),hab,hcd,mul_eq _ _ (by omega) (by omega)]


/--
  Not in textbook: create an equivalence between Rat and ℚ. This requires some familiarity with
  the API for Mathlib's version of the rationals.
-/
abbrev Rat.equivRat : Rat ≃ ℚ where
  toFun := Quotient.lift (fun ⟨ a, b, h ⟩ ↦ a / b) (by
    intro a b h
    simp
    have ha:(a.denominator:ℚ)≠0:=by
      intro h
      have:=by exact_mod_cast h
      exact a.nonzero this
    have hb:(b.denominator:ℚ)≠0:=by
      intro h
      have:=by exact_mod_cast h
      exact b.nonzero this
    field_simp [ha,hb]
    have:=congrArg (fun x:ℤ↦(x:ℚ)) h
    simp at this
    rw [mul_comm (a.denominator:ℚ)]
    exact this
    )
  invFun := fun n: ℚ ↦ (n:Rat)
  left_inv n :=by
    simp
    refine Quotient.recOnSubsingleton n ?_
    intro n
    simp
    rw [
      Int_div_eq _ n.nonzero,
      show Quotient.mk PreRat.instSetoid n=n.numerator//n.denominator by
        apply Quotient.sound
        simp [n.nonzero]
    ]
  right_inv n :=by
    have:(n:Rat)=n.num//n.den:=by rfl
    simp
    rw [this]
    simp
    exact Rat.num_div_den n

/-- Not in textbook: equivalence preserves order -/
abbrev Rat.equivRat_order : Rat ≃o ℚ where
  toEquiv := equivRat
  map_rel_iff' := by
    intro a b
    refine Quotient.recOnSubsingleton a ?_
    intro a
    refine Quotient.recOnSubsingleton b ?_
    intro b
    have ha:(a.denominator:ℚ)≠0:=by exact_mod_cast a.nonzero
    have hb:(b.denominator:ℚ)≠0:=by exact_mod_cast b.nonzero
    constructor
    . intro h
      simp only [Equiv.coe_fn_mk, Quotient.lift_mk] at h
      rw [
        show Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator by
          apply Quotient.sound
          simp [a.nonzero]
        ,
        show Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator by
          apply Quotient.sound
          simp [b.nonzero]
        ,
        le_iff
      ]
      rw [le_iff_eq_or_lt] at h
      rcases h with h|h
      . right
        field_simp [ha,hb] at h
        rw [eq _ _ a.nonzero b.nonzero,mul_comm b.numerator]
        exact (by exact_mod_cast h)
      left
      change _>_
      rw [gt_iff]
      let r:ℚ:=(b.numerator/b.denominator)-(a.numerator/a.denominator)
      have hr:r>0:=by simp [r]; omega
      have hrnum:=Rat.num_pos.mpr hr
      have hrden:(r.den:ℤ)>0:=by exact_mod_cast (Rat.den_pos r)
      refine ⟨r.num,r.den,hrnum,hrden,?_⟩
      simp only [coe_Int_eq]
      rw [div_eq,inv_eq _ (by simp),mul_eq _ _ (by simp) (by omega)]
      simp
      rw [←coe_Rat_eq _ b.nonzero,←coe_Rat_eq _ a.nonzero,←coe_Rat_eq _ (by omega),
        show ((r.den:ℤ):ℚ)=(r.den:ℚ) by simp,Rat.num_div_den]
      simp [r]
    intro h
    simp
    rw [
      show Quotient.mk PreRat.instSetoid a=a.numerator//a.denominator by
        apply Quotient.sound
        simp [a.nonzero]
      ,
      show Quotient.mk PreRat.instSetoid b=b.numerator//b.denominator by
        apply Quotient.sound
        simp [b.nonzero]
      ,
      le_iff
    ] at h
    rw [le_iff_eq_or_lt]
    rcases h with h|h
    . right
      change _>_ at h
      rw [gt_iff] at h
      choose p q h using h
      rw [Rat.lt_iff_sub_pos]
      have:(b.numerator/b.denominator:ℚ)-(a.numerator/a.denominator:ℚ)=equivRat (p/q):=by
        apply equivRat.symm.injective
        change equivRat.invFun ?_=?_
        simp only
        rw [equivRat.symm_apply_apply,h.2.2.symm,←coe_Rat_eq _ b.nonzero,←coe_Rat_eq _ a.nonzero]
        simp
      rw [this,Int_div_eq _ (by omega)]
      have:Quotient.mk PreRat.instSetoid ⟨p,q,(by omega)⟩=p//q:=by
        apply Quotient.sound
        have:q≠0:=by omega
        simp [this]
      rw [this.symm]
      simp
      exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
    left
    field_simp [ha,hb]
    rw [eq _ _ a.nonzero b.nonzero,mul_comm b.numerator] at h
    exact (by exact_mod_cast h)

/-- Not in textbook: equivalence preserves ring operations -/
abbrev Rat.equivRat_ring : Rat ≃+* ℚ where
  toEquiv := equivRat
  map_add' := by
    intro x y
    refine Quotient.recOnSubsingleton x ?_
    intro x
    refine Quotient.recOnSubsingleton y ?_
    intro y
    have hx:Quotient.mk PreRat.instSetoid x=x.numerator//x.denominator:=by
      apply Quotient.sound
      simp [x.nonzero]
    have hy:Quotient.mk PreRat.instSetoid y=y.numerator//y.denominator:=by
      apply Quotient.sound
      simp [y.nonzero]
    have:Quotient.mk PreRat.instSetoid x+Quotient.mk PreRat.instSetoid y=x.numerator//x.denominator+y.numerator//y.denominator:=by
      rw [hx,hy]
    rw [add_eq _ _ x.nonzero y.nonzero] at this
    rw [this]
    have:Quotient.mk PreRat.instSetoid ⟨
      x.numerator*y.denominator+x.denominator*y.numerator,
      x.denominator*y.denominator,
      (mul_ne_zero x.nonzero y.nonzero)⟩=(x.numerator*y.denominator+x.denominator*y.numerator)//(x.denominator*y.denominator):=by
        apply Quotient.sound
        have:=mul_ne_zero x.nonzero y.nonzero
        simp [this]
    rw [this.symm]
    simp
    have:(x.denominator:ℚ)≠0:=by exact_mod_cast x.nonzero
    have:(y.denominator:ℚ)≠0:=by exact_mod_cast y.nonzero
    field_simp
  map_mul' := by
    intro x y
    refine Quotient.recOnSubsingleton x ?_
    intro x
    refine Quotient.recOnSubsingleton y ?_
    intro y
    have hx:Quotient.mk PreRat.instSetoid x=x.numerator//x.denominator:=by
      apply Quotient.sound
      simp [x.nonzero]
    have hy:Quotient.mk PreRat.instSetoid y=y.numerator//y.denominator:=by
      apply Quotient.sound
      simp [y.nonzero]
    have:Quotient.mk PreRat.instSetoid x*Quotient.mk PreRat.instSetoid y=x.numerator//x.denominator*y.numerator//y.denominator:=by
      rw [hx,hy]
    rw [mul_eq _ _ x.nonzero y.nonzero] at this
    rw [this]
    have:Quotient.mk PreRat.instSetoid ⟨
      x.numerator*y.numerator,
      x.denominator*y.denominator,
      (mul_ne_zero x.nonzero y.nonzero)⟩=(x.numerator*y.numerator)//(x.denominator*y.denominator):=by
        apply Quotient.sound
        have:=mul_ne_zero x.nonzero y.nonzero
        simp [this]
    rw [this.symm]
    simp
    field_simp

/--
  (Not from textbook) The textbook rationals are isomorphic (as a field) to the Mathlib rationals.
-/
def Rat.equivRat_ring_symm : ℚ ≃+* Rat := Rat.equivRat_ring.symm

end Section_4_2
