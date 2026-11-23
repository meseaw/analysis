import Mathlib.Tactic
import Analysis.Section_5_2
import Mathlib.Algebra.Group.MinimalAxioms


/-!
# Analysis I, Section 5.3: The construction of the real numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Notion of a formal limit of a Cauchy sequence.
- Construction of a real number type `Chapter5.Real`.
- Basic arithmetic operations and properties.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/-- A class of Cauchy sequences that start at zero. -/
@[ext]
class CauchySequence extends Sequence where
  zero : n₀ = 0
  cauchy : toSequence.IsCauchy

theorem CauchySequence.ext' {a b: CauchySequence} (h: a.seq = b.seq) : a = b := by
  apply CauchySequence.ext _ h
  rw [a.zero, b.zero]

/-- A sequence starting at zero that is Cauchy, can be viewed as a {name}`CauchySequence`. -/
abbrev CauchySequence.mk' {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) : CauchySequence where
  n₀ := 0
  seq := (a:Sequence).seq
  vanish := by aesop
  zero := rfl
  cauchy := ha

@[simp]
theorem CauchySequence.coe_eq {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) :
    (mk' ha).toSequence = (a:Sequence) := rfl

instance CauchySequence.instCoeFun : CoeFun CauchySequence (fun _ ↦ ℕ → ℚ) where
  coe a n := a.toSequence (n:ℤ)

@[simp]
theorem CauchySequence.coe_to_sequence (a: CauchySequence) :
    ((a:ℕ → ℚ):Sequence) = a.toSequence := by
  apply Sequence.ext (by simp [Sequence.n0_coe, a.zero])
  ext n; by_cases h:n ≥ 0 <;> simp_all
  rw [a.vanish]; rwa [a.zero]

@[simp]
theorem CauchySequence.coe_coe {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) : mk' ha = a := by rfl

/-- Proposition 5.3.3 / Exercise 5.3.1 -/
theorem Sequence.equiv_trans {a b c:ℕ → ℚ} (hab: Equiv a b) (hbc: Equiv b c) :
  Equiv a c := by
  rw [equiv_iff] at hab hbc
  rw [equiv_iff]
  intro ε hε
  choose N hN using hab (ε/2) (by simp [hε])
  choose M hM using hbc (ε/2) (by simp [hε])
  use max N M
  simp
  intro n hNn hMn
  have hN:=hN n hNn
  have hM:=hM n hMn
  have:=abs_add_le (a n-b n) (b n-c n)
  ring_nf at this
  linarith

/-- Proposition 5.3.3 / Exercise 5.3.1 -/
instance CauchySequence.instSetoid : Setoid CauchySequence where
  r := fun a b ↦ Sequence.Equiv a b
  iseqv := {
     refl :=by
      intro x
      rw [Sequence.equiv_iff]
      intro ε hε
      use 0
      intro n hn
      simp
      exact hε.le
     symm :=by
      intro x y hxy
      exact Sequence.equiv_symm hxy
     trans :=by
      intro x y z hxy hyz
      exact Sequence.equiv_trans hxy hyz
  }

theorem CauchySequence.equiv_iff (a b: CauchySequence) : a ≈ b ↔ Sequence.Equiv a b := by rfl

/-- Every constant sequence is Cauchy. -/
theorem Sequence.IsCauchy.const (a:ℚ) : ((fun _:ℕ ↦ a):Sequence).IsCauchy := by
  intro ε hε
  use 0
  simp
  intro x hx y hy
  simp at hx hy
  simp [hx,hy,Rat.Close]
  exact hε.le

instance CauchySequence.instZero : Zero CauchySequence where
  zero := CauchySequence.mk' (a := fun _: ℕ ↦ 0) (Sequence.IsCauchy.const (0:ℚ))

abbrev Real := Quotient CauchySequence.instSetoid

open Classical in
/--
  It is convenient in Lean to assign the "dummy" value of {lean}`0` to {lean}`LIM a` when {lean}`a` is not Cauchy.
  This requires classical logic, because the property of being Cauchy is not computable or
  decidable.
-/
noncomputable abbrev LIM (a:ℕ → ℚ) : Real :=
  Quotient.mk _ (if h : (a:Sequence).IsCauchy then CauchySequence.mk' h else (0:CauchySequence))

theorem LIM_def {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) :
    LIM a = Quotient.mk _ (CauchySequence.mk' ha) := by
  rw [LIM, dif_pos ha]

/-- Definition 5.3.1 (Real numbers) -/
theorem Real.eq_lim (x:Real) : ∃ (a:ℕ → ℚ), (a:Sequence).IsCauchy ∧ x = LIM a := by
  apply Quotient.ind _ x; intro a; use (a:ℕ → ℚ)
  observe : ((a:ℕ → ℚ):Sequence) = a.toSequence
  rw [this, LIM_def (by convert a.cauchy)]
  refine ⟨ a.cauchy, ?_ ⟩
  congr; ext n; simp; replace := congr($this n); simp_all

/-- Definition 5.3.1 (Real numbers) -/
theorem Real.LIM_eq_LIM {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a = LIM b ↔ Sequence.Equiv a b := by
  constructor
  . intro h; replace h := Quotient.exact h
    rwa [dif_pos ha, dif_pos hb, CauchySequence.equiv_iff] at h
  intro h; apply Quotient.sound
  rwa [dif_pos ha, dif_pos hb, CauchySequence.equiv_iff]

/-- Lemma 5.3.6 (Sum of Cauchy sequences is Cauchy). -/
theorem Sequence.IsCauchy.add {a b:ℕ → ℚ}  (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    (a + b:Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  rw [coe] at *
  intro ε hε
  choose N1 ha using ha _ (half_pos hε)
  choose N2 hb using hb _ (half_pos hε)
  use max N1 N2
  intro j hj k hk
  have h1 := ha j ?_ k ?_ <;> try omega
  have h2 := hb j ?_ k ?_ <;> try omega
  simp [Section_4_3.dist] at *; rw [←Rat.Close] at *
  convert Section_4_3.add_close h1 h2
  linarith

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent, left). -/
theorem Sequence.add_equiv_left {a a':ℕ → ℚ} (b:ℕ → ℚ) (haa': Equiv a a') :
    Equiv (a + b) (a' + b) := by
  -- This proof is written to follow the structure of the original text.
  rw [equiv_def] at *
  peel 2 haa' with ε hε haa'
  rw [Rat.eventuallyClose_def] at *
  choose N haa' using haa'; use N
  simp [Rat.closeSeq_def] at *
  peel 5 haa' with n hn hN _ _ haa'
  simp [hn, hN] at *
  convert Section_4_3.add_close haa' (Section_4_3.close_refl (b n.toNat))
  simp

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent, right). -/
theorem Sequence.add_equiv_right {b b':ℕ → ℚ} (a:ℕ → ℚ) (hbb': Equiv b b') :
    Equiv (a + b) (a + b') := by simp_rw [add_comm]; exact add_equiv_left _ hbb'

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent). -/
theorem Sequence.add_equiv {a b a' b':ℕ → ℚ} (haa': Equiv a a')
  (hbb': Equiv b b') :
    Equiv (a + b) (a' + b') :=
  equiv_trans (add_equiv_left _ haa') (add_equiv_right _ hbb')

/-- Definition 5.3.4 (Addition of reals) -/
noncomputable instance Real.add_inst : Add Real where
  add := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a + b)) (by
      intro a b a' b' _ _
      change LIM ((a:ℕ → ℚ) + (b:ℕ → ℚ)) = LIM ((a':ℕ → ℚ) + (b':ℕ → ℚ))
      rw [LIM_eq_LIM]
      . solve_by_elim [Sequence.add_equiv]
      all_goals apply Sequence.IsCauchy.add <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
      )

/-- Definition 5.3.4 (Addition of reals) -/
theorem Real.LIM_add {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a + LIM b = LIM (a + b) := by
  simp_rw [LIM_def ha, LIM_def hb, LIM_def (Sequence.IsCauchy.add ha hb)]
  convert Quotient.liftOn₂_mk _ _ _ _ using 1
  simp [LIM]; grind


/-- Proposition 5.3.10 (Product of Cauchy sequences is Cauchy) -/
theorem Sequence.IsCauchy.mul {a b:ℕ → ℚ}  (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    (a * b:Sequence).IsCauchy := by
  intro ε hε
  choose N hN using isBounded_of_isCauchy ha
  let N':=N+1
  have hN':0<N':=by simp [N']; linarith
  choose M hM using isBounded_of_isCauchy hb
  let M':=M+1
  have hM':0<M':=by simp [M']; linarith
  have ha:=ha (ε/(2*M')) (by simp [hε,hM'])
  have hb:=hb (ε/(2*N')) (by simp [hε,hN'])
  choose n hn using ha
  choose m hm using hb
  simp at hn hm
  use max n m
  simp [hn.1]
  intro x hx y hy
  simp at hx hy
  simp [hx,hy]
  have hn:=hn.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy] at hn
  have hm:=hm.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy] at hm
  have:=Section_4_3.close_mul_mul' hn hm
  simp [Rat.Close]
  simp [Rat.Close] at this
  have:ε/(2*M')*abs (b x.toNat)<ε/2:=by
    field_simp
    simp [M']
    have:=hM.2 x.toNat
    simp [hx] at this
    linarith
  have:ε/(2*N')*abs (a y.toNat)<ε/2:=by
    field_simp
    simp [N']
    have:=hN.2 y.toNat
    simp [hy] at this
    linarith
  linarith

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent, left) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv_left {a a':ℕ → ℚ} (b:ℕ → ℚ) (hb : (b:Sequence).IsCauchy) (haa': Equiv a a') :
  Equiv (a * b) (a' * b) := by
  rw [equiv_iff]
  intro ε hε
  rw [equiv_iff] at haa'
  choose M hM using isBounded_of_isCauchy hb
  let M':=M+1
  have hM':0<M':=by simp [M']; linarith
  have haa':=haa' (ε/M') (by simp [hε,hM'])
  choose N hN using haa'
  use N
  intro n hn
  have hN:=hN n hn
  simp
  have:=abs_mul (a n-a' n) (b n)
  rw [sub_mul] at this
  rw [this]
  have hM:=hM.2 n
  simp at hM
  have hM:abs (b n)<M':=by simp [M']; linarith
  have:=mul_le_mul_of_nonneg_right hN hM'.le
  rw [
    show ε/M'*M'=ε by
      have:M'≠0:=by linarith
      simp [this]
  ] at this
  have:=mul_le_mul_of_nonneg_left hM.le (abs_nonneg (a n-a' n))
  linarith

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent, right) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv_right {b b':ℕ → ℚ} (a:ℕ → ℚ)  (ha : (a:Sequence).IsCauchy)  (hbb': Equiv b b') :
  Equiv (a * b) (a * b') := by simp_rw [mul_comm]; exact mul_equiv_left a ha hbb'

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv
  {a b a' b':ℕ → ℚ}
  (ha : (a:Sequence).IsCauchy)
  (hb' : (b':Sequence).IsCauchy)
  (haa': Equiv a a')
  (hbb': Equiv b b') : Equiv (a * b) (a' * b') :=
    equiv_trans (mul_equiv_right _ ha hbb') (mul_equiv_left _ hb' haa')

/-- Definition 5.3.9 (Product of reals) -/
noncomputable instance Real.mul_inst : Mul Real where
  mul := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a * b)) (by
      intro a b a' b' haa' hbb'
      change LIM ((a:ℕ → ℚ) * (b:ℕ → ℚ)) = LIM ((a':ℕ → ℚ) * (b':ℕ → ℚ))
      rw [LIM_eq_LIM]
      . exact Sequence.mul_equiv (by rw [CauchySequence.coe_to_sequence]; exact a.cauchy) (by rw [CauchySequence.coe_to_sequence]; exact b'.cauchy) haa' hbb'
      all_goals apply Sequence.IsCauchy.mul <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
      )

theorem Real.LIM_mul {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a * LIM b = LIM (a * b) := by
  simp_rw [LIM_def ha, LIM_def hb, LIM_def (Sequence.IsCauchy.mul ha hb)]
  convert Quotient.liftOn₂_mk _ _ _ _ using 1
  simp [LIM]; grind

instance Real.instRatCast : RatCast Real where
  ratCast := fun q ↦
    Quotient.mk _ (CauchySequence.mk' (a := fun _ ↦ q) (Sequence.IsCauchy.const q))

theorem Real.ratCast_def (q:ℚ) : (q:Real) = LIM (fun _ ↦ q) := by rw [LIM_def]; rfl

/-- Exercise 5.3.3 -/
@[simp]
theorem Real.ratCast_inj (q r:ℚ) : (q:Real) = (r:Real) ↔ q = r := by
  constructor
  . intro h
    simp [ratCast_def] at h
    rw [LIM_eq_LIM (Sequence.IsCauchy.const q) (Sequence.IsCauchy.const r),Sequence.equiv_iff] at h
    by_contra
    have:abs (q-r)>0:=by simp; exact sub_ne_zero.mpr this
    have h:=h ((abs (q-r))/2) (by simp [this])
    choose N hN using h
    specialize hN N
    simp at hN
    nlinarith
  intro h
  rw [h]

instance Real.instOfNat {n:ℕ} : OfNat Real n where
  ofNat := ((n:ℚ):Real)

instance Real.instNatCast : NatCast Real where
  natCast n := ((n:ℚ):Real)

@[simp]
theorem Real.LIM.zero : LIM (fun _ ↦ (0:ℚ)) = 0 := by rw [←ratCast_def 0]; rfl

lemma Real.LIM.one: LIM (fun _↦(1:ℚ))=1:=by rw [←ratCast_def 1]; rfl

instance Real.instIntCast : IntCast Real where
  intCast n := ((n:ℚ):Real)

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over addition -/
theorem Real.ratCast_add (a b:ℚ) : (a:Real) + (b:Real) = (a+b:ℚ) := by
  simp only [ratCast_def]
  rw [LIM_add (Sequence.IsCauchy.const a) (Sequence.IsCauchy.const b)]
  rfl

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over multiplication -/
theorem Real.ratCast_mul (a b:ℚ) : (a:Real) * (b:Real) = (a*b:ℚ) := by
  simp only [ratCast_def]
  rw [LIM_mul (Sequence.IsCauchy.const a) (Sequence.IsCauchy.const b)]
  rfl

noncomputable instance Real.instNeg : Neg Real where
  neg x := ((-1:ℚ):Real) * x

/-- {name (full := RatCast.ratCast)}`ratCast` commutes with negation -/
theorem Real.neg_ratCast (a:ℚ) : -(a:Real) = (-a:ℚ) := by
  rw [
    show -(a:Real)=((-1:ℚ):Real)*a by rfl
  ]
  simp only [ratCast_def]
  rw [LIM_mul (Sequence.IsCauchy.const (-1)) (Sequence.IsCauchy.const a)]
  congr 1
  ext x
  simp

/-- It may be possible to omit the {name (full := Sequence.IsCauchy)}`IsCauchy` hypothesis here. -/
theorem Real.neg_LIM {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) : -LIM a = LIM (-a) := by
  change ((-1:ℚ):Real)*LIM a=?_
  simp only [ratCast_def]
  rw [LIM_mul (Sequence.IsCauchy.const (-1)) ha]
  congr 1
  ext x
  simp

theorem Sequence.IsCauchy.neg {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) :
    ((-a:ℕ → ℚ):Sequence).IsCauchy := by
  intro ε hε
  have ha:=ha ε hε
  choose n hn using ha
  simp at hn
  use n
  simp [hn]
  intro x hx y hy
  simp at hx hy
  simp [hx,hy,Rat.Close,add_comm]
  rw [←sub_eq_add_neg,abs_sub_comm]
  have:=hn.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy,Rat.Close] at this
  exact this

lemma to_LIM(a:CauchySequence):Quotient.mk CauchySequence.instSetoid a=LIM (fun n↦a.seq n):=by
  have:=LIM_def (a:=fun n↦a.seq n) (by simp; exact a.cauchy)
  rw [this]
  have:=CauchySequence.ext' (a:=a) (b:=CauchySequence.mk' (a:=fun n↦a.seq n) (by simp; exact a.cauchy)) (by simp)
  rw [this]
  rfl

lemma to_Seq(a:CauchySequence):((fun (n:ℕ)↦a.seq n):Sequence).IsCauchy:=by
  simp
  exact a.cauchy

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.addGroup_inst : AddGroup Real :=
  AddGroup.ofLeftAxioms (by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro a b c
    have hab:=Sequence.IsCauchy.add (to_Seq a) (to_Seq b)
    have hbc:=Sequence.IsCauchy.add (to_Seq b) (to_Seq c)
    rw [to_LIM _,to_LIM _,to_LIM _,
      LIM_add (to_Seq a) (to_Seq b),
      LIM_add (to_Seq b) (to_Seq c),
      LIM_add hab (to_Seq c),
      LIM_add (to_Seq a) hbc,
    ]
    congr 1
    ext x
    simp [add_assoc]
  ) (by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [to_LIM _,←LIM.zero,LIM_add (Sequence.IsCauchy.const 0) (to_Seq a)]
    congr 1
    ext x
    simp
  ) (by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [to_LIM _,←LIM.zero,neg_LIM (to_Seq a),LIM_add (Sequence.IsCauchy.neg (to_Seq a)) (to_Seq a)]
    congr 1
    ext x
    simp
  )

theorem Real.sub_eq_add_neg (x y:Real) : x - y = x + (-y) := rfl

theorem Sequence.IsCauchy.sub {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    ((a-b:ℕ → ℚ):Sequence).IsCauchy := by
  intro ε hε
  have ha:=ha (ε/2) (by simp [hε])
  have hb:=hb (ε/2) (by simp [hε])
  choose n hn using ha
  choose m hm using hb
  simp at hn hm
  use max n m
  simp [hn]
  intro x hx y hy
  simp at hx hy
  simp [hx,hy]
  have hn:=hn.2 x (by simp [hx]) y (by simp [hy])
  have hm:=hm.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy,Rat.Close] at hn hm
  simp [Rat.Close]
  rw [abs_sub_comm] at hm
  have:=abs_add_le (a x.toNat-a y.toNat) (b y.toNat-b x.toNat)
  ring_nf at this ⊢
  linarith

/-- {name}`LIM` distributes over subtraction -/
theorem Real.LIM_sub {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a - LIM b = LIM (a - b) := by
  rw [sub_eq_add_neg,neg_LIM hb,LIM_add ha (Sequence.IsCauchy.neg hb)]
  congr 1
  ext x
  simp
  ring

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over subtraction -/
theorem Real.ratCast_sub (a b:ℚ) : (a:Real) - (b:Real) = (a-b:ℚ) := by
  simp only [ratCast_def]
  rw [LIM_sub (Sequence.IsCauchy.const a) (Sequence.IsCauchy.const b)]
  congr

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instAddCommGroup : AddCommGroup Real where
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    rw [to_LIM _,to_LIM _,LIM_add (to_Seq a) (to_Seq b),LIM_add (to_Seq b) (to_Seq a)]
    congr 1
    ext x
    simp
    rw [add_comm]

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instCommMonoid : CommMonoid Real where
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    rw [to_LIM _,to_LIM _,LIM_mul (to_Seq a) (to_Seq b),LIM_mul (to_Seq b) (to_Seq a)]
    congr 1
    ext x
    simp
    ring
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro a b c
    have hab:=Sequence.IsCauchy.mul (to_Seq a) (to_Seq b)
    have hbc:=Sequence.IsCauchy.mul (to_Seq b) (to_Seq c)
    rw [to_LIM _,to_LIM _,to_LIM _,
      LIM_mul (to_Seq a) (to_Seq b),
      LIM_mul (to_Seq b) (to_Seq c),
      LIM_mul hab (to_Seq c),
      LIM_mul (to_Seq a) hbc,
    ]
    congr 1
    ext x
    simp
    ring
  one_mul := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [←Real.LIM.one,to_LIM _,LIM_mul (Sequence.IsCauchy.const 1) (to_Seq a)]
    congr 1
    ext x
    simp
  mul_one := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [←Real.LIM.one,to_LIM _,LIM_mul (to_Seq a) (Sequence.IsCauchy.const 1)]
    congr 1
    ext x
    simp

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instCommRing : CommRing Real where
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro a b c
    rw [to_LIM _,to_LIM _,to_LIM _,
      LIM_add (to_Seq b) (to_Seq c),
      LIM_mul (to_Seq a) (Sequence.IsCauchy.add (to_Seq b) (to_Seq c)),
      LIM_mul (to_Seq a) (to_Seq b),
      LIM_mul (to_Seq a) (to_Seq c),
      LIM_add (Sequence.IsCauchy.mul (to_Seq a) (to_Seq b)) (Sequence.IsCauchy.mul (to_Seq a) (to_Seq c)),
    ]
    congr 1
    ext x
    simp
    ring
  right_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro a b c
    rw [to_LIM _,to_LIM _,to_LIM _,
      LIM_add (to_Seq a) (to_Seq b),
      LIM_mul (Sequence.IsCauchy.add (to_Seq a) (to_Seq b)) (to_Seq c),
      LIM_mul (to_Seq a) (to_Seq c),
      LIM_mul (to_Seq b) (to_Seq c),
      LIM_add (Sequence.IsCauchy.mul (to_Seq a) (to_Seq c)) (Sequence.IsCauchy.mul (to_Seq b) (to_Seq c)),
    ]
    congr 1
    ext x
    simp
    ring
  zero_mul := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [←Real.LIM.zero,to_LIM _,LIM_mul (Sequence.IsCauchy.const 0) (to_Seq a)]
    congr 1
    ext x
    simp
  mul_zero := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [←Real.LIM.zero,to_LIM _,LIM_mul (to_Seq a) (Sequence.IsCauchy.const 0)]
    congr 1
    ext x
    simp
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c ?_
    intro a b c
    have hab:=Sequence.IsCauchy.mul (to_Seq a) (to_Seq b)
    have hbc:=Sequence.IsCauchy.mul (to_Seq b) (to_Seq c)
    rw [to_LIM _,to_LIM _,to_LIM _,
      LIM_mul (to_Seq a) (to_Seq b),
      LIM_mul (to_Seq b) (to_Seq c),
      LIM_mul hab (to_Seq c),
      LIM_mul (to_Seq a) hbc,
    ]
    congr 1
    ext x
    simp
    ring
  natCast_succ := by
    intro n
    change (((n+1:ℕ):ℚ):Real)=((n:ℚ):Real)+1
    simp only [ratCast_def]
    rw [←Real.LIM.one,LIM_add (Sequence.IsCauchy.const n) (Sequence.IsCauchy.const 1)]
    congr 1
    ext x
    simp
  intCast_negSucc := by
    intro n
    change ?_=-(((n+1:ℕ):ℚ):Real)
    simp [IntCast.intCast,ratCast_def]
    rw [neg_LIM (Sequence.IsCauchy.const ((n:ℚ)+1))]
    congr 1
    ext x
    simp

abbrev Real.ratCast_hom : ℚ →+* Real where
  toFun := RatCast.ratCast
  map_zero' := by
    simp only [ratCast_def]
    rw [←Real.LIM.zero]
  map_one' := by
    simp only [ratCast_def]
    rw [←Real.LIM.one]
  map_add' := by
    intro x y
    simp only [ratCast_def]
    rw [LIM_add (Sequence.IsCauchy.const x) (Sequence.IsCauchy.const y)]
    congr 1
  map_mul' := by
    intro x y
    simp only [ratCast_def]
    rw [LIM_mul (Sequence.IsCauchy.const x) (Sequence.IsCauchy.const y)]
    congr 1

/--
  Definition 5.3.12 (sequences bounded away from zero). Sequences are indexed to start from zero
  as this is more convenient for Mathlib purposes.
-/
abbrev BoundedAwayZero (a:ℕ → ℚ) : Prop :=
  ∃ (c:ℚ), c > 0 ∧ ∀ n, |a n| ≥ c

theorem bounded_away_zero_def (a:ℕ → ℚ) : BoundedAwayZero a ↔
  ∃ (c:ℚ), c > 0 ∧ ∀ n, |a n| ≥ c := by rfl

/-- Examples 5.3.13 -/
example : BoundedAwayZero (fun n ↦ (-1)^n) := by use 1; simp

/-- Examples 5.3.13 -/
example : ¬ BoundedAwayZero (fun n ↦ 10^(-(n:ℤ)-1)) := by
  intro h
  choose c hc using h
  have h:=hc.2
  specialize h ((Int.ceil (1/c)).toNat)
  simp only at h
  have:Int.ceil (1/c)>0:=by
    simp [hc]
  have:=Int.toNat_of_nonneg this.le
  rw [this,abs_zpow,Nat.abs_ofNat,sub_eq_add_neg,←neg_add,zpow_neg] at h
  have:∀n:ℤ,n≥0→(10:ℚ)^n>n:=by
    intro n hn
    lift n to ℕ using hn
    simp
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      norm_num
      have ih:=add_lt_add_left ih 1
      have:(10:ℚ)^n+1<10^n*10:=by
        have:=pow_pos (show 0<10 by simp) n
        have:1≤10^n:=by omega
        have:10^n+1≤10^n*2:=by omega
        have h2:(10:ℚ)^n+1≤10^n*2:=mod_cast this
        linarith
      linarith
  have:=this ((Int.ceil (1/c))+1) (by omega)
  field_simp at h
  have h':=(mul_lt_mul_iff_right₀ (hc.1)).mpr this
  have:1<c*(Int.ceil (1/c)+1):=by
    ring_nf
    have:=Int.le_ceil (1/c)
    simp at this
    have:=(mul_le_mul_iff_right₀ (hc.1)).mpr this
    have hc:c≠0:=by linarith
    rw [
      show c*c⁻¹=1 by simp [hc]
    ] at this
    linarith
  have:1<c*(Int.ceil (1/c)+1:ℤ):=mod_cast this
  have:=lt_trans this h'
  linarith

/-- Examples 5.3.13 -/
example : ¬ BoundedAwayZero (fun n ↦ 1 - 10^(-(n:ℤ))) := by
  intro h
  choose c hc using h
  have h:=hc.2
  specialize h 0
  simp at h
  linarith

/-- Examples 5.3.13 -/
example : BoundedAwayZero (fun n ↦ 10^(n+1)) := by
  use 1, by norm_num
  intro n; dsimp
  rw [abs_of_nonneg (by positivity), show (1:ℚ) = 10^0 by norm_num]
  gcongr <;> grind

/-- Examples 5.3.13 -/
example : ¬ ((fun (n:ℕ) ↦ (10:ℚ)^(n+1)):Sequence).IsBounded := by
  intro h
  choose M hM using h
  have h:=hM.2
  specialize h (Int.ceil M)
  have hc:=Int.le_ceil M
  have:=le_trans hM.1 hc
  have:0≤Int.ceil M:=mod_cast this
  simp [this] at h
  have h:10^(((Int.ceil M).toNat:ℤ)+1)≤M:=mod_cast h
  have:=Int.toNat_of_nonneg this
  rw [this] at h
  have:∀n:ℤ,n≥0→(10:ℚ)^n>n:=by
    intro n hn
    lift n to ℕ using hn
    simp
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      norm_num
      have ih:=add_lt_add_left ih 1
      have:(10:ℚ)^n+1<10^n*10:=by
        have:=pow_pos (show 0<10 by simp) n
        have:1≤10^n:=by omega
        have:10^n+1≤10^n*2:=by omega
        have h2:(10:ℚ)^n+1≤10^n*2:=mod_cast this
        linarith
      linarith
  have:=this (Int.ceil M+1) (by omega)
  norm_num at this
  have:=le_trans h hc
  linarith

/-- Lemma 5.3.14 -/
theorem Real.boundedAwayZero_of_nonzero {x:Real} (hx: x ≠ 0) :
    ∃ a:ℕ → ℚ, (a:Sequence).IsCauchy ∧ BoundedAwayZero a ∧ x = LIM a := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ b, hb, rfl ⟩ := eq_lim x
  simp only [←LIM.zero, ne_eq] at hx
  rw [LIM_eq_LIM hb (by convert Sequence.IsCauchy.const 0), Sequence.equiv_iff] at hx
  simp at hx
  choose ε hε hx using hx
  choose N hb' using (Sequence.IsCauchy.coe _).mp hb _ (half_pos hε)
  choose n₀ hn₀ hx using hx N
  have how : ∀ j ≥ N, |b j| ≥ ε/2 := by
    intro j hj
    have hb':=hb' j hj n₀ hn₀
    simp [Section_4_3.dist] at hb'
    rw [abs_sub_comm] at hb'
    have:=abs_sub_abs_le_abs_sub (b n₀) (b j)
    linarith
  set a : ℕ → ℚ := fun n ↦ if n < n₀ then ε/2 else b n
  have not_hard : Sequence.Equiv a b := by
    rw [Sequence.equiv_iff]
    intro e he
    use n₀
    intro n hn
    have:¬(n<n₀):=by simp [hn]
    simp [a,this]
    exact he.le
  have ha := (Sequence.isCauchy_of_equiv not_hard).mpr hb
  refine ⟨ a, ha, ?_, by rw [(LIM_eq_LIM ha hb).mpr not_hard] ⟩
  rw [bounded_away_zero_def]
  use ε/2, half_pos hε
  intro n; by_cases hn: n < n₀ <;> simp [a, hn, le_abs_self _]
  grind

/--
  This result was not explicitly stated in the text, but is needed in the theory. It's a good
  exercise, so I'm setting it as such.
-/
theorem Real.lim_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) :
    LIM a ≠ 0 := by
  choose c hc using ha
  intro h
  rw [←Real.LIM.zero,LIM_eq_LIM ha_cauchy (Sequence.IsCauchy.const 0),Sequence.equiv_iff] at h
  specialize h (c/2)
  simp [hc] at h
  choose N hN using h
  specialize hN N
  simp at hN
  have:=hc.2 N
  linarith

theorem Real.nonzero_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a) (n: ℕ) : a n ≠ 0 := by
   choose c hc ha using ha; specialize ha n; contrapose! ha; simp [ha, hc]

/-- Lemma 5.3.15 -/
theorem Real.inv_isCauchy_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) :
    ((a⁻¹:ℕ → ℚ):Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  have ha' (n:ℕ) : a n ≠ 0 := nonzero_of_boundedAwayZero ha n
  rw [bounded_away_zero_def] at ha; choose c hc ha using ha
  simp_rw [Sequence.IsCauchy.coe, Section_4_3.dist_eq] at ha_cauchy ⊢
  intro ε hε; specialize ha_cauchy (c^2 * ε) (by positivity)
  choose N ha_cauchy using ha_cauchy; use N;
  peel 4 ha_cauchy with n hn m hm ha_cauchy
  calc
    _ = |(a m - a n) / (a m * a n)| := by
        congr; simp only [Pi.inv_apply]; field_simp [ha' m, ha' n]
    _ ≤ |a m - a n| / c^2 := by rw [abs_div, abs_mul, sq]; gcongr <;> solve_by_elim
    _ = |a n - a m| / c^2 := by rw [abs_sub_comm]
    _ ≤ (c^2 * ε) / c^2 := by gcongr
    _ = ε := by field_simp [hc]

/-- Lemma 5.3.17 (Reciprocation is well-defined) -/
theorem Real.inv_of_equiv {a b:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) (hb: BoundedAwayZero b)
  (hb_cauchy: (b:Sequence).IsCauchy) (hlim: LIM a = LIM b) :
    LIM a⁻¹ = LIM b⁻¹ := by
  -- This proof is written to follow the structure of the original text.
  set P := LIM a⁻¹ * LIM a * LIM b⁻¹
  have hainv_cauchy := Real.inv_isCauchy_of_boundedAwayZero ha ha_cauchy
  have hbinv_cauchy := Real.inv_isCauchy_of_boundedAwayZero hb hb_cauchy
  have haainv_cauchy := hainv_cauchy.mul ha_cauchy
  have habinv_cauchy := hainv_cauchy.mul hb_cauchy
  have claim1 : P = LIM b⁻¹ := by
    simp only [P, LIM_mul hainv_cauchy ha_cauchy, LIM_mul haainv_cauchy hbinv_cauchy]
    rcongr n; simp [nonzero_of_boundedAwayZero ha n]
  have claim2 : P = LIM a⁻¹ := by
    simp only [P, hlim, LIM_mul hainv_cauchy hb_cauchy, LIM_mul habinv_cauchy hbinv_cauchy]
    rcongr n; simp [nonzero_of_boundedAwayZero hb n]
  grind

open Classical in
/--
  Definition 5.3.16 (Reciprocation of real numbers).  Requires classical logic because we need to
  assign a "junk" value to the inverse of 0.
-/
noncomputable instance Real.instInv : Inv Real where
  inv x := if h: x ≠ 0 then LIM (boundedAwayZero_of_nonzero h).choose⁻¹ else 0

theorem Real.inv_def {a:ℕ → ℚ} (h: BoundedAwayZero a) (hc: (a:Sequence).IsCauchy) :
    (LIM a)⁻¹ = LIM a⁻¹ := by
  observe hx : LIM a ≠ 0
  set x := LIM a
  have ⟨ h1, h2, h3 ⟩ := (boundedAwayZero_of_nonzero hx).choose_spec
  simp [Inv.inv, hx]
  exact inv_of_equiv h2 h1 h hc h3.symm

@[simp]
theorem Real.inv_zero : (0:Real)⁻¹ = 0 := by simp [Inv.inv]

theorem Real.self_mul_inv {x:Real} (hx: x ≠ 0) : x * x⁻¹ = 1 := by
  choose a ha using boundedAwayZero_of_nonzero hx
  choose c hc using ha.2.1
  have hinv:(((a⁻¹):ℕ→ℚ):Sequence).IsCauchy:=by
    intro ε hε
    have:=ha.1 (ε*(c*c)) (by simp [hε,hc.1])
    choose n hn using this
    simp at hn
    use n
    simp [hn]
    intro x hx y hy
    simp at hx hy
    simp [hx,hy,Rat.Close]
    have hax:=lt_of_lt_of_le hc.1 (hc.2 x.toNat)
    have hay:=lt_of_lt_of_le hc.1 (hc.2 y.toNat)
    have:(a x.toNat)⁻¹-(a y.toNat)⁻¹=(a y.toNat-a x.toNat)/(a x.toNat*a y.toNat):=by
      simp at hax hay
      field_simp
    rw [this]
    have hn:=hn.2 y.toNat (by simp [hy]) x.toNat (by simp [hx])
    simp [hy,hx,Rat.Close] at hn
    rw [abs_div,abs_mul]
    have:0<abs (a x.toNat)*abs (a y.toNat):=by
      simp [hax,hay]
    field_simp
    have hxc:=hc.2 x.toNat
    have hyc:=hc.2 y.toNat
    have:abs (a x.toNat)*abs (a y.toNat)*ε≥c*c*ε:=by
      have:=mul_le_mul hxc hyc hc.1.le hax.le
      have:=(mul_le_mul_iff_right₀ hε).mpr this
      ring_nf at this ⊢
      exact this
    linarith
  rw [ha.2.2,inv_def ha.2.1 ha.1,LIM_mul ha.1 hinv,←LIM.one,
    LIM_eq_LIM (Sequence.IsCauchy.mul ha.1 hinv) (Sequence.IsCauchy.const 1),Sequence.equiv_iff]
  intro ε hε
  use 0
  intro n hn
  simp
  have:=hc.2 n
  have:=lt_of_lt_of_le hc.1 this
  simp at this
  simp [this]
  exact hε.le

theorem Real.inv_mul_self {x:Real} (hx: x ≠ 0) : x⁻¹ * x = 1 := by
  choose a ha using boundedAwayZero_of_nonzero hx
  choose c hc using ha.2.1
  have hinv:(((a⁻¹):ℕ→ℚ):Sequence).IsCauchy:=by
    intro ε hε
    have:=ha.1 (ε*(c*c)) (by simp [hε,hc.1])
    choose n hn using this
    simp at hn
    use n
    simp [hn]
    intro x hx y hy
    simp at hx hy
    simp [hx,hy,Rat.Close]
    have hax:=lt_of_lt_of_le hc.1 (hc.2 x.toNat)
    have hay:=lt_of_lt_of_le hc.1 (hc.2 y.toNat)
    have:(a x.toNat)⁻¹-(a y.toNat)⁻¹=(a y.toNat-a x.toNat)/(a x.toNat*a y.toNat):=by
      simp at hax hay
      field_simp
    rw [this]
    have hn:=hn.2 y.toNat (by simp [hy]) x.toNat (by simp [hx])
    simp [hy,hx,Rat.Close] at hn
    rw [abs_div,abs_mul]
    have:0<abs (a x.toNat)*abs (a y.toNat):=by
      simp [hax,hay]
    field_simp
    have hxc:=hc.2 x.toNat
    have hyc:=hc.2 y.toNat
    have:abs (a x.toNat)*abs (a y.toNat)*ε≥c*c*ε:=by
      have:=mul_le_mul hxc hyc hc.1.le hax.le
      have:=(mul_le_mul_iff_right₀ hε).mpr this
      ring_nf at this ⊢
      exact this
    linarith
  rw [ha.2.2,inv_def ha.2.1 ha.1,←LIM.one,LIM_mul hinv ha.1,
    LIM_eq_LIM (Sequence.IsCauchy.mul hinv ha.1) (Sequence.IsCauchy.const 1),Sequence.equiv_iff]
  intro ε hε
  use 0
  intro n hn
  simp
  have:=hc.2 n
  have:=lt_of_lt_of_le hc.1 this
  simp at this
  simp [this]
  exact hε.le

lemma BoundedAwayZero.const {q : ℚ} (hq : q ≠ 0) : BoundedAwayZero fun _ ↦ q := by
  use |q|; simp [hq]

theorem Real.inv_ratCast (q:ℚ) : (q:Real)⁻¹ = (q⁻¹:ℚ) := by
  by_cases h : q = 0
  . rw [h, ← show (0:Real) = (0:ℚ) by norm_cast]; norm_num; norm_cast
  simp_rw [ratCast_def, inv_def (BoundedAwayZero.const h) (by apply Sequence.IsCauchy.const)]; congr

/-- Default definition of division. -/
noncomputable instance Real.instDivInvMonoid : DivInvMonoid Real where

theorem Real.div_eq (x y:Real) : x/y = x * y⁻¹ := rfl

noncomputable instance Real.instField : Field Real where
  exists_pair_ne := by
    refine ⟨0,1,?_⟩
    intro h
    rw [←LIM.zero,←LIM.one,LIM_eq_LIM (Sequence.IsCauchy.const 0) (Sequence.IsCauchy.const 1),Sequence.equiv_iff] at h
    have h:=h 0.5 (by linarith)
    choose N hN using h
    have h:=hN N (by simp)
    norm_num at h
  mul_inv_cancel := by
    intro a
    exact self_mul_inv
  inv_zero := by
    exact inv_zero
  ratCast_def := by
    intro q
    change (q:Real)=((q.num:ℚ):Real)/((q.den:ℚ):Real)
    simp only [ratCast_def]
    rw [div_eq,inv_def (by
        use q.den
        simp
        exact q.den_pos
      ) (Sequence.IsCauchy.const q.den),
      show (fun x↦(q.den:ℚ))⁻¹=fun x↦(q.den:ℚ)⁻¹ by ext x; simp,
      LIM_mul (Sequence.IsCauchy.const q.num) (Sequence.IsCauchy.const (q.den:ℚ)⁻¹)
    ]
    congr 1
    ext x
    simp
    rw [←div_eq_mul_inv]
    symm
    exact Rat.num_div_den q
  qsmul := _
  nnqsmul := _

theorem Real.mul_right_cancel₀ {x y z:Real} (hz: z ≠ 0) (h: x * z = y * z) : x = y := by
  have h:=congrArg (fun x↦x*z⁻¹) h
  simp only at h
  rw [mul_assoc,mul_assoc,self_mul_inv hz] at h
  simp at h
  exact h

theorem Real.mul_right_nocancel : ¬ ∀ (x y z:Real), (hz: z = 0) → (x * z = y * z) → x = y := by
  intro h
  have h:=h 0 1 0 rfl
  simp at h

/-- Exercise 5.3.4 -/
theorem Real.IsBounded.equiv {a b:ℕ → ℚ} (ha: (a:Sequence).IsBounded) (hab: Sequence.Equiv a b) :
    (b:Sequence).IsBounded := by
  rw [Sequence.equiv_iff] at hab
  have hab:=hab 1 (by simp)
  choose N hN using hab
  choose M hM using ha
  let mx:=Sequence.prefix_max b N
  use max mx (M+1)
  simp [show 0≤M+1 by linarith]
  intro n
  simp
  by_cases hn:¬(0≤n)
  . simp [hn]
    right
    linarith
  simp at hn
  lift n to ℕ using hn
  simp
  by_cases hn:n≤N
  . left
    have:=Sequence.prefix_max_ge b N n hn
    simp at this
    simp [mx]
    exact this
  right
  simp at hn
  have:=hM.2 n
  simp at this
  have hN:=hN n hn.le
  rw [abs_sub_comm] at hN
  have:=abs_add_le (a n) (b n-a n)
  simp at this
  linarith

/--
  Same as {name}`Sequence.IsCauchy.harmonic` but reindexing the sequence as a₀ = 1, a₁ = 1/2, ...
  This form is more convenient for the upcoming proof of Theorem 5.5.9.
-/
theorem Sequence.IsCauchy.harmonic' : ((fun n ↦ 1/((n:ℚ)+1): ℕ → ℚ):Sequence).IsCauchy := by
  rw [coe]; intro ε hε; choose N h1 h2 using (mk _).mp harmonic ε hε
  use N.toNat; intro j _ k _; specialize h2 (j+1) _ (k+1) _ <;> try omega
  simp_all

/-- Exercise 5.3.5 -/
theorem Real.LIM.harmonic : LIM (fun n ↦ 1/((n:ℚ)+1)) = 0 := by
  rw [←LIM.zero,LIM_eq_LIM Sequence.IsCauchy.harmonic' (Sequence.IsCauchy.const 0),Sequence.equiv_iff]
  intro ε hε
  use (Int.ceil (1/ε)).toNat
  intro n hn
  simp
  have:n+(1:ℚ)>0:=by
    have:n+1>0:=by omega
    exact_mod_cast this
  rw [abs_of_nonneg this.le]
  field_simp
  have hn:=add_le_add_left hn 1
  have hn:(((Int.ceil (1/ε)).toNat:ℤ):ℚ)+1≤(n:ℚ)+1:=mod_cast hn
  have:Int.ceil (1/ε)>0:=by
    have:1/ε>0:=by simp [hε]
    have:=lt_of_lt_of_le this (Int.le_ceil (1/ε))
    exact_mod_cast this
  have:=Int.toNat_of_nonneg this.le
  rw [this] at hn
  have:1≤(Int.ceil (1/ε)+1)*ε:=by
    have:=Int.le_ceil (1/ε)
    have:1≤(1/ε+1)*ε:=by
      ring_nf
      rw [Rat.mul_inv_cancel ε (show ε≠0 by linarith)]
      linarith
    nlinarith
  nlinarith

end Chapter5
