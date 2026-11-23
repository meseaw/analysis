import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 4.1: The integers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of the "Section 4.1" integers, `Section_4_1.Int`, as formal differences `a —— b` of
  natural numbers `a b:ℕ`, up to equivalence.  (This is a quotient of a scaffolding type
  `Section_4_1.PreInt`, which consists of formal differences without any equivalence imposed.)

- ring operations and order these integers, as well as an embedding of {lean}`ℕ`.

- Equivalence with the Mathlib integers {name}`_root_.Int` (or {lean}`ℤ`), which we will use going forward.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Section_4_1

structure PreInt where
  minuend : ℕ
  subtrahend : ℕ

/-- Definition 4.1.1 -/
instance PreInt.instSetoid : Setoid PreInt where
  r a b := a.minuend + b.subtrahend = b.minuend + a.subtrahend
  iseqv := {
    refl := by
      intro x
      rfl
    symm := by
      intro x y h
      rw [h]
    trans := by
      -- This proof is written to follow the structure of the original text.
      intro ⟨ a,b ⟩ ⟨ c,d ⟩ ⟨ e,f ⟩ h1 h2; simp_all
      have h3 := congrArg₂ (· + ·) h1 h2; simp at h3
      have : (a + f) + (c + d) = (e + b) + (c + d) := calc
        (a + f) + (c + d) = a + d + (c + f) := by abel
        _ = c + b + (e + d) := h3
        _ = (e + b) + (c + d) := by abel
      exact Nat.add_right_cancel this
    }

@[simp]
theorem PreInt.eq (a b c d:ℕ) : (⟨ a,b ⟩: PreInt) ≈ ⟨ c,d ⟩ ↔ a + d = c + b := by rfl

abbrev Int := Quotient PreInt.instSetoid

abbrev Int.formalDiff (a b:ℕ)  : Int := Quotient.mk PreInt.instSetoid ⟨ a,b ⟩

infix:100 " —— " => Int.formalDiff

/-- Definition 4.1.1 (Integers, equality) -/
theorem Int.eq (a b c d:ℕ): a —— b = c —— d ↔ a + d = c + b :=
  ⟨ Quotient.exact, by intro h; exact Quotient.sound h ⟩

/-- Decidability of equality -/
instance Int.decidableEq : DecidableEq Int := by
  intro a b
  have : ∀ (n:PreInt) (m: PreInt),
      Decidable (Quotient.mk PreInt.instSetoid n = Quotient.mk PreInt.instSetoid m) := by
    intro ⟨ a,b ⟩ ⟨ c,d ⟩
    rw [eq]
    exact decEq _ _
  exact Quotient.recOnSubsingleton₂ a b this

/-- Definition 4.1.1 (Integers, existence of a representation) -/
theorem Int.eq_diff (n:Int) : ∃ a b, n = a —— b := by apply n.ind _; intro ⟨ a, b ⟩; use a, b

/-- Lemma 4.1.3 (Addition well-defined) -/
instance Int.instAdd : Add Int where
  add := Quotient.lift₂ (fun ⟨ a, b ⟩ ⟨ c, d ⟩ ↦ (a+c) —— (b+d) ) (by
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ ⟨ a', b' ⟩ ⟨ c', d' ⟩ h1 h2
    simp [eq] at *
    omega)

/-- Definition 4.1.2 (Definition of addition) -/
theorem Int.add_eq (a b c d:ℕ) : a —— b + c —— d = (a+c)——(b+d) := Quotient.lift₂_mk _ _ _ _

/-- Lemma 4.1.3 (Multiplication well-defined, left argument) -/
theorem Int.mul_congr_left (a b a' b' c d : ℕ) (h: a —— b = a' —— b') :
    (a*c+b*d) —— (a*d+b*c) = (a'*c+b'*d) —— (a'*d+b'*c) := by
  simp only [eq] at *
  calc
    _ = c*(a+b') + d*(a'+b) := by ring
    _ = c*(a'+b) + d*(a+b') := by rw [h]
    _ = _ := by ring

/-- Lemma 4.1.3 (Multiplication well-defined, right argument) -/
theorem Int.mul_congr_right (a b c d c' d' : ℕ) (h: c —— d = c' —— d') :
    (a*c+b*d) —— (a*d+b*c) = (a*c'+b*d') —— (a*d'+b*c') := by
  simp only [eq] at *
  calc
    _ = a*(c+d') + b*(c'+d) := by ring
    _ = a*(c'+d) + b*(c+d') := by rw [h]
    _ = _ := by ring

/-- Lemma 4.1.3 (Multiplication well-defined, both arguments) -/
theorem Int.mul_congr {a b c d a' b' c' d' : ℕ} (h1: a —— b = a' —— b') (h2: c —— d = c' —— d') :
  (a*c+b*d) —— (a*d+b*c) = (a'*c'+b'*d') —— (a'*d'+b'*c') := by
  rw [mul_congr_left a b a' b' c d h1, mul_congr_right a' b' c d c' d' h2]

instance Int.instMul : Mul Int where
  mul := Quotient.lift₂ (fun ⟨ a, b ⟩ ⟨ c, d ⟩ ↦ (a * c + b * d) —— (a * d + b * c)) (by
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ ⟨ a', b' ⟩ ⟨ c', d' ⟩ h1 h2
    exact mul_congr (Quotient.eq.mpr h1) (Quotient.eq.mpr h2)
    )

/-- Definition 4.1.2 (Multiplication of integers) -/
theorem Int.mul_eq (a b c d:ℕ) : a —— b * c —— d = (a*c+b*d) —— (a*d+b*c) := Quotient.lift₂_mk _ _ _ _

instance Int.instOfNat {n:ℕ} : OfNat Int n where
  ofNat := n —— 0

instance Int.instNatCast : NatCast Int where
  natCast n := n —— 0

theorem Int.ofNat_eq (n:ℕ) : ofNat(n) = n —— 0 := rfl

theorem Int.natCast_eq (n:ℕ) : (n:Int) = n —— 0 := rfl

@[simp]
theorem Int.natCast_ofNat (n:ℕ) : ((ofNat(n):ℕ): Int) = ofNat(n) := by rfl

@[simp]
theorem Int.ofNat_inj (n m:ℕ) : (ofNat(n) : Int) = (ofNat(m) : Int) ↔ ofNat(n) = ofNat(m) := by
  simp only [ofNat_eq, eq, add_zero]; rfl

@[simp]
theorem Int.natCast_inj (n m:ℕ) : (n : Int) = (m : Int) ↔ n = m := by
  simp only [natCast_eq, eq, add_zero]

example : 3 = 3 —— 0 := rfl

example : 3 = 4 —— 1 := by rw [Int.ofNat_eq, Int.eq]

/-- (Not from textbook) 0 is the only natural whose cast is 0 -/
lemma Int.cast_eq_0_iff_eq_0 (n : ℕ) : (n : Int) = 0 ↔ n = 0 := by
  rw [natCast_eq]
  constructor
  . intro h
    change n——0=0——0 at h
    rw [Int.eq] at h
    apply Nat.add_right_cancel at h
    exact h
  intro h
  rw [h]
  rfl

/-- Definition 4.1.4 (Negation of integers) / Exercise 4.1.2 -/
instance Int.instNeg : Neg Int where
  neg := Quotient.lift (fun ⟨ a, b ⟩ ↦ b —— a) (by
    intro a b h
    simp only
    rw [Int.eq,Nat.add_comm,Nat.add_comm b.subtrahend,]
    exact h.symm
  )

theorem Int.neg_eq (a b:ℕ) : -(a —— b) = b —— a := rfl

example : -(3 —— 5) = 5 —— 3 := rfl

abbrev Int.IsPos (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = n
abbrev Int.IsNeg (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = -n

/-- Lemma 4.1.5 (trichotomy of integers). -/
theorem Int.trichotomous (x:Int) : x = 0 ∨ x.IsPos ∨ x.IsNeg := by
  -- This proof is slightly modified from that in the original text.
  obtain ⟨ a, b, rfl ⟩ := eq_diff x
  obtain h_lt | rfl | h_gt := _root_.trichotomous (r := LT.lt) a b
  . obtain ⟨ c, rfl ⟩ := Nat.exists_eq_add_of_lt h_lt
    right; right; refine ⟨ c+1, by linarith, ?_ ⟩
    simp_rw [natCast_eq, neg_eq, eq]; abel
  . left; simp_rw [ofNat_eq, eq, add_zero, zero_add]
  obtain ⟨ c, rfl ⟩ := Nat.exists_eq_add_of_lt h_gt
  right; left; refine ⟨ c+1, by linarith, ?_ ⟩
  simp_rw [natCast_eq, eq]; abel

/-- Lemma 4.1.5 (zero is not positive). -/
theorem Int.not_pos_zero (x:Int) : x = 0 ∧ x.IsPos → False := by
  rintro ⟨ rfl, ⟨ n, _, _ ⟩ ⟩; simp_all [←natCast_ofNat]

/-- Lemma 4.1.5 (zero is not negative). -/
theorem Int.not_neg_zero (x:Int) : x = 0 ∧ x.IsNeg → False := by
  rintro ⟨ rfl, ⟨ n, _, hn ⟩ ⟩; simp_rw [←natCast_ofNat, natCast_eq, neg_eq, eq] at hn
  linarith

/-- Lemma 4.1.5 (positive and negative are disjoint). -/
theorem Int.not_pos_neg (x:Int) : x.IsPos ∧ x.IsNeg → False := by
  rintro ⟨ ⟨ n, _, rfl ⟩, ⟨ m, _, hm ⟩ ⟩; simp_rw [natCast_eq, neg_eq, eq] at hm
  linarith

/-- Proposition 4.1.6 (laws of algebra, additive group) / Exercise 4.1.4 -/
instance Int.instAddGroup : AddGroup Int :=
  AddGroup.ofLeftAxioms (by
    intro a b c
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb]
    have:=Int.eq_diff c
    choose cp cq hc using this
    rw [hc,Int.add_eq,Int.add_eq,Int.add_eq,Int.add_eq,Nat.add_assoc,Nat.add_assoc]
  ) (by
    intro a
    change 0——0+a=a
    have:=Int.eq_diff a
    choose p q ha using this
    rw [ha,Int.add_eq,Nat.zero_add,Nat.zero_add]
  ) (by
    intro a
    have:=Int.eq_diff a
    choose p q ha using this
    rw [ha,neg_eq,Int.add_eq,Nat.add_comm]
    change ?_=0——0
    rw [Int.eq,Nat.add_zero,Nat.zero_add]
  )

/-- Proposition 4.1.6 (laws of algebra, additive commutative group) / Exercise 4.1.4 -/
instance Int.instAddCommGroup : AddCommGroup Int where
  add_comm := by
    intro a b
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb,Int.add_eq,Int.add_eq,Nat.add_comm,Nat.add_comm aq]

/-- Proposition 4.1.6 (laws of algebra, commutative monoid) / Exercise 4.1.4 -/
instance Int.instCommMonoid : CommMonoid Int where
  mul_comm := by
    intro a b
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb,Int.mul_eq,mul_eq,Nat.mul_comm,Nat.mul_comm aq,Nat.mul_comm ap,Nat.mul_comm aq,Nat.add_comm (bq*ap)]
  mul_assoc := by
    -- This proof is written to follow the structure of the original text.
    intro x y z
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, rfl ⟩ := eq_diff z
    simp_rw [mul_eq]; congr 1 <;> ring
  one_mul := by
    intro a
    change (1——0)*a=a
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha,Int.mul_eq]
    simp
  mul_one := by
    intro a
    change a*(1——0)=a
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha,Int.mul_eq]
    simp

/-- Proposition 4.1.6 (laws of algebra, commutative ring) / Exercise 4.1.4 -/
instance Int.instCommRing : CommRing Int where
  left_distrib := by
    intro a b c
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb]
    have:=Int.eq_diff c
    choose cp cq hc using this
    rw [hc]
    simp only [Int.add_eq,Int.mul_eq,Int.eq]
    ring
  right_distrib := by
    intro a b c
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb]
    have:=Int.eq_diff c
    choose cp cq hc using this
    rw [hc]
    simp only [Int.add_eq,Int.mul_eq,Int.eq]
    ring
  zero_mul := by
    intro a
    change (0——0)*a=(0——0)
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    simp [Int.mul_eq]
  mul_zero := by
    intro a
    change a*(0——0)=(0——0)
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha]
    simp [Int.mul_eq]

/-- Definition of subtraction (integers). -/
theorem Int.sub_eq (a b:Int) : a - b = a + (-b) := by rfl

theorem Int.sub_eq_formal_sub (a b:ℕ) : (a:Int) - (b:Int) = a —— b := by
  simp [natCast_eq,sub_eq,neg_eq,Int.add_eq]

/-- Proposition 4.1.8 (No zero divisors) / Exercise 4.1.5 -/
theorem Int.mul_eq_zero {a b:Int} (h: a * b = 0) : a = 0 ∨ b = 0 := by
  change a*b=((0:ℕ):Int) at h
  by_contra
  rw [not_or] at this
  have ha:=trichotomous a
  simp [this.1] at ha
  have hb:=trichotomous b
  simp [this.2] at hb
  rcases ha with ha|ha
  . choose n hn using ha
    rcases hb with hb|hb
    . choose m hm using hb
      simp only [hn.2,hm.2,natCast_eq,natCast_eq,mul_eq,eq] at h
      simp at h
      omega
    choose m hm using hb
    simp only [hn.2,hm.2,natCast_eq,natCast_eq,neg_eq,mul_eq,eq] at h
    simp at h
    omega
  choose n hn using ha
  rcases hb with hb|hb
  . choose m hm using hb
    simp only [hn.2,hm.2,natCast_eq,natCast_eq,neg_eq,mul_eq,eq] at h
    simp at h
    omega
  choose m hm using hb
  simp only [hn.2,hm.2,natCast_eq,natCast_eq,neg_eq,mul_eq,eq] at h
  simp at h
  omega

/-- Corollary 4.1.9 (Cancellation law) / Exercise 4.1.6 -/
theorem Int.mul_right_cancel₀ (a b c:Int) (h: a*c = b*c) (hc: c ≠ 0) : a = b := by
  have:=trichotomous c
  simp [hc] at this
  rcases this with hp|hn
  . choose n hn using hp
    have:c=(n——0):=by rw [hn.2,natCast_eq]
    rw [this] at h
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha] at h
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb] at h
    have:n≠0:=by omega
    simp [mul_eq,eq,←Nat.add_mul,this] at h
    rw [←eq,ha.symm,hb.symm] at h
    exact h
  choose n hn using hn
  have:c=(0——n):=by rw [hn.2,natCast_eq,neg_eq]
  rw [this] at h
  have:=Int.eq_diff a
  choose ap aq ha using this
  rw [ha] at h
  have:=Int.eq_diff b
  choose bp bq hb using this
  rw [hb] at h
  have:n≠0:=by omega
  simp [mul_eq,eq,←Nat.add_mul,this] at h
  symm at h
  rw [Nat.add_comm,Nat.add_comm aq,←eq,ha.symm,hb.symm] at h
  exact h

/-- Definition 4.1.10 (Ordering of the integers, non-strict) -/
instance Int.instLE : LE Int where
  le n m := ∃ a:ℕ, m = n + a

/-- Definition 4.1.10 (Ordering of the integers, strict) -/
instance Int.instLT : LT Int where
  lt n m := n ≤ m ∧ n ≠ m

theorem Int.le_iff (a b:Int) : a ≤ b ↔ ∃ t:ℕ, b = a + t := by rfl

theorem Int.lt_iff (a b:Int): a < b ↔ (∃ t:ℕ, b = a + t) ∧ a ≠ b := by rfl

/-- Lemma 4.1.11(a) (Properties of order) / Exercise 4.1.7 -/
theorem Int.lt_iff_exists_positive_difference (a b:Int) : a < b ↔ ∃ n:ℕ, n ≠ 0 ∧ b = a + n := by
  constructor
  . intro h
    have:=(lt_iff a b).mp h
    choose t ht using this.1
    use t
    refine ⟨?_,ht⟩
    intro h0
    simp [h0] at ht
    exact this.2 ht.symm
  intro h
  choose t ht using h
  exact (lt_iff a b).mpr ⟨by use t; exact ht.2,by
    intro h
    rw [h] at ht
    have:=ht.2
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb,natCast_eq,add_eq,eq,Nat.add_assoc,Nat.add_comm t,←Nat.add_assoc,←Nat.add_assoc] at this
    simp at this
    exact ht.1 this
  ⟩

/-- Lemma 4.1.11(b) (Addition preserves order) / Exercise 4.1.7 -/
theorem Int.add_lt_add_right {a b:Int} (c:Int) (h: a < b) : a+c < b+c := by
  have:=(lt_iff_exists_positive_difference a b).mp h
  choose n hn using this
  apply (lt_iff_exists_positive_difference (a+c) (b+c)).mpr
  use n
  refine ⟨hn.1,?_⟩
  rw [hn.2]
  ring

/-- Lemma 4.1.11(c) (Positive multiplication preserves order) / Exercise 4.1.7 -/
theorem Int.mul_lt_mul_of_pos_right {a b c:Int} (hab : a < b) (hc: 0 < c) : a*c < b*c := by
  have:=(lt_iff_exists_positive_difference a b).mp hab
  choose n hn using this
  apply (lt_iff_exists_positive_difference (a*c) (b*c)).mpr
  have:=(lt_iff_exists_positive_difference 0 c).mp hc
  choose m hm using this
  use n*m
  constructor
  . simp [hn.1,hm.1]
  have:=Int.eq_diff a
  choose ap aq ha using this
  have:=hm.2
  change c=((0:ℕ):Int)+(m:Int) at this
  simp only [hn.2,this,ha,add_eq,natCast_eq,mul_eq,eq]
  ring

/-- Lemma 4.1.11(d) (Negation reverses order, strict) / Exercise 4.1.7 -/
theorem Int.neg_gt_neg {a b:Int} (h: b < a) : -a < -b := by
  have:=(lt_iff_exists_positive_difference b a).mp h
  choose n hn using this
  apply (lt_iff_exists_positive_difference (-a) (-b)).mpr
  use n
  refine ⟨hn.1,?_⟩
  rw [hn.2]
  ring

/-- Lemma 4.1.11(d) (Negation reverses order, non-strict) / Exercise 4.1.7 -/
theorem Int.neg_ge_neg {a b:Int} (h: b ≤ a) : -a ≤ -b := by
  choose t ht using h
  apply (le_iff (-a) (-b)).mpr
  use t
  rw [ht]
  ring

/-- Lemma 4.1.11(e) (Order is transitive) / Exercise 4.1.7 -/
theorem Int.lt_trans {a b c:Int} (hab: a < b) (hbc: b < c) : a < c := by
  have:=(lt_iff_exists_positive_difference a b).mp hab
  choose n hn using this
  have:=(lt_iff_exists_positive_difference b c).mp hbc
  choose m hm using this
  apply (lt_iff_exists_positive_difference (a) (c)).mpr
  use n+m
  constructor
  . omega
  simp [hm.2,hn.2,add_assoc,natCast_eq,add_eq]

/-- Lemma 4.1.11(f) (Order trichotomy, trichotomy) / Exercise 4.1.7 -/
theorem Int.trichotomous' (a b:Int) : a > b ∨ a < b ∨ a = b := by
  have:=trichotomous (a-b)
  rcases this with h|h|h
  . change a-b=((0:ℕ):Int) at h
    have:=Int.eq_diff a
    choose ap aq ha using this
    rw [ha] at h
    have:=Int.eq_diff b
    choose bp bq hb using this
    rw [hb] at h
    rw [sub_eq,neg_eq,add_eq,natCast_eq,eq] at h
    simp at h
    rw [add_comm aq,←eq,ha.symm,hb.symm] at h
    tauto
  . choose n hn using h
    have:a>b:=by
      rw [gt_iff_lt]
      apply (lt_iff_exists_positive_difference (b) (a)).mpr
      use n
      constructor
      . omega
      rw [hn.2.symm]
      ring
    tauto
  . choose n hn using h
    have:a<b:=by
      apply (lt_iff_exists_positive_difference (a) (b)).mpr
      use n
      constructor
      . omega
      change b=a-(-(n:Int))
      rw [hn.2.symm]
      ring
    tauto

/-- Lemma 4.1.11(f) (Order trichotomy, greater vs less) / Exercise 4.1.7 -/
theorem Int.not_gt_and_lt (a b:Int) : ¬ (a > b ∧ a < b):= by
  by_contra h
  have:=h.1
  rw [gt_iff_lt] at this
  have:=(lt_iff_exists_positive_difference b a).mp this
  choose n hn using this
  have:=(lt_iff_exists_positive_difference a b).mp h.2
  choose m hm using this
  rw [hn.2] at hm
  have:=hm.2
  rw [add_assoc,natCast_eq,natCast_eq,add_eq] at this
  simp at this
  change ?_=0——0 at this
  simp [eq] at this
  tauto

/-- Lemma 4.1.11(f) (Order trichotomy, greater vs equal) / Exercise 4.1.7 -/
theorem Int.not_gt_and_eq (a b:Int) : ¬ (a > b ∧ a = b):= by
  by_contra h
  have:=h.1
  rw [gt_iff_lt] at this
  have:=(lt_iff_exists_positive_difference b a).mp this
  choose n hn using this
  rw [h.2] at hn
  have:=hn.2
  simp at this
  change ?_=((0:ℕ):Int) at this
  simp only [natCast_eq,eq] at this
  simp at this
  tauto

/-- Lemma 4.1.11(f) (Order trichotomy, less vs equal) / Exercise 4.1.7 -/
theorem Int.not_lt_and_eq (a b:Int) : ¬ (a < b ∧ a = b):= by
  by_contra h
  have:=h.1
  have:=(lt_iff_exists_positive_difference a b).mp this
  choose n hn using this
  rw [h.2] at hn
  have:=hn.2
  simp at this
  change ?_=((0:ℕ):Int) at this
  simp only [natCast_eq,eq] at this
  simp at this
  tauto

/-- (Not from textbook) Establish the decidability of this order. -/
instance Int.decidableRel : DecidableRel (· ≤ · : Int → Int → Prop) := by
  intro n m
  have : ∀ (n:PreInt) (m: PreInt),
      Decidable (Quotient.mk PreInt.instSetoid n ≤ Quotient.mk PreInt.instSetoid m) := by
    intro ⟨ a,b ⟩ ⟨ c,d ⟩
    change Decidable (a —— b ≤ c —— d)
    cases (a + d).decLe (b + c) with
      | isTrue h =>
        apply isTrue
        choose n hn using le_iff_exists_add.mp h
        use n
        rw [natCast_eq,add_eq,eq,Nat.add_assoc,Nat.add_comm n,Nat.add_zero,←Nat.add_assoc,hn.symm,Nat.add_comm]
      | isFalse h =>
        apply isFalse
        rw [not_le] at h
        choose n hn using lt_iff_exists_add.mp h
        by_contra
        choose m hm using this
        rw [natCast_eq,add_eq,eq,Nat.add_zero,Nat.add_assoc,Nat.add_comm m,←Nat.add_assoc,hn.2,Nat.add_comm,Nat.add_assoc] at hm
        simp at hm
        omega
  exact Quotient.recOnSubsingleton₂ n m this

/-- (Not from textbook) 0 is the only additive identity -/
lemma Int.is_additive_identity_iff_eq_0 (b : Int) : (∀ a, a = a + b) ↔ b = 0 := by
  constructor
  . intro h
    have:=h (-b)
    simp at this
    tauto
  intro h
  simp [h]

/-- (Not from textbook) Int has the structure of a linear ordering. -/
instance Int.instLinearOrder : LinearOrder Int where
  le_refl :=by
    intro a
    use 0
    simp
  le_trans :=by
    intro a b c hab hbc
    choose n hn using hab
    choose m hm using hbc
    use n+m
    rw [hm,hn,add_assoc]
    simp only [natCast_eq,add_eq]
  lt_iff_le_not_ge :=by
    intro a b
    constructor
    . intro h
      refine ⟨by choose h _ using h;exact h,?_⟩
      by_contra
      choose n hn using this
      have:=(lt_iff_exists_positive_difference a b).mp h
      choose m hm using this
      rw [hm.2,add_assoc] at hn
      simp [natCast_eq,add_eq] at hn
      change ?_=0——0 at hn
      simp [eq] at hn
      tauto
    intro h
    choose n hn using h.1
    apply (lt_iff_exists_positive_difference a b).mpr
    use n
    refine ⟨?_,hn⟩
    by_contra
    simp [this] at hn
    have:b≤a:=by rw [hn]; use 0; simp
    tauto
  le_antisymm :=by
    intro a b hab hba
    choose n hn using hab
    choose m hm using hba
    rw [hm,add_assoc] at hn
    simp at hn
    change ?_=((0:ℕ):Int) at hn
    simp only [natCast_eq,add_eq,eq] at hn
    simp at hn
    rw [hn.1] at hm
    simp at hm
    exact hm
  le_total :=by
    intro a b
    have:=trichotomous' a b
    rcases this with h|h|h
    . rw [gt_iff_lt] at h
      choose h _ using h
      right
      exact h
    . choose h _ using h
      left
      exact h
    . rw [h]
      simp
      use 0
      simp
  toDecidableLE := decidableRel

/-- Exercise 4.1.3 -/
theorem Int.neg_one_mul (a:Int) : -1 * a = -a := by
  change (0——1)*a=-a
  have:=Int.eq_diff a
  choose ap aq ha using this
  rw [ha,neg_eq,mul_eq,eq]
  ring

/-- Exercise 4.1.8 -/
theorem Int.no_induction : ∃ P: Int → Prop, (P 0 ∧ ∀ n, P n → P (n+1)) ∧ ¬ ∀ n, P n := by
  let P:Int→Prop:=by
    intro n
    exact 0≤n
  use P
  constructor
  . constructor
    . simp [P]
    intro n ih
    simp [P] at ih
    simp [P]
    choose m hm using ih
    use m+1
    rw [hm]
    simp
  rw [not_forall]
  use -1
  simp [P]
  apply (lt_iff_exists_positive_difference (-1) 0).mpr
  use 1
  simp

/-- A nonnegative number squared is nonnegative. This is a special case of 4.1.9 that's useful for proving the general case. -/
lemma Int.sq_nonneg_of_pos (n:Int) (h: 0 ≤ n) : 0 ≤ n*n := by
  have:∀n:ℕ,0≤(n:Int)*(n:Int):=by
    intro n
    use n*n
    simp only [natCast_eq,mul_eq]
    simp
  choose m hm using h
  have:=this m
  simp at hm
  simp [hm,this]

/-- Exercise 4.1.9. The square of any integer is nonnegative. -/
theorem Int.sq_nonneg (n:Int) : 0 ≤ n*n := by
  by_cases h:0≤n
  . exact sq_nonneg_of_pos n h
  simp at h
  have h:-n>0:=neg_gt_neg h
  have:-n*-n=n*n:=by
    have:=Int.eq_diff n
    choose ap aq ha using this
    simp only [ha,neg_eq,mul_eq,eq]
    ring
  rw [this.symm]
  exact sq_nonneg_of_pos (-n) (h.le)

/-- Exercise 4.1.9 -/
theorem Int.sq_nonneg' (n:Int) : ∃ (m:Nat), n*n = m := by
  by_cases h:0≤n
  . choose m hm using h
    simp at hm
    rw [hm]
    use m*m
    simp only [natCast_eq,mul_eq,eq]
    ring
  simp at h
  have h:-n>0:=neg_gt_neg h
  choose m hm using h.le
  simp at hm
  use m*m
  have:-n*-n=n*n:=by
    have:=Int.eq_diff n
    choose ap aq ha using this
    simp only [ha,neg_eq,mul_eq,eq]
    ring
  simp only [this.symm,hm,natCast_eq,mul_eq,eq]
  ring

/--
  Not in textbook: create an equivalence between {name}`Int` and {lean}`ℤ`.
  This requires some familiarity with the API for Mathlib's version of the integers.
-/
abbrev Int.equivInt : Int ≃ ℤ where
  toFun := Quotient.lift (fun ⟨ a, b ⟩ ↦ a - b) (by
    intro a b h
    simp only
    apply add_right_injective (a.subtrahend:ℤ)
    simp
    rw [←add_sub_assoc,add_comm,]
    have:=h.symm
    have:=congrArg (fun x:ℕ↦(x:ℤ)) this
    simp at this
    rw [this]
    simp
  )
  invFun :=by
    intro z
    by_cases hz:0≤z
    . exact Quotient.mk PreInt.instSetoid ⟨z.toNat,0⟩
    exact Quotient.mk PreInt.instSetoid ⟨0,(-z).toNat⟩
  left_inv n :=by
    refine Quotient.inductionOn n ?_
    intro n
    rcases n with ⟨a,b⟩
    simp
    by_cases h:b≤a
    . simp [h]
      rw [eq]
      omega
    simp [h]
    rw [eq]
    omega
  right_inv n :=by
    simp
    by_cases h:0≤n
    . simp [h]
    simp [h]
    omega

/-- Not in textbook: equivalence preserves order and ring operations -/
abbrev Int.equivInt_ordered_ring : Int ≃+*o ℤ where
  toEquiv := equivInt
  map_add' := by
    intro x y
    refine Quotient.inductionOn x ?_
    intro x
    rcases x with ⟨a,b⟩
    refine Quotient.inductionOn y ?_
    intro y
    rcases y with ⟨c,d⟩
    rw [add_eq]
    simp
    ring
  map_mul' := by
    intro x y
    refine Quotient.inductionOn x ?_
    intro x
    rcases x with ⟨a,b⟩
    refine Quotient.inductionOn y ?_
    intro y
    rcases y with ⟨c,d⟩
    rw [mul_eq]
    simp
    ring
  map_le_map_iff' := by
    intro x y
    refine Quotient.inductionOn x ?_
    intro x
    rcases x with ⟨a,b⟩
    refine Quotient.inductionOn y ?_
    intro y
    rcases y with ⟨c,d⟩
    constructor
    . intro h
      simp only [Quotient.lift_mk] at h
      have:((a+d):ℤ)≤((c+b):ℤ):=by omega
      choose n hn using Int.le.dest this
      have hn:=by exact_mod_cast hn
      use n
      rw [natCast_eq,add_eq,eq]
      simp [hn.symm]
      ring
    intro h
    choose n hn using h
    rw [natCast_eq,add_eq,eq] at hn
    simp at hn
    have hn:=congrArg (fun x:ℕ↦(x:ℤ)) hn
    simp at hn
    simp only [Quotient.lift_mk]
    omega

end Section_4_1
