import Mathlib.Tactic
import Analysis.Section_5_6

/-!
# Analysis I, Chapter 5 epilogue: Isomorphism with the Mathlib real numbers

In this (technical) epilogue, we show that the "Chapter 5" real numbers {name}`Chapter5.Real` are
isomorphic in various standard senses to the standard real numbers {lean}`ℝ`.  This we do by matching
both structures with Dedekind cuts of the (Mathlib) rational numbers {lean}`ℚ`.

From this point onwards, {name}`Chapter5.Real` will be deprecated, and we will use the standard real
numbers {lean}`ℝ` instead.  In particular, one should use the full Mathlib API for {lean}`ℝ` for all
subsequent chapters, in lieu of the {name}`Chapter5.Real` API.

Filling the {syntax term}`sorry`s here requires both the {name}`Chapter5.Real` API and the Mathlib API for the standard
real numbers {lean}`ℝ`.  As such, they are excellent exercises to prepare you for the aforementioned
transition.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5


@[ext]
structure DedekindCut where
  E : Set ℚ
  nonempty : E.Nonempty
  bounded : BddAbove E
  lower: IsLowerSet E
  nomax : ∀ q ∈ E, ∃ r ∈ E, r > q

theorem isLowerSet_iff (E: Set ℚ) : IsLowerSet E ↔ ∀ q r, r < q → q ∈ E → r ∈ E :=
  isLowerSet_iff_forall_lt

abbrev Real.toSet_Rat (x:Real) : Set ℚ := { q | (q:Real) < x }

lemma Real.toSet_Rat_nonempty (x:Real) : x.toSet_Rat.Nonempty := by
  have:=rat_between (show x-1<x by linarith)
  choose q hq using this
  use q
  simp [hq]

lemma Real.toSet_Rat_bounded (x:Real) : BddAbove x.toSet_Rat := by
  have:=rat_between (show x<x+1 by linarith)
  choose q hq using this
  use q
  intro a ha
  simp at ha
  have:=lt_trans ha hq.1
  simp at this
  exact this.le

lemma Real.toSet_Rat_lower (x:Real) : IsLowerSet x.toSet_Rat := by
  intro q r hrq hq
  simp at hq
  have:r<x:=by
    have:(r:Real)≤q:=mod_cast hrq
    linarith
  simp [this]

lemma Real.toSet_Rat_nomax {x:Real} : ∀ q ∈ x.toSet_Rat, ∃ r ∈ x.toSet_Rat, r > q := by
  intro q hq
  simp at hq
  have:=rat_between hq
  choose r hr using this
  use r
  simp [hr]
  exact_mod_cast hr.1

abbrev Real.toCut (x:Real) : DedekindCut :=
 {
   E := x.toSet_Rat
   nonempty := x.toSet_Rat_nonempty
   bounded := x.toSet_Rat_bounded
   lower := x.toSet_Rat_lower
   nomax := x.toSet_Rat_nomax
 }

abbrev DedekindCut.toSet_Real (c: DedekindCut) : Set Real := (fun (q:ℚ) ↦ (q:Real)) '' c.E

lemma DedekindCut.toSet_Real_nonempty (c: DedekindCut) : c.toSet_Real.Nonempty := by
  use c.nonempty.choose
  simp
  exact c.nonempty.choose_spec

lemma DedekindCut.toSet_Real_bounded (c: DedekindCut) : BddAbove c.toSet_Real := by
  use c.bounded.choose
  intro a ha
  simp at ha
  choose x hx using ha
  have:=c.bounded.choose_spec
  simp [upperBounds] at this
  have:=this hx.1
  have:(x:Real)≤c.bounded.choose:=mod_cast this
  rw [hx.2] at this
  exact this

noncomputable abbrev DedekindCut.toReal (c: DedekindCut) : Real := sSup c.toSet_Real

lemma DedekindCut.toReal_isLUB (c: DedekindCut) : IsLUB c.toSet_Real c.toReal :=
  ExtendedReal.sSup_of_bounded c.toSet_Real_nonempty c.toSet_Real_bounded

noncomputable abbrev Real.equivCut : Real ≃ DedekindCut where
  toFun := toCut
  invFun := DedekindCut.toReal
  left_inv x := by
    have:=DedekindCut.toReal_isLUB x.toCut
    have hx:IsLUB x.toCut.toSet_Real x:=by
      simp [IsLUB,IsLeast]
      constructor
      . intro a ha
        simp at ha
        choose q hq using ha
        rw [hq.2] at hq
        exact hq.1.le
      intro y hy
      simp [upperBounds] at hy
      by_contra h
      simp at h
      choose q hq using rat_between h
      have hy:=hy q hq.2
      linarith
    exact Real.LUB_unique this hx
  right_inv c := by
    have hx:=DedekindCut.toReal_isLUB c
    set x:=c.toReal
    simp [IsLUB,IsLeast] at hx
    ext a
    constructor
    . intro h
      simp at h
      by_contra
      have:(a:Real)∈upperBounds c.toSet_Real:=by
        simp [DedekindCut.toSet_Real]
        intro b hb
        simp at hb
        choose y hy using hb
        by_contra
        simp at this
        rw [hy.2.symm] at this
        simp at this
        have:=c.lower this.le hy.1
        tauto
      have:=hx.2 this
      linarith
    intro h
    simp
    have:=c.nomax _ h
    choose r hr using this
    have:=hx.1 (show (r:Real)∈c.toSet_Real by simp [hr])
    have:(a:Real)<r:=mod_cast hr.2
    linarith

end Chapter5

/-- Now to develop analogous results for the Mathlib reals. -/

abbrev Real.toSet_Rat (x:ℝ) : Set ℚ := { q | (q:ℝ) < x }

lemma Real.toSet_Rat_nonempty (x:ℝ) : x.toSet_Rat.Nonempty := by
  use (Int.floor x)-1
  simp
  have:=Int.floor_le x
  linarith

lemma Real.toSet_Rat_bounded (x:ℝ) : BddAbove x.toSet_Rat := by
  use Int.ceil x
  intro q hq
  simp at hq
  have:=Int.le_ceil x
  have:(q:ℝ)≤Int.ceil x:=by linarith
  exact_mod_cast this

lemma Real.toSet_Rat_lower (x:ℝ) : IsLowerSet x.toSet_Rat := by
  intro q r hrq hq
  simp at hq
  simp
  have:(r:ℝ)≤q:=mod_cast hrq
  linarith

lemma Real.toSet_Rat_nomax (x:ℝ) : ∀ q ∈ x.toSet_Rat, ∃ r ∈ x.toSet_Rat, r > q := by
  intro q hq
  simp at hq
  have:=exists_rat_btwn hq
  choose r hr using this
  use r
  simp [hr]
  exact_mod_cast hr.1

abbrev Real.toCut (x:ℝ) : Chapter5.DedekindCut :=
 {
   E := x.toSet_Rat
   nonempty := x.toSet_Rat_nonempty
   bounded := x.toSet_Rat_bounded
   lower := x.toSet_Rat_lower
   nomax := x.toSet_Rat_nomax
 }

namespace Chapter5

abbrev DedekindCut.toSet_R (c: DedekindCut) : Set ℝ := (fun (q:ℚ) ↦ (q:ℝ)) '' c.E

lemma DedekindCut.toSet_R_nonempty (c: DedekindCut) : c.toSet_R.Nonempty := by
  have hx:=c.nonempty.choose_spec
  set x:=c.nonempty.choose
  use x
  simp [hx]

lemma DedekindCut.toSet_R_bounded (c: DedekindCut) : BddAbove c.toSet_R := by
  have hx:=c.bounded.choose_spec
  set x:=c.bounded.choose
  use x
  intro q hq
  simp at hq
  choose y hy using hq
  have:=hx hy.1
  have:(y:ℝ)≤x:=mod_cast this
  rw [hy.2] at this
  exact this

noncomputable abbrev DedekindCut.toR (c: DedekindCut) : ℝ := sSup c.toSet_R

lemma DedekindCut.toR_isLUB (c: DedekindCut) : IsLUB c.toSet_R c.toR :=
  isLUB_csSup c.toSet_R_nonempty c.toSet_R_bounded

end Chapter5

noncomputable abbrev Real.equivCut : ℝ ≃ Chapter5.DedekindCut where
  toFun := _root_.Real.toCut
  invFun := Chapter5.DedekindCut.toR
  left_inv x := by
    have:=Chapter5.DedekindCut.toR_isLUB x.toCut
    have hx:IsLUB x.toCut.toSet_R x:=by
      simp [IsLUB,IsLeast]
      constructor
      . intro a ha
        simp at ha
        choose q hq using ha
        rw [hq.2] at hq
        exact hq.1.le
      intro y hy
      simp [upperBounds] at hy
      by_contra h
      simp at h
      choose q hq using exists_rat_btwn h
      have hy:=hy q hq.2
      linarith
    exact IsLUB.unique this hx
  right_inv c := by
    have hx:=Chapter5.DedekindCut.toR_isLUB c
    set x:=c.toReal
    simp [IsLUB,IsLeast] at hx
    ext a
    constructor
    . intro h
      simp at h
      by_contra
      have:(a:ℝ)∈upperBounds c.toSet_R:=by
        simp [Chapter5.DedekindCut.toSet_R]
        intro b hb
        simp at hb
        choose y hy using hb
        by_contra
        simp at this
        rw [hy.2.symm] at this
        simp at this
        have:=c.lower this.le hy.1
        tauto
      have:=hx.2 this
      linarith
    intro h
    simp
    have:=c.nomax _ h
    choose r hr using this
    have:=hx.1 (show (r:ℝ)∈c.toSet_R by simp [hr])
    have:(a:ℝ)<r:=mod_cast hr.2
    linarith

namespace Chapter5

/-- The isomorphism between the {name}`Chapter5.Real` numbers and the Mathlib reals. -/
noncomputable abbrev Real.equivR : Real ≃ ℝ := Real.equivCut.trans _root_.Real.equivCut.symm

lemma Real.equivR_iff (x : Real) (y : ℝ) : y = Real.equivR x ↔ y.toCut = x.toCut := by
  simp only [equivR, Equiv.trans_apply, ←Equiv.apply_eq_iff_eq_symm_apply]
  rfl

-- In order to use this definition, we need some machinery
-----

-- We start by showing it works for ratCasts
theorem Real.equivR_ratCast {q: ℚ} : equivR q = (q: ℝ) := by
  symm
  apply (equivR_iff q q).mpr
  ext r
  simp

lemma Real.equivR_nat {n: ℕ} : equivR n = (n: ℝ) := equivR_ratCast
lemma Real.equivR_int {n: ℤ} : equivR n = (n: ℝ) := equivR_ratCast

----

-- We then want to set up a way to convert from the Real `LIM` to the ℝ `Real.mk`
-- To do this we need a few things:

-- Convertion between the notions of Cauchy Sequences
theorem Sequence.IsCauchy.to_IsCauSeq {a: ℕ → ℚ} (ha: IsCauchy a) : IsCauSeq _root_.abs a := by
  intro ε hε
  have:=ha (ε/2) (by simp[hε])
  choose i hi using this
  simp at hi
  lift i to ℕ using hi.1
  simp at hi
  use i
  intro j hj
  have:=hi i (by simp) j (by simp [hj])
  simp [hj,Rat.Close] at this
  rw [abs_sub_comm] at this
  linarith

-- Convertion of an `IsCauchy` to a `CauSeq`
abbrev Sequence.IsCauchy.CauSeq {a: ℕ → ℚ} : (ha: IsCauchy a) → CauSeq ℚ _root_.abs :=
  (⟨a, ·.to_IsCauSeq⟩)

-- We then set up the conversion from Sequence.Equiv to CauSeq.LimZero because
-- it is the equivalence relation
example {a b: CauSeq ℚ abs} : a ≈ b ↔ CauSeq.LimZero (a - b) := by rfl

theorem Sequence.Equiv.LimZero {a b: ℕ → ℚ} (ha: IsCauchy a) (hb: IsCauchy b) (h:Equiv a b)
  : CauSeq.LimZero (ha.CauSeq - hb.CauSeq) := by
  intro ε hε
  rw [equiv_iff] at h
  have:=h (ε/2) (by simp [hε])
  choose i hi using this
  use i
  intro j hj
  have hi:=hi j hj
  simp
  linarith

-- We can now use it to convert between different functions in Real.mk
theorem Real.mk_eq_mk {a b: ℕ → ℚ} (ha : Sequence.IsCauchy a) (hb : Sequence.IsCauchy b) (hab: Sequence.Equiv a b)
  : Real.mk ha.CauSeq = Real.mk hb.CauSeq := Real.mk_eq.mpr (hab.LimZero ha hb)

-- Both directions of the equivalence
theorem Sequence.Equiv_iff_LimZero {a b: ℕ → ℚ} (ha: IsCauchy a) (hb: IsCauchy b)
  : Equiv a b ↔ CauSeq.LimZero (ha.CauSeq - hb.CauSeq) := by
    refine ⟨(·.LimZero ha hb), ?_⟩
    intro h
    rw [equiv_iff]
    intro ε hε
    have h:=h ε hε
    choose i hi using h
    use i
    intro j hj
    have:=hi j hj
    simp at this
    exact this.le

----
-- We create some cauchy sequences with useful properties

-- We show that for any sequence, it will eventually be arbitrarily close to its LIM
open Real in
theorem Sequence.difference_approaches_zero {a: ℕ → ℚ} (ha: Sequence.IsCauchy a) :
  ∀ε > 0, ∃N, ∀n ≥ N, |LIM a - a n| ≤ (ε: ℚ) := by
  intro ε hε
  have hεR:(ε:Real)>0:=mod_cast hε
  choose lb hlb using rat_between (show (LIM a)-ε<LIM a by linarith)
  have hlimL:=LIM_add ha (IsCauchy.neg (IsCauchy.const lb))
  have hL:=IsCauchy.add ha (IsCauchy.neg (IsCauchy.const lb))
  rw [←neg_LIM (IsCauchy.const lb),←ratCast_def,←sub_eq_add_neg] at hlimL
  rw [show a+(-fun x↦lb)=a-fun x↦lb by ring] at hlimL hL
  set L:ℕ→ℚ:=a-(fun n↦lb)
  have hL0:(LIM L).IsPos:=by
    rw [isPos_iff]
    linarith
  choose b hb using hL0
  have hLb:=hb.2.2
  rw [LIM_eq_LIM hL hb.2.1,equiv_iff] at hLb
  choose blb hblb using hb.1
  have hLb:=hLb (blb/2) (by simp [hblb.1])
  choose N hN using hLb
  choose ub hub using rat_between (show LIM a<(LIM a)+ε by linarith)
  have hlimU:=LIM_add (IsCauchy.const ub) (IsCauchy.neg ha)
  have hU:=IsCauchy.add (IsCauchy.const ub) (IsCauchy.neg ha)
  rw [←ratCast_def,←neg_LIM ha,←sub_eq_add_neg] at hlimU
  rw [show (fun x↦ub)+(-a)=(fun x↦ub)-a by ext x; simp; ring] at hlimU hU
  set U:ℕ→ℚ:=(fun n↦ub)-a
  have hU0:(LIM U).IsPos:=by
    rw [isPos_iff]
    linarith
  choose c hc using hU0
  have hUc:=hc.2.2
  rw [LIM_eq_LIM hU hc.2.1,equiv_iff] at hUc
  choose clb hclb using hc.1
  have hUc:=hUc (clb/2) (by simp [hclb.1])
  choose M hM using hUc
  use max N M
  intro n hn
  simp at hn
  have hN:=hN n hn.1
  have hM:=hM n hn.2
  have hbn:=hblb.2 n
  have hcn:=hclb.2 n
  have hLn:L n>0:=by
    by_contra h
    simp at h
    have:L n-b n≤-blb:=by linarith
    have:|L n-b n|≥blb:=by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  simp [L] at hLn
  have hLn:(lb:Real)<a n:=mod_cast hLn
  have hUn:U n>0:=by
    by_contra h
    simp at h
    have:U n-c n≤-clb:=by linarith
    have:|U n-c n|≥clb:=by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  simp [U] at hUn
  have hUn:(a n:Real)<ub:=mod_cast hUn
  rw [abs_le]
  constructor
  . linarith
  linarith

lemma exists_nat_ge {x:ℚ} (hx:x>0):∃n:ℕ,(n:ℤ)≥x:=by
  set y:=Int.ceil x
  have:y≥0:=by
    have:=Int.le_ceil x
    have:(y:ℚ)≥0:=by linarith
    exact_mod_cast this
  use y.toNat
  have:=Int.toNat_of_nonneg this
  rw [this]
  have:=Int.le_ceil x
  linarith

-- There exists a Cauchy sequence entirely above the LIM
theorem Real.exists_equiv_above {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : ∃(b: ℕ → ℚ), Sequence.IsCauchy b ∧ Sequence.Equiv a b ∧ ∀n, LIM a ≤ b n := by
  have hn(n:ℕ):LIM a<(LIM a)+1/(n+1):=by
    simp
    linarith
  let b:ℕ→ℚ:=fun n↦
    (rat_between (hn n)).choose
  have hub{N n:ℕ} (h:N≤n):b n<(LIM a)+1/(N+1):=by
    have:=(rat_between (hn n)).choose_spec
    simp only [b]
    set x:=(rat_between (hn n)).choose
    have:1/(n+1:Real)≤1/(N+1):=by
      field_simp
      simp [h]
    linarith
  have hlb(n:ℕ):b n>LIM a:=by
    simp only [b]
    exact (rat_between (hn n)).choose_spec.1
  have hb:(b:Sequence).IsCauchy:=by
    intro ε hε
    choose N hN using exists_nat_ge (show 1/ε>0 by simp [hε])
    field_simp at hN
    simp at hN
    have hNε:1/(N+1:ℚ)≤ε:=by
      field_simp
      rw [add_mul,mul_comm]
      linarith
    use N
    simp
    intro x hx y hy
    simp at hx hy
    lift x to ℕ using (by linarith)
    lift y to ℕ using (by linarith)
    simp at hx hy
    simp [hx,hy,Rat.Close]
    rw [abs_le]
    constructor
    . have:=hlb x
      have:=hub hy
      have:(b x:Real)-b y> -(1/(N+1)):=by linarith
      rw [show (b x:Real)-b y=(b x-b y:ℚ) by simp,show (N:Real)=(N:ℚ) by simp] at this
      have:b x-b y> -(1/(N+1:ℚ)):=mod_cast this
      linarith
    have:=hub hx
    have:=hlb y
    have:(b x:Real)-b y<(1/(N+1)):=by linarith
    rw [show (b x:Real)-b y=(b x-b y:ℚ) by simp,show (N:Real)=(N:ℚ) by simp] at this
    have:b x-b y<(1/(N+1:ℚ)):=mod_cast this
    linarith
  refine ⟨b,hb,?_⟩
  constructor
  . rw [Sequence.equiv_iff]
    intro ε hε
    choose N hN using Sequence.difference_approaches_zero ha (ε/2) (by simp [hε])
    choose M hM using exists_nat_ge (show 2/ε>0 by simp [hε])
    field_simp at hM
    simp at hM
    use max N M
    intro n hn
    simp at hn
    have hN:=hN n hn.1
    simp at hN
    have:|b n-LIM a|≤ε/2:=by
      have:=hlb n
      rw [abs_of_nonneg (by linarith)]
      have:=hub hn.2
      have:1/(M+1)≤ε/2:=by
        field_simp
        rw [add_mul,one_mul]
        linarith
      have:1/((M:ℚ)+1)≤(ε:Real)/2:=mod_cast this
      simp only [Rat.cast_natCast] at this
      linarith
    have:=abs_add_le (LIM a-a n) (b n-LIM a)
    simp at this
    have:|(b n:Real)-a n|≤ε:=by linarith
    rw [show (b n:Real)-a n=(b n-a n:ℚ) by simp,
      show |((b n-a n:ℚ):Real)|=((|b n-a n|:ℚ):Real) by simp,
      abs_sub_comm] at this
    exact_mod_cast this
  intro n
  exact (hlb n).le

-- There exists a Cauchy sequence entirely below the LIM
theorem Real.exists_equiv_below {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : ∃(b: ℕ → ℚ), Sequence.IsCauchy b ∧ Sequence.Equiv a b ∧ ∀n, b n ≤ LIM a := by
  have hn(n:ℕ):LIM a-1/(n+1)<(LIM a):=by
    simp
    linarith
  let b:ℕ→ℚ:=fun n↦
    (rat_between (hn n)).choose
  have hlb{N n:ℕ} (h:N≤n):b n>(LIM a)-1/(N+1):=by
    have:=(rat_between (hn n)).choose_spec
    simp only [b]
    set x:=(rat_between (hn n)).choose
    have:1/(n+1:Real)≤1/(N+1):=by
      field_simp
      simp [h]
    linarith
  have hub(n:ℕ):b n<LIM a:=by
    simp only [b]
    exact (rat_between (hn n)).choose_spec.2
  have hb:(b:Sequence).IsCauchy:=by
    intro ε hε
    choose N hN using exists_nat_ge (show 1/ε>0 by simp [hε])
    field_simp at hN
    simp at hN
    have hNε:1/(N+1:ℚ)≤ε:=by
      field_simp
      rw [add_mul,mul_comm]
      linarith
    use N
    simp
    intro x hx y hy
    simp at hx hy
    lift x to ℕ using (by linarith)
    lift y to ℕ using (by linarith)
    simp at hx hy
    simp [hx,hy,Rat.Close]
    rw [abs_le]
    constructor
    . have:=hlb hx
      have:=hub y
      have:(b x:Real)-b y> -(1/(N+1)):=by linarith
      rw [show (b x:Real)-b y=(b x-b y:ℚ) by simp,show (N:Real)=(N:ℚ) by simp] at this
      have:b x-b y> -(1/(N+1:ℚ)):=mod_cast this
      linarith
    have:=hub x
    have:=hlb hy
    have:(b x:Real)-b y<(1/(N+1)):=by linarith
    rw [show (b x:Real)-b y=(b x-b y:ℚ) by simp,show (N:Real)=(N:ℚ) by simp] at this
    have:b x-b y<(1/(N+1:ℚ)):=mod_cast this
    linarith
  refine ⟨b,hb,?_⟩
  constructor
  . rw [Sequence.equiv_iff]
    intro ε hε
    choose N hN using Sequence.difference_approaches_zero ha (ε/2) (by simp [hε])
    choose M hM using exists_nat_ge (show 2/ε>0 by simp [hε])
    field_simp at hM
    simp at hM
    use max N M
    intro n hn
    simp at hn
    have hN:=hN n hn.1
    simp at hN
    have:|b n-LIM a|≤ε/2:=by
      have:=hub n
      rw [abs_of_nonpos (by linarith)]
      have:=hlb hn.2
      have:1/(M+1)≤ε/2:=by
        field_simp
        rw [add_mul,one_mul]
        linarith
      have:1/((M:ℚ)+1)≤(ε:Real)/2:=mod_cast this
      simp only [Rat.cast_natCast] at this
      linarith
    have:=abs_add_le (LIM a-a n) (b n-LIM a)
    simp at this
    have:|(b n:Real)-a n|≤ε:=by linarith
    rw [show (b n:Real)-a n=(b n-a n:ℚ) by simp,
      show |((b n-a n:ℚ):Real)|=((|b n-a n|:ℚ):Real) by simp,
      abs_sub_comm] at this
    exact_mod_cast this
  intro n
  exact (hub n).le

----

-- useful theorems for the following proof
#check Real.mk_le
#check Real.mk_le_of_forall_le
#check Real.mk_const

-- Transform a `Real` to an `ℝ` by going through Cauchy Sequences
-- we can use the conversion of Real.mk_eq to use different sequences to show different parts
theorem Real.equivR_eq' {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : (LIM a).equivR = Real.mk ha.CauSeq := by
    by_cases hq: ∃(q: ℚ), q = LIM a
    · choose q hq using hq
      rw [hq.symm,equivR_ratCast,←Real.mk_const]
      rw [Real.ratCast_def,LIM_eq_LIM (Sequence.IsCauchy.const q) ha] at hq
      exact Real.mk_eq_mk (Sequence.IsCauchy.const q) ha hq
    show sSup (Rat.cast '' (LIM a).toSet_Rat) = _
    refine IsLUB.csSup_eq ⟨?_, ?_⟩ (Set.Nonempty.image _ <| Real.toSet_Rat_nonempty _)
    · -- show that `Real.mk ha.CauSeq` is an upper bound
      intro _ hy
      obtain ⟨y, hy, h⟩ := Set.mem_image _ _ _ |>.mp hy
      rw [← h, show (y: ℝ) = Real.mk (CauSeq.const _ y) from rfl]
      apply Real.mk_le.mpr
      simp at hy
      have hy:0<LIM a-y:=by simp [hy]
      apply CauSeq.le_of_exists
      simp only [CauSeq.const_apply]
      have hε:=(rat_between hy).choose_spec
      set ε:=(rat_between hy).choose
      have h0:0<ε:=mod_cast hε.1
      have hε:=hε.2
      have:=Sequence.difference_approaches_zero ha ε h0
      choose i hi using this
      use i
      intro j hj
      have hi:=hi j hj
      rw [abs_le] at hi
      have hi:=hi.2
      have:a j≥LIM a-ε:=by linarith
      have:(a j:Real)≥y:=by linarith
      exact_mod_cast this
    -- show that for any other upper bound, `Real.mk ha.CauSeq` is smaller
    intro M hM
    have:=exists_equiv_below ha
    choose b hb using this
    have:=Real.mk_eq_mk ha hb.1 hb.2.1
    rw [this]
    apply Real.mk_le_of_forall_le
    simp only
    use 0
    intro j hj
    have hb:=hb.2.2 j
    rw [le_iff] at hb
    rcases hb with hb|hb
    . exact hM (a:=b j) (by simp [hb])
    exfalso
    apply hq
    use b j

lemma Real.equivR_eq (x: Real) : ∃(a : ℕ → ℚ) (ha: Sequence.IsCauchy a),
  x = LIM a ∧ x.equivR = Real.mk ha.CauSeq := by
    obtain ⟨a, ha, rfl⟩ := x.eq_lim
    exact ⟨a, ha, rfl, equivR_eq' ha⟩

lemma Real.lt_of_equivR_lt {x y:Real} (h:equivR x<equivR y):x<y:=by
  choose a ha using eq_lim x
  choose b hb using eq_lim y
  rw [ha.2,hb.2,equivR_eq' ha.1,equivR_eq' hb.1,Real.mk_lt] at h
  choose ε hε using h
  choose i hi using hε.2
  rw [ha.2,hb.2]
  have ha':=Sequence.IsCauchy.neg ha.1
  have hba:=Sequence.IsCauchy.add hb.1 ha'
  ring_nf at hba
  have:LIM b-LIM a>0:=by
    rw [sub_eq_add_neg,neg_LIM ha.1,LIM_add hb.1 ha']
    ring_nf
    rw [←isPos_iff]
    let c:ℕ→ℚ:=fun n↦
      if n≥i then (b-a) n
      else ε
    use c
    constructor
    . refine ⟨ε,hε.1,?_⟩
      intro n
      by_cases hn:n≥i
      . simp [c,hn]
        have hi:=hi n hn
        simp at hi
        exact hi
      simp [c,hn]
    have hc:Sequence.Equiv c (b-a):=by
      intro ε hε
      rw [Rat.eventuallyClose_iff]
      use i
      intro n hn
      simp [c,hn]
      exact hε.le
    have:=Sequence.isCauchy_of_equiv hc |>.mpr hba
    refine ⟨this,?_⟩
    symm
    rw [LIM_eq_LIM this hba]
    exact hc
  linarith

lemma Real.equivR_lt_of_lt {x y:Real} (h:x<y):equivR x<equivR y:=by
  choose a ha using eq_lim x
  choose b hb using eq_lim y
  rw [ha.2,hb.2] at h ⊢
  rw [equivR_eq' ha.1,equivR_eq' hb.1,Real.mk_lt]
  have ha':=Sequence.IsCauchy.neg ha.1
  have hlimc:=LIM_add hb.1 ha'
  rw [←neg_LIM ha.1] at hlimc
  ring_nf at hlimc
  have h0:(LIM (b-a))/2>0:=by rw [hlimc.symm]; simp [h]
  have:=exists_equiv_above (a:=b-a) (by
    have:=Sequence.IsCauchy.add hb.1 ha'
    ring_nf at this
    exact this
  )
  choose c hc using this
  choose ε hε using rat_between h0
  have hε0:ε>0:=mod_cast hε.1
  refine ⟨ε,hε0,?_⟩
  have:=hc.2.1 ε hε0
  rw [Rat.eventuallyClose_iff] at this
  choose i hi using this
  use i
  intro j hj
  have hi:=hi j hj
  rw [abs_le] at hi
  have hi:=hi.1
  have:(b-a) j≥c j-ε:=by linarith
  have:(b-a) j≥c j-(ε:Real):=mod_cast this
  have hc:=hc.2.2 j
  have:(b-a) j≥(LIM (b-a))/2:=by linarith
  have:(b-a) j≥(ε:Real):=by linarith
  simp at this ⊢
  exact_mod_cast this

lemma Real.equivR_add {x y:Real}:equivR (x+y)=equivR x+equivR y:=by
  choose a ha using eq_lim x
  choose b hb using eq_lim y
  have hab:=Sequence.IsCauchy.add ha.1 hb.1
  rw [ha.2,hb.2,LIM_add ha.1 hb.1,equivR_eq' hab,equivR_eq' ha.1,equivR_eq' hb.1,
    ←Real.mk_add]
  congr

lemma Real.equivR_zero:equivR 0=0:=by
  rw [show (0:Real)=(0:ℚ) by simp,equivR_ratCast]
  simp

lemma Real.equivR_one:equivR 1=1:=by
  rw [show (1:Real)=(1:ℚ) by simp,equivR_ratCast]
  simp

lemma Real.equivR_sub {x y:Real}:equivR (x-y)=equivR x-equivR y:=by
  rw [sub_eq_add_neg,equivR_add,_root_.sub_eq_add_neg]
  simp only [add_right_inj]
  have:equivR (-y)+equivR y=-equivR y+equivR y:=by
    ring_nf
    rw [←equivR_add]
    ring_nf
    exact equivR_zero
  simp only [add_left_inj] at this
  exact this

lemma Real.equivR_mul {x y:Real}:equivR (x*y)=equivR x*equivR y:=by
  choose a ha using eq_lim x
  choose b hb using eq_lim y
  have hab:=Sequence.IsCauchy.mul ha.1 hb.1
  rw [ha.2,hb.2,LIM_mul ha.1 hb.1,equivR_eq' hab,equivR_eq' ha.1,equivR_eq' hb.1,
    ←Real.mk_mul]
  congr

lemma Real.equivR_le {x y:Real}:equivR x≤equivR y↔x≤y:=by
  constructor
  . intro h
    rw [le_iff_lt_or_eq] at h ⊢
    rcases h with h|h
    . left
      exact lt_of_equivR_lt h
    right
    apply equivR.injective
    exact h
  intro h
  rw [le_iff_lt_or_eq] at h ⊢
  rcases h with h|h
  . left
    exact equivR_lt_of_lt h
  right
  rw [h]

/-- The isomorphism preserves order and ring operations. -/
noncomputable abbrev Real.equivR_ordered_ring : Real ≃+*o ℝ where
  toEquiv := equivR
  map_add' := by
    intro x y
    change equivR (x+y)=equivR x+equivR y
    exact equivR_add
  map_mul' := by
    intro x y
    change equivR (x*y)=equivR x*equivR y
    exact equivR_mul
  map_le_map_iff' := by
    intro x y
    choose a ha using eq_lim x
    choose b hb using eq_lim y
    change equivR x≤equivR y↔x≤y
    exact equivR_le

-- helpers for converting properties between Real and ℝ
lemma Real.equivR_map_mul {x y : Real} : equivR (x * y) = equivR x * equivR y :=
  equivR_ordered_ring.map_mul _ _

lemma Real.equivR_map_inv {x: Real} : equivR (x⁻¹) = (equivR x)⁻¹ :=
  map_inv₀ equivR_ordered_ring _

theorem Real.equivR_map_pos {x: Real} : 0 < x ↔ 0 < equivR x := by
  constructor
  . intro h
    have:=equivR_lt_of_lt h
    rw [show (0:Real)=(0:ℚ) by simp,equivR_ratCast,Rat.cast_zero] at this
    exact this
  intro h
  rw [show (0:ℝ)=(0:ℚ) by simp,←equivR_ratCast] at h
  have:=lt_of_equivR_lt h
  simp at this
  exact this

theorem Real.equivR_map_nonneg {x: Real} : 0 ≤ x ↔ 0 ≤ equivR x := by
  constructor
  . intro h
    rw [le_iff_lt_or_eq] at h ⊢
    rcases h with h|h
    . left
      exact equivR_map_pos.mp h
    right
    rw [show (0:Real)=(0:ℚ) by simp] at h
    rw [h.symm,equivR_ratCast,Rat.cast_zero]
  intro h
  rw [le_iff_lt_or_eq] at h ⊢
  rcases h with h|h
  . left
    exact equivR_map_pos.mpr h
  right
  rw [show (0:ℝ)=(0:ℚ) by simp,←equivR_ratCast] at h
  have:=equivR.injective h
  simp at this
  exact this

-- Showing equivalence of the different pows
theorem Real.pow_of_equivR (x:Real) (n:ℕ) : equivR (x^n) = (equivR x)^n := by
  induction n with
  | zero=>
    ring_nf
    exact equivR_one
  | succ n ih=>
    rw [pow_succ,_root_.pow_succ,equivR_mul]
    rw [ih]

theorem Real.zpow_of_equivR (x:Real) (n:ℤ) : equivR (x^n) = (equivR x)^n := by
  cases n with
  | ofNat n=>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact pow_of_equivR _ _
  | negSucc n=>
    simp only [zpow_negSucc]
    by_cases hx:x=0
    . rw [hx,zero_pow (by omega),
        equivR_zero,
        zero_pow (by omega),
        show (0:ℝ)⁻¹=0 by simp,
        show (0:Real)⁻¹=0 by simp,
        equivR_zero
      ]
    have:=pow_ne_zero (n+1) hx
    have h:equivR (x^(n+1))≠0:=by
      by_contra
      rw [←equivR_zero] at this
      have:=equivR.injective this
      tauto
    have:equivR (x^(n+1))⁻¹*equivR (x^(n+1))=((equivR x)^(n+1))⁻¹*equivR (x^(n+1)):=by
      rw [←equivR_mul]
      field_simp
      rw [equivR_one,←pow_of_equivR]
      field_simp
    exact _root_.mul_right_cancel₀ h this

theorem Real.ratPow_of_equivR (x:Real) (q:ℚ) (hx : x > 0): equivR (x^q) = (equivR x)^(q:ℝ) := by
  have hq:=q.den_pos
  have hx':=equivR_map_pos.mp hx
  rw [
    show (equivR x)^(q:ℝ)=(equivR x)^((q.den:ℝ)⁻¹*(q.den*q)) by simp,
    Real.rpow_mul hx'.le,
    show q.den*(q:ℝ)=q.num by
      have:=Rat.num_div_den q
      field_simp at this
      symm
      exact_mod_cast this,
  ]
  set y:=x^q
  have hy:y=x^q:=by rfl
  rw [←Rat.num_div_den q,ratPow_def hx _ hq] at hy
  rw [hy,zpow_of_equivR,Real.rpow_intCast]
  have hinj{x y:ℝ} (hx:x>0) (hy:y>0) {n:ℕ} (hn:n≠0) (hxy:x^n=y^n):x=y:=by
    by_contra
    by_cases h:x>y
    . have:=pow_lt_pow_left₀ h hy.le hn
      linarith
    simp [le_iff_eq_or_lt,this] at h
    have:=pow_lt_pow_left₀ h hx.le hn
    linarith
  have hl:equivR (x.root q.den)>0:=by
    have:=root_pos hx.le (n:=q.den) (by omega) |>.mpr hx
    exact equivR_map_pos.mp this
  have hr:equivR x^(q.den:ℝ)⁻¹>0:=by
    exact Real.rpow_pos_of_pos hx' _
  have:(equivR (x.root q.den))^q.den=(equivR x^(q.den:ℝ)⁻¹)^q.den:=by
    rw [←pow_of_equivR,pow_of_root hx.le hq,←Real.rpow_natCast,←Real.rpow_mul hx'.le]
    field_simp
    simp
  have:=hinj hl hr (n:=q.den) (by omega) this
  rw [this]


end Chapter5
