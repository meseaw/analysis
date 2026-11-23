import Mathlib.Tactic
import Analysis.Section_6_1
import Analysis.Section_6_2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analysis I, Section 6.3: Suprema and infima of sequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Suprema and infima of sequences.

-/

namespace Chapter6

/-- Definition 6.3.1 (supremum of a sequence) -/
noncomputable abbrev Sequence.sup (a:Sequence) : EReal := sSup { x | ∃ n ≥ a.m, x = a n }

/-- Definition 6.3.1 (infimum of a sequence) -/
noncomputable abbrev Sequence.inf (a:Sequence) : EReal := sInf { x | ∃ n ≥ a.m, x = a n }

/-- Example 6.3.3 (a) -/
lemma example_6_3_3_a : ((fun (n:ℕ) ↦ (-1:ℝ)^(n+1)):Sequence).sup = 1 := by
  simp only [Sequence.sup]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    simp only [hn.1,↓reduceIte,true_and] at hn
    rw [hn]
    by_cases h:Even (n.toNat+1)
    . simp [h]
    simp at h
    simp only [h,Odd.neg_one_pow]
    have:(-1:ℝ)≤1:=by linarith
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=1) (by
    simp
    use 1
    simp
  )
  exact ha

/-- Example 6.3.3 (b) -/
example : ((fun (n:ℕ) ↦ (-1:ℝ)^(n+1)):Sequence).inf = -1 := by
  simp only [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    simp only [hn.1,↓reduceIte,true_and] at hn
    rw [hn]
    by_cases h:Odd (n.toNat+1)
    . simp [h]
    simp at h
    simp only [h,Even.neg_one_pow]
    rw [show (-1:EReal)=(-1:ℝ) by simp]
    have:(-1:ℝ)≤1:=by linarith
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=-1) (by
    simp
    use 0
    simp
  )
  exact ha

/-- Example 6.3.4 / Exercise 6.3.1 (a) -/
lemma example_6_3_4_a : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).sup = 1 := by
  simp only [Sequence.sup]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    simp [hn.1] at hn
    rw [hn]
    have:(n.toNat+1:ℝ)⁻¹≤1:=by
      field_simp
      linarith
    exact_mod_cast this
  intro a ha
  exact ha (a:=1) (by
    simp
    use 0
    simp
  )

/-- Example 6.3.4 / Exercise 6.3.1 (b) -/
example : ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)):Sequence).inf = 0 := by
  simp only [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    simp [hn.1] at hn
    rw [hn]
    have:0≤(n.toNat+1:ℝ)⁻¹:=by
      simp
      linarith
    exact_mod_cast this
  intro a ha
  by_contra h
  simp at h
  cases a with
  | bot=>
    simp at h
  | coe x=>
    simp at h
    choose n hn using exists_nat_gt (1/x)
    have ha:=ha (a:=(1/(n+1):ℝ)) (by
      simp only [ge_iff_le,one_div,Set.mem_setOf_eq]
      use n
      simp only [Nat.cast_nonneg,↓reduceIte,Int.toNat_natCast,true_and]
    )
    have:x≤1/(n+1):=mod_cast ha
    field_simp at this hn
    linarith
  | top=>
    have ha:=ha (a:=1) (by
      simp
      use 0
      simp
    )
    have:=top_le_iff.mp ha
    exact EReal.real_neq_infty _ this

/-- Example 6.3.5 (a) -/
example : ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).sup = ⊤ := by
  simp only [Sequence.sup]
  erw [sSup_eq_top]
  intro b hb
  cases b with
  | bot=>
    use 1
    constructor
    . simp
      use 0
      simp
    apply bot_lt_iff_ne_bot.mpr
    exact EReal.real_neq_neg_infty _
  | coe x=>
    choose n hn using exists_nat_gt x
    use n+1
    constructor
    . simp
      use n
      simp
    have:x<n+1:=by linarith
    exact_mod_cast this
  | top=>
    exfalso
    exact not_top_lt hb

/-- Example 6.3.5 (b) -/
example : ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).inf = 1 := by
  simp only [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    simp [hn.1] at hn
    rw [hn]
    have:1≤n.toNat+1:=by linarith
    exact_mod_cast this
  intro a ha
  have ha:=ha (a:=1) (by
    simp
    use 0
    simp
  )
  exact ha

abbrev Sequence.BddAboveBy (a:Sequence) (M:ℝ) : Prop := ∀ n ≥ a.m, a n ≤ M

abbrev Sequence.BddAbove (a:Sequence) : Prop := ∃ M, a.BddAboveBy M

abbrev Sequence.BddBelowBy (a:Sequence) (M:ℝ) : Prop := ∀ n ≥ a.m, a n ≥ M

abbrev Sequence.BddBelow (a:Sequence) : Prop := ∃ M, a.BddBelowBy M

theorem Sequence.bounded_iff (a:Sequence) : a.IsBounded ↔ a.BddAbove ∧ a.BddBelow := by
  constructor
  . intro h
    choose M hM using h
    constructor
    . use M
      intro n hn
      have hM:=hM.2 n
      rw [abs_le] at hM
      exact hM.2
    use -M
    intro n hn
    have hM:=hM.2 n
    rw [abs_le] at hM
    exact hM.1
  intro h
  choose N hN using h.1
  choose M hM using h.2
  use max |N| |M|
  simp
  intro n
  by_cases hn:n≥a.m
  . have hN:=hN n hn
    have hM:=hM n hn
    grind
  simp at hn
  rw [a.vanish n hn]
  simp

theorem Sequence.sup_of_bounded {a:Sequence} (ha: a.IsBounded) : a.sup.IsFinite := by
  by_contra
  rw [←EReal.infinite_iff_not_finite] at this
  choose M hM using ha
  rcases this with h|h
  . simp only [sup] at h
    erw [sSup_eq_top] at h
    have h:=h M (by rw [lt_top_iff_ne_top]; exact EReal.real_neq_infty _)
    choose x hx using h
    simp at hx
    choose n hn using hx.1
    have:=hx.2
    rw [hn.2] at this
    have:M<a.seq n:=mod_cast this
    have:=hM.2 n
    grind
  simp only [sup] at h
  erw [sSup_eq_bot] at h
  have h:=h (a a.m) (by
    simp
    use a.m
  )
  exact EReal.real_neq_neg_infty _ h

theorem Sequence.inf_of_bounded {a:Sequence} (ha: a.IsBounded) : a.inf.IsFinite := by
  by_contra
  rw [←EReal.infinite_iff_not_finite] at this
  choose M hM using ha
  rcases this with h|h
  . simp only [inf] at h
    erw [sInf_eq_top] at h
    have h:=h (a a.m) (by
      simp
      use a.m
    )
    exact EReal.real_neq_infty _ h
  simp only [inf] at h
  erw [sInf_eq_bot] at h
  have h:=h (-M) (by rw [bot_lt_iff_ne_bot]; exact EReal.real_neq_neg_infty _)
  choose x hx using h
  simp at hx
  choose n hn using hx.1
  have:=hx.2
  rw [hn.2] at this
  have:a.seq n<(-M):=mod_cast this
  have:=hM.2 n
  grind

/-- Proposition 6.3.6 (a) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.le_sup {a:Sequence} {n:ℤ} (hn: n ≥ a.m) : a n ≤ a.sup := by
  simp only [sup]
  set x:=sSup {x:EReal|∃n≥a.m,x=a n}
  have:=isLUB_iff_sSup_eq.mpr (show _=x by rfl)
  have:=this.1
  have:=this (a:=a n) (by
    simp
    use n
  )
  exact this

/-- Proposition 6.3.6 (b) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.sup_le_upper {a:Sequence} {M:EReal} (h: ∀ n ≥ a.m, a n ≤ M) : a.sup ≤ M := by
  simp only [sup]
  set x:=sSup {x:EReal|∃n≥a.m,x=a n}
  have:=isLUB_iff_sSup_eq.mpr (show _=x by rfl)
  have:=this.2
  have:=this (a:=M) (by
    intro y hy
    simp at hy
    choose n hn using hy
    have h:=h n hn.1
    rw [hn.2]
    exact h
  )
  exact this

/-- Proposition 6.3.6 (c) (Least upper bound property) / Exercise 6.3.2 -/
theorem Sequence.exists_between_lt_sup {a:Sequence} {y:EReal} (h: y < a.sup ) :
    ∃ n ≥ a.m, y < a n ∧ a n ≤ a.sup := by
  simp only [sup] at h ⊢
  set x:=sSup {x:EReal|∃n≥a.m,x=a n}
  have hx:=isLUB_iff_sSup_eq.mpr (show _=x by rfl)
  by_contra
  simp only [ge_iff_le,not_exists] at this
  have:∀n≥a.m,a n≤y:=by
    intro n hn
    have:=this n
    simp only [hn,true_and] at this
    have hx:=hx.1
    have hx:=hx (a:=a n) (by
      simp
      use n
    )
    simp [hx] at this
    exact this
  have hx:=hx.2
  have hx:=hx (a:=y) (by
    intro z hz
    simp at hz
    choose n hn using hz
    rw [hn.2]
    have:=this n hn.1
    exact this
  )
  rw [←not_le] at h
  exact h hx

/-- Remark 6.3.7 (a) -/
theorem Sequence.ge_inf {a:Sequence} {n:ℤ} (hn: n ≥ a.m) : a n ≥ a.inf := by
  simp only [inf]
  set x:=sInf {x:EReal|∃n≥a.m,x=a n}
  have:=isGLB_iff_sInf_eq.mpr (show _=x by rfl)
  have:=this.1
  have:=this (a:=a n) (by
    simp
    use n
  )
  exact this

/-- Remark 6.3.7 (b) -/
theorem Sequence.inf_ge_lower {a:Sequence} {M:EReal} (h: ∀ n ≥ a.m, a n ≥ M) : a.inf ≥ M := by
  simp only [inf]
  set x:=sInf {x:EReal|∃n≥a.m,x=a n}
  have:=isGLB_iff_sInf_eq.mpr (show _=x by rfl)
  have:=this.2
  have:=this (a:=M) (by
    intro y hy
    simp at hy
    choose n hn using hy
    have h:=h n hn.1
    rw [hn.2]
    exact h
  )
  exact this

/-- Remark 6.3.7 (c) -/
theorem Sequence.exists_between_gt_inf {a:Sequence} {y:EReal} (h: y > a.inf ) :
    ∃ n ≥ a.m, y > a n ∧ a n ≥ a.inf := by
  simp only [inf] at h ⊢
  set x:=sInf {x:EReal|∃n≥a.m,x=a n}
  have hx:=isGLB_iff_sInf_eq.mpr (show _=x by rfl)
  by_contra
  simp only [ge_iff_le,not_exists] at this
  have:∀n≥a.m,a n≥y:=by
    intro n hn
    have:=this n
    simp only [hn,true_and] at this
    have hx:=hx.1
    have hx:=hx (a:=a n) (by
      simp
      use n
    )
    simp [hx] at this
    exact this
  have hx:=hx.2
  have hx:=hx (a:=y) (by
    intro z hz
    simp at hz
    choose n hn using hz
    rw [hn.2]
    have:=this n hn.1
    exact this
  )
  rw [←not_lt] at hx
  exact hx h

abbrev Sequence.IsMonotone (a:Sequence) : Prop := ∀ n ≥ a.m, a (n+1) ≥ a n

lemma Sequence.mono_ge {a:Sequence} (hmono:a.IsMonotone) {n m:ℤ} (hn:n≥a.m) (hm:m≥n):a m≥a n:=by
  have:∀i:ℕ,a (n+i)≥a n:=by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      have:=hmono (n+i) (by linarith)
      simp [←add_assoc]
      linarith
  let i:=m-n
  have:=this i.toNat
  rw [Int.toNat_of_nonneg (a:=i) (by simp [i,hm])] at this
  simp [i] at this
  exact this

abbrev Sequence.IsAntitone (a:Sequence) : Prop := ∀ n ≥ a.m, a (n+1) ≤ a n

lemma Sequence.sup_of_bddAbove {a:Sequence} (hbound: a.BddAbove):
  (a.sup).IsFinite:=by
  choose M hM using hbound
  by_contra h
  rw [←EReal.infinite_iff_not_finite] at h
  rcases h with h|h
  . simp only [sup] at h
    erw [sSup_eq_top] at h
    have h:=h M (by rw [lt_top_iff_ne_top]; exact EReal.real_neq_infty _)
    choose x hx using h
    simp at hx
    choose n hn using hx.1
    have hx:=hx.2
    rw [hn.2] at hx
    simp at hx
    have:=hM n hn.1
    linarith
  simp only [sup] at h
  erw [sSup_eq_bot] at h
  have h:=h (a a.m) (by simp; use a.m)
  exact EReal.real_neq_neg_infty _ h

theorem Sequence.tendsTo_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    ∃x:ℝ,x=a.sup∧a.TendsTo x:=by
  choose x hx using sup_of_bddAbove hbound
  use x
  simp [hx]
  intro ε hε
  have:=exists_between_lt_sup (a:=a) (y:=a.sup-ε) (by
    rw [hx.symm]
    have:x-ε<x:=by linarith
    exact_mod_cast this
  )
  choose N hN using this
  use N
  simp [hN.1]
  intro n hn
  simp at hn
  simp [hn,dist]
  have hub:=le_sup hn.1
  rw [hx.symm] at hub
  simp at hub
  rw [abs_of_nonpos (by simp [hub])]
  have:=mono_ge hmono hN.1 hn.2
  have:(a n:EReal)≥a N:=mod_cast this
  have hlb:=le_trans hN.2.1.le this
  rw [hx.symm] at hlb
  have:x-ε≤a n:=mod_cast hlb
  linarith
/-- Proposition 6.3.8 (a) / Exercise 6.3.3 -/
theorem Sequence.convergent_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    a.Convergent := by
  choose x hx using tendsTo_of_monotone hbound hmono
  have:=lim_eq.mp hx.2
  exact this.1

/-- Proposition 6.3.8 (b) / Exercise 6.3.3 -/
theorem Sequence.lim_of_monotone {a:Sequence} (hbound: a.BddAbove) (hmono: a.IsMonotone) :
    lim a = a.sup := by
  choose x hx using tendsTo_of_monotone hbound hmono
  have:=lim_eq.mp hx.2
  rw [this.2,hx.1]

abbrev Sequence.neg (a:Sequence):=(-1:ℝ)•a

lemma Sequence.neg_neg (a:Sequence):a.neg.neg=a:=by
  ext
  . rfl
  simp [neg]

lemma Sequence.neg_bound {a:Sequence} (hbound:a.BddBelow):(neg a).BddAbove:=by
  set b:=neg a
  have hbm:b.m=a.m:=by
    simp [b]
    rfl
  choose M hM using hbound
  use (-M)
  intro n hn
  rw [hbm] at hn
  have:=hM n hn
  simp [b]
  exact this

lemma Sequence.neg_mono {a:Sequence} (hmono:a.IsAntitone):(neg a).IsMonotone:=by
  set b:=neg a
  have hbm:b.m=a.m:=by
    simp [b]
    rfl
  intro n hn
  rw [hbm] at hn
  have:=hmono n hn
  simp [b]
  exact this

lemma Sequence.neg_tendsTo {a:Sequence} {x:ℝ} (ha:a.TendsTo x):a.neg.TendsTo (-x):=by
  set b:=neg a
  have hbm:b.m=a.m:=by
    simp [b]
    rfl
  intro ε hε
  have:=ha ε hε
  choose N hN using this
  use N
  simp [hbm,hN]
  intro n hn
  simp [hn,dist,b]
  simp [hbm] at hn
  have:=hN.2 n (by simp [hn])
  simp [hn,dist] at this
  rw [add_comm,←sub_eq_add_neg,abs_sub_comm]
  exact this

lemma Sequence.neg_convergent {a:Sequence} (h:a.neg.Convergent):a.Convergent:=by
  rw [←neg_neg a]
  set b:=a.neg
  choose x hx using h
  have:=neg_tendsTo hx
  have:=lim_eq.mp this
  exact this.1

lemma Sequence.neg_sup (a:Sequence):IsLUB {x | ∃ n, a.neg.m ≤ n ∧ x = ↑(a.neg.seq n)} (-a.inf):=by
  set b:=neg a
  have hbm:b.m=a.m:=by
    simp [b]
    rfl
  simp [inf]
  set y:=sInf {x:EReal | ∃ n, a.m ≤ n ∧ x = ↑(a.seq n)}
  have hy:=isGLB_iff_sInf_eq.mpr (show _=y by rfl)
  constructor
  . intro x hx
    simp at hx
    choose n hn using hx
    rw [hbm] at hn
    have hy:=hy.1
    have hy:=hy (a:=-x) (by
      simp
      use n
      simp [hn,b]
    )
    have:=EReal.neg_of_lt hy
    simp at this
    exact this
  intro x hx
  have hy:=hy.2
  have hy:=hy (a:=-x) (by
    intro c hc
    simp at hc
    choose n hn using hc
    have:=hx (a:=-c) (by
      simp
      use n
      simp [hbm,hn,b]
    )
    have:=EReal.neg_of_lt this
    simp at this
    exact this
  )
  have:=EReal.neg_of_lt hy
  simp at this
  exact this

theorem Sequence.convergent_of_antitone {a:Sequence} (hbound: a.BddBelow) (hmono: a.IsAntitone) :
    a.Convergent := by
  choose x hx using tendsTo_of_monotone (neg_bound hbound) (neg_mono hmono)
  have:=lim_eq.mp hx.2
  exact neg_convergent this.1

theorem Sequence.lim_of_antitone {a:Sequence} (hbound: a.BddBelow) (hmono: a.IsAntitone) :
    lim a = a.inf := by
  choose x hx using tendsTo_of_monotone (neg_bound hbound) (neg_mono hmono)
  have:=lim_eq.mp hx.2
  have h:=neg_sup a
  rw [isLUB_iff_sSup_eq,←sup] at h
  set b:=a.neg
  have:=neg_tendsTo hx.2
  simp [b,neg_neg] at this
  have ha:=lim_eq.mp this
  have:lim a=-(x:EReal):=mod_cast ha.2
  rw [hx.1,h] at this
  simp at this
  exact this

theorem Sequence.convergent_iff_bounded_of_monotone {a:Sequence} (ha: a.IsMonotone) :
    a.Convergent ↔ a.IsBounded := by
  constructor
  . intro h
    choose x hx using h
    use max |a a.m| |x|
    simp
    intro n
    by_cases hn:n≥a.m
    . have hlb:=mono_ge ha (n:=a.m) (by simp) hn
      have hub:a.seq n≤x:=by
        by_contra h
        simp at h
        have:=hx ((a n-x)/2) (by linarith)
        choose N hN using this
        have:=hN.2 (max N n)
        simp [hN,dist] at this
        have:=mono_ge ha hn (show max N n≥n by simp)
        grind
      grind
    simp at hn
    rw [a.vanish n hn]
    simp
  intro h
  rw [bounded_iff] at h
  exact convergent_of_monotone h.1 ha

theorem Sequence.bounded_iff_convergent_of_antitone {a:Sequence} (ha: a.IsAntitone) :
    a.Convergent ↔ a.IsBounded := by
  have hb:=convergent_iff_bounded_of_monotone (neg_mono ha)
  rw [←neg_neg a]
  set b:=a.neg
  constructor
  . intro h
    have:=neg_convergent h
    have:=hb.mp this
    choose M hM using this
    use M
    simp [hM]
    intro n
    have:=hM.2 n
    simp [b] at this ⊢
    exact this
  intro h
  choose M hM using h
  have:=hb.mpr (by
    use M
    simp [hM]
    intro n
    have:=hM.2 n
    simp [b] at this ⊢
    exact this
  )
  simp [b] at this ⊢
  rw [neg_neg]
  exact neg_convergent this

/-- Example 6.3.9 (a) -/
noncomputable abbrev Example_6_3_9 (n:ℕ) := ⌊ Real.pi * 10^n ⌋ / (10:ℝ)^n

/-- Example 6.3.9 (b) -/
lemma example_6_3_9_mono : (Example_6_3_9:Sequence).IsMonotone := by
  intro n hn
  simp at hn
  lift n to ℕ using hn
  simp [show 0≤(n:ℤ)+1 by linarith,Example_6_3_9]
  field_simp
  rw [pow_succ,mul_comm,mul_assoc]
  rw [mul_le_mul_iff_right₀ (pow_pos (show 0<(10:ℝ) by linarith) n)]
  rw [←mul_assoc]
  have:10*Int.floor (Real.pi*10^n)≤Int.floor (Real.pi*10^n*10):=by
    apply Int.le_floor.mpr
    push_cast
    have:=Int.floor_le (Real.pi*10^n)
    linarith
  exact_mod_cast this

/-- Example 6.3.9 (c) -/
lemma example_6_3_9_bddAbove : (Example_6_3_9:Sequence).BddAboveBy 4 := by
  intro n hn
  simp at hn
  lift n to ℕ using hn
  simp [Example_6_3_9]
  field_simp
  have:=Int.floor_le (Real.pi*10^n)
  have:Real.pi*10^n≤4*10^n:=by
    have:=Real.pi_le_four
    have:=pow_pos (show 0<(10:ℝ) by linarith) n
    nlinarith
  linarith

/-- Example 6.3.9 (d) -/
lemma example_6_3_9_convergent : (Example_6_3_9:Sequence).Convergent := by
  exact Sequence.convergent_of_monotone (by use 4; exact example_6_3_9_bddAbove) example_6_3_9_mono

/-- Example 6.3.9 (e) -/
example : lim (Example_6_3_9:Sequence) ≤ 4 := by
  have hx:=Sequence.lim_eq.mpr ⟨example_6_3_9_convergent,rfl⟩
  set x:=lim Example_6_3_9
  by_contra h
  simp at h
  have:=hx ((x-4)/2) (by simp [h])
  choose N hN using this
  simp at hN
  lift N to ℕ using hN.1
  simp at hN
  have:=hN N (by simp)
  simp [dist] at this
  have:Example_6_3_9 N>4:=by grind
  have:=example_6_3_9_bddAbove
  have:=this N (by simp)
  simp at this
  linarith

/-- Proposition 6.3.1 -/
theorem lim_of_exp {x:ℝ} (hpos: 0 < x) (hbound: x < 1) :
    ((fun (n:ℕ) ↦ x^n):Sequence).Convergent ∧ lim ((fun (n:ℕ) ↦ x^n):Sequence) = 0 := by
  -- This proof is written to follow the structure of the original text.
  set a := ((fun (n:ℕ) ↦ x^n):Sequence)
  have why : a.IsAntitone := by
    intro n hn
    have:a.m=0:=by rfl
    rw [this] at hn
    lift n to ℕ using hn
    simp [a,show 0≤(n+1:ℤ) by linarith]
    rw [pow_succ]
    have:=pow_pos hpos n
    nlinarith
  have hbound : a.BddBelowBy 0 := by intro n _; positivity
  have hbound' : a.BddBelow := by use 0
  have hconv := a.convergent_of_antitone hbound' why
  set L := lim a
  have : lim ((fun (n:ℕ) ↦ x^(n+1)):Sequence) = x * L := by
    rw [←(a.lim_smul x hconv).2]; congr; ext n; rfl
    simp [a, pow_succ', HSMul.hSMul, SMul.smul]
  have why2 : lim ((fun (n:ℕ) ↦ x^(n+1)):Sequence) = lim ((fun (n:ℕ) ↦ x^n):Sequence) := by
    change _=lim a
    have ha:=Sequence.lim_eq.mpr ⟨hconv,show lim a=L by rfl⟩
    have h:=Sequence.tendsTo_of_shift 1 |>.mp ha
    have:(Sequence.mk' a.m fun n ↦ a.seq (↑n + (1:ℕ)))=fun n↦x^(n+1):=by
      ext n
      . rfl
      simp [show a.m=0 by rfl]
      by_cases hn:n≥0
      . lift n to ℕ using hn
        simp [a]
        intro h
        linarith
      simp [hn]
    rw [this] at h
    have:=Sequence.lim_eq.mp h
    rw [this.2]
  convert_to x * L = 1 * L at why2; simp [a,L]
  have hx : x ≠ 1 := by grind
  simp_all [-one_mul]

/-- Exercise 6.3.4 -/
theorem lim_of_exp' {x:ℝ} (hbound: x > 1) : ¬((fun (n:ℕ) ↦ x^n):Sequence).Convergent := by
  have hx:x-1>0:=by linarith
  intro h
  have hmono:(fun n↦x^n:Sequence).IsMonotone:=by
    intro n hn
    simp at hn
    lift n to ℕ using hn
    simp [show 0≤(n+1:ℤ) by linarith]
    rw [pow_succ]
    have:=pow_pos (show 0<x by linarith) n
    nlinarith
  have:=Sequence.convergent_iff_bounded_of_monotone hmono |>.mp h
  choose M hM using this
  have:∀n:ℕ,x^n≥1+n*(x-1):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ,show ((n+1:ℕ):ℝ)=(n+1) by simp,add_mul,←add_assoc,
        show x^n*x=x^n*(1+(x-1)) by ring,mul_add,mul_one,one_mul]
      have:x^n*(x-1)≥x-1:=by
        have:x^n≥1:=by nlinarith
        nlinarith
      linarith
  --n*(x-1)>M-1
  choose n hn using exists_nat_gt ((M-1)/(x-1))
  have h:=this n
  field_simp at hn h
  have hn:x^n>M:=by linarith
  have hM:=hM.2 n
  simp [abs_of_nonneg (show 0≤x by linarith)] at hM
  linarith

end Chapter6
