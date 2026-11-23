import Mathlib.Tactic
import Analysis.Section_5_3


/-!
# Analysis I, Section 5.4: Ordering the reals

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Ordering on the real line

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/--
  Definition 5.4.1 (sequences bounded away from zero with sign). Sequences are indexed to start
  from zero as this is more convenient for Mathlib purposes.
-/
abbrev BoundedAwayPos (a:ℕ → ℚ) : Prop :=
  ∃ (c:ℚ), c > 0 ∧ ∀ n, a n ≥ c

/-- Definition 5.4.1 (sequences bounded away from zero with sign). -/
abbrev BoundedAwayNeg (a:ℕ → ℚ) : Prop :=
  ∃ (c:ℚ), c > 0 ∧ ∀ n, a n ≤ -c

/-- Definition 5.4.1 (sequences bounded away from zero with sign). -/
theorem boundedAwayPos_def (a:ℕ → ℚ) : BoundedAwayPos a ↔ ∃ (c:ℚ), c > 0 ∧ ∀ n, a n ≥ c := by
  rfl

/-- Definition 5.4.1 (sequences bounded away from zero with sign). -/
theorem boundedAwayNeg_def (a:ℕ → ℚ) : BoundedAwayNeg a ↔ ∃ (c:ℚ), c > 0 ∧ ∀ n, a n ≤ -c := by
  rfl

/-- Examples 5.4.2 -/
example : BoundedAwayPos (fun n ↦ 1 + 10^(-(n:ℤ)-1)) := ⟨ 1, by norm_num, by intros; simp; positivity ⟩

/-- Examples 5.4.2 -/
example : BoundedAwayNeg (fun n ↦ -1 - 10^(-(n:ℤ)-1)) := ⟨ 1, by norm_num, by intros; simp; positivity ⟩

/-- Examples 5.4.2 -/
example : ¬ BoundedAwayPos (fun n ↦ (-1)^n) := by
  intro ⟨ c, h1, h2 ⟩; specialize h2 1; grind

/-- Examples 5.4.2 -/
example : ¬ BoundedAwayNeg (fun n ↦ (-1)^n) := by
  intro ⟨ c, h1, h2 ⟩; specialize h2 0; grind

/-- Examples 5.4.2 -/
example : BoundedAwayZero (fun n ↦ (-1)^n) := ⟨ 1, by norm_num, by intros; simp ⟩

theorem BoundedAwayZero.boundedAwayPos {a:ℕ → ℚ} (ha: BoundedAwayPos a) : BoundedAwayZero a := by
  peel 3 ha with c h1 n h2; rwa [abs_of_nonneg (by linarith)]

theorem BoundedAwayZero.boundedAwayNeg {a:ℕ → ℚ} (ha: BoundedAwayNeg a) : BoundedAwayZero a := by
  peel 3 ha with c h1 n h2; rw [abs_of_neg (by linarith)]; linarith

theorem not_boundedAwayPos_boundedAwayNeg {a:ℕ → ℚ} : ¬ (BoundedAwayPos a ∧ BoundedAwayNeg a) := by
  intro ⟨ ⟨ _, _, h2⟩ , ⟨ _, _, h4 ⟩ ⟩; linarith [h2 0, h4 0]

abbrev Real.IsPos (x:Real) : Prop :=
  ∃ a:ℕ → ℚ, BoundedAwayPos a ∧ (a:Sequence).IsCauchy ∧ x = LIM a

abbrev Real.IsNeg (x:Real) : Prop :=
  ∃ a:ℕ → ℚ, BoundedAwayNeg a ∧ (a:Sequence).IsCauchy ∧ x = LIM a

theorem Real.isPos_def (x:Real) :
    IsPos x ↔ ∃ a:ℕ → ℚ, BoundedAwayPos a ∧ (a:Sequence).IsCauchy ∧ x = LIM a := by rfl

theorem Real.isNeg_def (x:Real) :
    IsNeg x ↔ ∃ a:ℕ → ℚ, BoundedAwayNeg a ∧ (a:Sequence).IsCauchy ∧ x = LIM a := by rfl

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.trichotomous (x:Real) : x = 0 ∨ x.IsPos ∨ x.IsNeg := by
  by_cases hx:x=0
  . simp [hx]
  simp [hx]
  have:=boundedAwayZero_of_nonzero hx
  choose a ha using this
  choose c hc using ha.2.1
  have:=ha.1 (c/2) (by simp [hc.1])
  choose N hN using this
  simp at hN
  lift N to ℕ using hN.1
  simp at hN
  classical
  by_cases h:a N>0
  . left
    have hN:∀x≥N,a x≥c:=by
      intro x hx
      have hN:=hN N (by simp) x (by simp [hx])
      simp [hx,Rat.Close] at hN
      have hc:=hc.2 x
      by_cases h:a x≥c
      . exact h
      have:a x<0:=by
        by_contra
        simp at h this
        rw [abs_of_nonneg this] at hc
        linarith
      rw [abs_of_nonpos this.le] at hc
      have:a N-a x≥0:=by linarith
      rw [abs_of_nonneg this] at hN
      linarith
    let f:ℕ→ℚ:=fun x↦
      if a x≥c then a x
      else -(a x)
    use f
    have hf:(f:Sequence).IsCauchy:=by
      intro ε hε
      have:=ha.1 ε hε
      choose M hM using this
      simp at hM
      lift M to ℕ using hM.1
      simp at hM
      use max N M
      simp
      intro x hx y hy
      simp at hx hy
      have:0≤x:=by omega
      lift x to ℕ using this
      have:0≤y:=by omega
      lift y to ℕ using this
      simp at hx hy
      simp [hx,hy,f,hN x hx.1,hN y hy.1]
      have hM:=hM x (by simp [hx]) y (by simp [hy])
      simp [hx,hy] at hM
      exact hM
    constructor
    . use c
      simp [f,hc]
      intro n
      have:=hc.2 n
      by_cases h:a n≥c
      . simp [h]
      simp [h]
      have h':a n<0:=by
        by_contra h'
        simp at h h'
        rw [abs_of_nonneg h'] at this
        linarith
      rw [abs_of_nonpos h'.le] at this
      exact this
    constructor
    . exact hf
    rw [ha.2.2,LIM_eq_LIM ha.1 hf,Sequence.equiv_iff]
    intro ε hε
    use N
    intro n hn
    simp [f,hN n hn]
    exact hε.le
  right
  have hN:∀x≥N,-a x≥c:=by
    intro x hx
    have hN:=hN N (by simp) x (by simp [hx])
    simp [hx,Rat.Close] at hN
    have hc:=hc.2 x
    by_cases h:-a x≥c
    . exact h
    have:a x>0:=by
      by_contra
      simp at h this
      rw [abs_of_nonpos this] at hc
      linarith
    rw [abs_of_nonneg this.le] at hc
    have:a N-a x≤0:=by linarith
    rw [abs_of_nonpos this] at hN
    linarith
  let f:ℕ→ℚ:=fun x↦
    if -a x≥c then a x
    else -(a x)
  use f
  have hf:(f:Sequence).IsCauchy:=by
    intro ε hε
    have:=ha.1 ε hε
    choose M hM using this
    simp at hM
    lift M to ℕ using hM.1
    simp at hM
    use max N M
    simp
    intro x hx y hy
    simp at hx hy
    have:0≤x:=by omega
    lift x to ℕ using this
    have:0≤y:=by omega
    lift y to ℕ using this
    simp at hx hy
    simp [hx,hy,f,hN x hx.1,hN y hy.1]
    have hM:=hM x (by simp [hx]) y (by simp [hy])
    simp [hx,hy] at hM
    exact hM
  constructor
  . use c
    simp [f,hc]
    intro n
    have:=hc.2 n
    by_cases h:-a n≥c
    . simp [h]
      linarith
    simp [h]
    have h':a n>0:=by
      by_contra h'
      simp at h h'
      rw [abs_of_nonpos h'] at this
      linarith
    rw [abs_of_nonneg h'.le] at this
    exact this
  constructor
  . exact hf
  rw [ha.2.2,LIM_eq_LIM ha.1 hf,Sequence.equiv_iff]
  intro ε hε
  use N
  intro n hn
  simp [f,hN n hn]
  exact hε.le

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.not_zero_pos (x:Real) : ¬(x = 0 ∧ x.IsPos) := by
  intro h
  rw [h.1] at h
  simp at h
  choose a ha using h
  have:=ha.2.2
  rw [←LIM.zero,LIM_eq_LIM (Sequence.IsCauchy.const 0) ha.2.1,Sequence.equiv_iff] at this
  choose c hc using ha.1
  have:=this (c/2) (by simp [hc.1])
  choose N hN using this
  have:=hN N (by simp)
  simp at this
  have hc:=hc.2 N
  have h:a N≥0:=by linarith
  rw [abs_of_nonneg h] at this
  linarith

theorem Real.nonzero_of_pos {x:Real} (hx: x.IsPos) : x ≠ 0 := by
  have := not_zero_pos x
  simpa [hx] using this

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.not_zero_neg (x:Real) : ¬(x = 0 ∧ x.IsNeg) := by
  intro h
  rw [h.1] at h
  simp at h
  choose a ha using h
  have:=ha.2.2
  rw [←LIM.zero,LIM_eq_LIM (Sequence.IsCauchy.const 0) ha.2.1,Sequence.equiv_iff] at this
  choose c hc using ha.1
  have:=this (c/2) (by simp [hc.1])
  choose N hN using this
  have:=hN N (by simp)
  simp at this
  have hc:=hc.2 N
  have h:a N≤0:=by linarith
  rw [abs_of_nonpos h] at this
  linarith

theorem Real.nonzero_of_neg {x:Real} (hx: x.IsNeg) : x ≠ 0 := by
  have := not_zero_neg x
  simpa [hx] using this

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.not_pos_neg (x:Real) : ¬(x.IsPos ∧ x.IsNeg) := by
  intro h
  choose a ha using h.1
  choose b hb using h.2
  have:=ha.2.2.symm.trans hb.2.2
  rw [LIM_eq_LIM ha.2.1 hb.2.1,Sequence.equiv_iff] at this
  choose c hc using ha.1
  choose d hd using hb.1
  have:=this c hc.1
  choose N hN using this
  have hN:=hN N (by simp)
  have hc:=hc.2 N
  have hd:=hd.2 N
  have:a N-b N≥0:=by linarith
  rw [abs_of_nonneg this] at hN
  linarith

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
@[simp]
theorem Real.neg_iff_pos_of_neg (x:Real) : x.IsNeg ↔ (-x).IsPos := by
  constructor
  . intro h
    choose a ha using h
    use -a
    constructor
    . choose c hc using ha.1
      use c
      simp [hc]
      intro n
      have hc:=hc.2 n
      linarith
    constructor
    . exact Sequence.IsCauchy.neg ha.2.1
    rw [ha.2.2]
    exact neg_LIM ha.2.1
  intro h
  choose a ha using h
  use -a
  constructor
  . choose c hc using ha.1
    use c
    simp [hc]
  constructor
  . exact Sequence.IsCauchy.neg ha.2.1
  have:=congrArg (fun x↦-x) ha.2.2
  simp at this
  rw [this]
  exact neg_LIM ha.2.1

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.pos_add {x y:Real} (hx: x.IsPos) (hy: y.IsPos) : (x+y).IsPos := by
  choose a ha using hx
  choose b hb using hy
  use a+b
  constructor
  . choose c hc using ha.1
    choose d hd using hb.1
    use c+d
    constructor
    . linarith
    intro n
    have hc:=hc.2 n
    have hd:=hd.2 n
    simp
    linarith
  constructor
  . exact Sequence.IsCauchy.add ha.2.1 hb.2.1
  rw [ha.2.2,hb.2.2]
  exact LIM_add ha.2.1 hb.2.1

/-- Proposition 5.4.4 (basic properties of positive reals) / Exercise 5.4.1 -/
theorem Real.pos_mul {x y:Real} (hx: x.IsPos) (hy: y.IsPos) : (x*y).IsPos := by
  choose a ha using hx
  choose b hb using hy
  use a*b
  constructor
  . choose c hc using ha.1
    choose d hd using hb.1
    use c*d
    constructor
    . nlinarith
    intro n
    have hc:=hc.2 n
    have hd:=hd.2 n
    simp
    nlinarith
  constructor
  . exact Sequence.IsCauchy.mul ha.2.1 hb.2.1
  rw [ha.2.2,hb.2.2]
  exact LIM_mul ha.2.1 hb.2.1

theorem Real.pos_of_coe (q:ℚ) : (q:Real).IsPos ↔ q > 0 := by
  constructor
  . intro h
    rw [ratCast_def] at h
    choose a ha using h
    have:=ha.2.2
    rw [LIM_eq_LIM (Sequence.IsCauchy.const q) ha.2.1,Sequence.equiv_iff] at this
    choose c hc using ha.1
    have:=this (c/2) (by simp [hc.1])
    choose N hN using this
    have hN:=hN N (by simp)
    rw [abs_le] at hN
    have hc:=hc.2 N
    linarith
  intro h
  use fun _↦q
  constructor
  . use q
    simp [h]
  constructor
  . exact Sequence.IsCauchy.const q
  rw [ratCast_def]

theorem Real.neg_of_coe (q:ℚ) : (q:Real).IsNeg ↔ q < 0 := by
  rw [neg_iff_pos_of_neg,neg_ratCast]
  have:q<0↔-q>0:=by simp
  rw [this]
  exact pos_of_coe (-q)

open Classical in
/-- Need to use classical logic here because {name}`IsPos` and {name}`IsNeg` are not decidable -/
noncomputable abbrev Real.abs (x:Real) : Real := if x.IsPos then x else (if x.IsNeg then -x else 0)

/-- Definition 5.4.5 (absolute value) -/
@[simp]
theorem Real.abs_of_pos (x:Real) (hx: x.IsPos) : abs x = x := by
  simp [abs, hx]

/-- Definition 5.4.5 (absolute value) -/
@[simp]
theorem Real.abs_of_neg (x:Real) (hx: x.IsNeg) : abs x = -x := by
  have : ¬x.IsPos := by have := not_pos_neg x; simpa [hx] using this
  simp [abs, hx, this]

/-- Definition 5.4.5 (absolute value) -/
@[simp]
theorem Real.abs_of_zero : abs 0 = 0 := by
  have hpos: ¬(0:Real).IsPos := by have := not_zero_pos 0; simpa using this
  have hneg: ¬(0:Real).IsNeg := by have := not_zero_neg 0; simpa using this
  simp [abs, hpos, hneg]

/-- Definition 5.4.6 (Ordering of the reals) -/
instance Real.instLT : LT Real where
  lt x y := (x-y).IsNeg

/-- Definition 5.4.6 (Ordering of the reals) -/
instance Real.instLE : LE Real where
  le x y := (x < y) ∨ (x = y)

theorem Real.lt_iff (x y:Real) : x < y ↔ (x-y).IsNeg := by rfl
theorem Real.le_iff (x y:Real) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl

theorem Real.gt_iff (x y:Real) : x > y ↔ (x-y).IsPos := by
  have:=Real.lt_iff y x
  rw [neg_iff_pos_of_neg] at this
  simp at this
  exact this
theorem Real.ge_iff (x y:Real) : x ≥ y ↔ (x > y) ∨ (x = y) := by
  have:=le_iff y x
  rw [eq_comm] at this
  exact this

lemma Real.eq_iff_sub (x y:Real):x=y↔x-y=0:=by
  constructor
  . intro h
    rw [h]
    simp
  intro h
  have h:=congrArg (fun x↦x+y) h
  simp at h
  exact h

theorem Real.lt_of_coe (q q':ℚ): q < q' ↔ (q:Real) < (q':Real) := by
  rw [lt_iff]
  simp only [ratCast_def]
  have hq':=Sequence.IsCauchy.const q'
  rw [sub_eq_add_neg,neg_LIM hq',LIM_add (Sequence.IsCauchy.const q) (Sequence.IsCauchy.neg hq')]
  have:(fun (x:ℕ)↦q)+(-fun x↦q')=fun x↦q-q':=by
    ext x
    simp
    ring
  rw [this,←ratCast_def,neg_of_coe]
  simp

theorem Real.gt_of_coe (q q':ℚ): q > q' ↔ (q:Real) > (q':Real) := Real.lt_of_coe _ _

theorem Real.isPos_iff (x:Real) : x.IsPos ↔ x > 0 := by
  rw [gt_iff]
  simp
theorem Real.isNeg_iff (x:Real) : x.IsNeg ↔ x < 0 := by
  rw [lt_iff]
  simp

/-- Proposition 5.4.7(a) (order trichotomy) / Exercise 5.4.2 -/
theorem Real.trichotomous' (x y:Real) : x > y ∨ x < y ∨ x = y := by
  rw [lt_iff,gt_iff]
  have:=trichotomous (x-y)
  rcases this with h|h|h
  . have h:=congrArg (fun x↦x+y) h
    simp at h
    simp [h]
  . simp [h]
  . simp [h]

/-- Proposition 5.4.7(a) (order trichotomy) / Exercise 5.4.2 -/
theorem Real.not_gt_and_lt (x y:Real) : ¬ (x > y ∧ x < y):= by
  rw [lt_iff,gt_iff]
  exact not_pos_neg (x-y)

/-- Proposition 5.4.7(a) (order trichotomy) / Exercise 5.4.2 -/
theorem Real.not_gt_and_eq (x y:Real) : ¬ (x > y ∧ x = y):= by
  rw [gt_iff]
  have h:=not_zero_pos (x-y)
  rw [eq_iff_sub,and_comm]
  exact h

/-- Proposition 5.4.7(a) (order trichotomy) / Exercise 5.4.2 -/
theorem Real.not_lt_and_eq (x y:Real) : ¬ (x < y ∧ x = y):= by
  rw [lt_iff]
  have h:=not_zero_neg (x-y)
  rw [eq_iff_sub,and_comm]
  exact h

/-- Proposition 5.4.7(b) (order is anti-symmetric) / Exercise 5.4.2 -/
theorem Real.antisymm (x y:Real) : x < y ↔ y > x := by
  rw [lt_iff,gt_iff,neg_iff_pos_of_neg]
  ring_nf

/-- Proposition 5.4.7(c) (order is transitive) / Exercise 5.4.2 -/
theorem Real.lt_trans {x y z:Real} (hxy: x < y) (hyz: y < z) : x < z := by
  change _>_ at hxy hyz ⊢
  rw [gt_iff] at hxy hyz ⊢
  have:=pos_add hxy hyz
  ring_nf at this ⊢
  exact this

/-- Proposition 5.4.7(d) (addition preserves order) / Exercise 5.4.2 -/
theorem Real.add_lt_add_right {x y:Real} (z:Real) (hxy: x < y) : x + z < y + z := by
  change _>_ at hxy ⊢
  rw [gt_iff] at hxy ⊢
  ring_nf
  exact hxy

/-- Proposition 5.4.7(e) (positive multiplication preserves order) / Exercise 5.4.2 -/
theorem Real.mul_lt_mul_right {x y z:Real} (hxy: x < y) (hz: z.IsPos) : x * z < y * z := by
  rw [antisymm, gt_iff] at hxy ⊢; convert pos_mul hxy hz using 1; ring

/-- Proposition 5.4.7(e) (positive multiplication preserves order) / Exercise 5.4.2 -/
theorem Real.mul_le_mul_left {x y z:Real} (hxy: x ≤ y) (hz: z.IsPos) : z * x ≤ z * y := by
  rw [le_iff] at hxy ⊢
  rcases hxy with h|h
  . left
    change _>_ at h ⊢
    rw [gt_iff] at h ⊢
    have:=pos_mul hz h
    ring_nf at this ⊢
    exact this
  right
  rw [h]

theorem Real.mul_pos_neg {x y:Real} (hx: x.IsPos) (hy: y.IsNeg) : (x * y).IsNeg := by
  choose a ha using hx
  choose b hb using hy
  use a*b
  constructor
  . choose c hc using ha.1
    choose d hd using hb.1
    use c*d
    constructor
    . nlinarith
    intro n
    simp
    have hc:=hc.2 n
    have hd:=hd.2 n
    nlinarith
  constructor
  . exact Sequence.IsCauchy.mul ha.2.1 hb.2.1
  rw [ha.2.2,hb.2.2]
  exact LIM_mul ha.2.1 hb.2.1

open Classical in
/--
  (Not from textbook) {name}`Real` has the structure of a linear ordering. The order is not computable,
  and so classical logic is required to impose decidability.
-/
noncomputable instance Real.instLinearOrder : LinearOrder Real where
  le_refl :=by
    intro a
    rw [le_iff]
    tauto
  le_trans :=by
    intro a b c hab hbc
    change _≥_ at hab hbc ⊢
    rw [ge_iff,gt_iff] at hab hbc ⊢
    rcases hab with hab|hab
    . rcases hbc with hbc|hbc
      . left
        have:=pos_add hab hbc
        ring_nf at this ⊢
        exact this
      left
      rw [hbc]
      exact hab
    rcases hbc with hbc|hbc
    . left
      rw [hab] at hbc
      exact hbc
    right
    simp [hab,hbc]
  lt_iff_le_not_ge :=by
    intro a b
    constructor
    . intro h
      constructor
      . rw [le_iff]
        simp [h]
      rw [le_iff,not_or]
      have:=not_gt_and_lt a b
      simp [h] at this
      simp [this]
      have:=not_lt_and_eq a b
      rw [eq_comm] at this
      simp [h] at this
      exact this
    intro h
    rw [le_iff,le_iff,eq_comm] at h
    obtain ⟨hl,hr⟩:=h
    rcases hl with hl|hl
    . exact hl
    simp [hl] at hr
  le_antisymm :=by
    intro a b hab hba
    rw [le_iff] at hab hba
    rcases hab with hab|hab
    . rcases hba with hba|hba
      . have:=not_gt_and_lt a b
        simp [hab,hba] at this
      exact hba.symm
    exact hab
  le_total :=by
    intro a b
    have:=trichotomous' a b
    rcases this with h|h|h
    . right
      rw [le_iff]
      simp [h]
    . left
      rw [le_iff]
      simp [h]
    rw [le_iff]
    simp [h]
  toDecidableLE := Classical.decRel _

/--
  (Not from textbook) {name}`LinearOrder`s come with a definition of absolute value {lean (type := "Real → Real")}`(|·|)`.
  Show that it agrees with our earlier definition.
-/
theorem Real.abs_eq_abs (x:Real) : |x| = abs x := by
  have:=trichotomous x
  rcases this with h|h|h
  . rw [abs_eq_max_neg,h]
    simp
  . simp [abs,h,abs_eq_max_neg]
    have:=(neg_iff_pos_of_neg (-x)).mpr (by simp [h])
    rw [isPos_iff] at h
    rw [isNeg_iff] at this
    have:=lt_trans this h
    exact this.le
  . have:=not_pos_neg x
    simp only [h,and_true] at this
    simp [abs,this,h,abs_eq_max_neg]
    have:=(neg_iff_pos_of_neg x).mp h
    rw [isPos_iff] at this
    rw [isNeg_iff] at h
    have:=lt_trans h this
    exact this.le

/-- Proposition 5.4.8 -/
theorem Real.inv_of_pos {x:Real} (hx: x.IsPos) : x⁻¹.IsPos := by
  observe hnon: x ≠ 0
  observe hident : x⁻¹ * x = 1
  have hinv_non: x⁻¹ ≠ 0 := by contrapose! hident; simp [hident]
  have hnonneg : ¬x⁻¹.IsNeg := by
    intro h
    observe : (x * x⁻¹).IsNeg
    have id : -(1:Real) = (-1:ℚ) := by simp
    simp only [neg_iff_pos_of_neg, id, pos_of_coe, self_mul_inv hnon] at this
    linarith
  have trich := trichotomous x⁻¹
  simpa [hinv_non, hnonneg] using trich

theorem Real.div_of_pos {x y:Real} (hx: x.IsPos) (hy: y.IsPos) : (x/y).IsPos := by
  have:=inv_of_pos hy
  have:=pos_mul hx this
  ring_nf
  exact this

theorem Real.inv_of_gt {x y:Real} (hx: x.IsPos) (hy: y.IsPos) (hxy: x > y) : x⁻¹ < y⁻¹ := by
  observe hxnon: x ≠ 0
  observe hynon: y ≠ 0
  observe hxinv : x⁻¹.IsPos
  by_contra! this
  have : (1:Real) > 1 := calc
    1 = x * x⁻¹ := (self_mul_inv hxnon).symm
    _ > y * x⁻¹ := mul_lt_mul_right hxy hxinv
    _ ≥ y * y⁻¹ := mul_le_mul_left this hy
    _ = _ := self_mul_inv hynon
  simp at this

/-- (Not from textbook) {name}`Real` has the structure of a strict ordered ring. -/
instance Real.instIsStrictOrderedRing : IsStrictOrderedRing Real where
  add_le_add_left := by
    intro a b hab c
    change _≥_ at hab ⊢
    rw [ge_iff,gt_iff] at hab ⊢
    rcases hab with hab|hab
    . left
      ring_nf
      exact hab
    right
    simp [hab]
  add_le_add_right := by
    intro a b hab c
    change _≥_ at hab ⊢
    rw [ge_iff,gt_iff] at hab ⊢
    rcases hab with hab|hab
    . left
      ring_nf
      exact hab
    right
    simp [hab]
  mul_lt_mul_of_pos_left := by
    intro a ha b c hbc
    change _>_ at ha hbc ⊢
    rw [←isPos_iff a] at ha
    rw [gt_iff] at hbc ⊢
    have:=pos_mul ha hbc
    ring_nf at this
    exact this
  mul_lt_mul_of_pos_right := by
    intro a ha b c hbc
    change _>_ at ha hbc ⊢
    rw [←isPos_iff a] at ha
    rw [gt_iff] at hbc ⊢
    have:=pos_mul ha hbc
    ring_nf at this ⊢
    exact this
  le_of_add_le_add_left := by
    intro a b c h
    change _≥_ at h ⊢
    rw [ge_iff,gt_iff] at h ⊢
    ring_nf at h
    simp at h
    exact h
  zero_le_one := by
    rw [le_iff]
    left
    change _>_
    rw [←isPos_iff 1]
    use fun x↦1
    constructor
    . use 1
      simp
    constructor
    . exact Sequence.IsCauchy.const 1
    rw [←LIM.one]

/-- Proposition 5.4.9 (The non-negative reals are closed) -/
theorem Real.LIM_of_nonneg {a: ℕ → ℚ} (ha: ∀ n, a n ≥ 0) (hcauchy: (a:Sequence).IsCauchy) :
    LIM a ≥ 0 := by
  -- This proof is written to follow the structure of the original text.
  by_contra! hlim
  set x := LIM a
  rw [←isNeg_iff, isNeg_def] at hlim; choose b hb hb_cauchy hlim using hlim
  rw [boundedAwayNeg_def] at hb; choose c cpos hb using hb
  have claim1 : ∀ n, ¬ (c/2).Close (a n) (b n) := by
    intro n; specialize ha n; specialize hb n
    simp [Section_4_3.close_iff]
    calc
      _ < c := by linarith
      _ ≤ a n - b n := by linarith
      _ ≤ _ := le_abs_self _
  have claim2 : ¬(c/2).EventuallyClose (a:Sequence) (b:Sequence) := by
    contrapose! claim1; rw [Rat.eventuallyClose_iff] at claim1; peel claim1 with N claim1; grind [Section_4_3.close_iff]
  have claim3 : ¬Sequence.Equiv a b := by contrapose! claim2; rw [Sequence.equiv_def] at claim2; solve_by_elim [half_pos]
  simp_rw [x, LIM_eq_LIM hcauchy hb_cauchy] at hlim
  contradiction

/-- Corollary 5.4.10 -/
theorem Real.LIM_mono {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy)
  (hmono: ∀ n, a n ≤ b n) :
    LIM a ≤ LIM b := by
  -- This proof is written to follow the structure of the original text.
  have := LIM_of_nonneg (a := b - a) (by intro n; simp [hmono n]) (Sequence.IsCauchy.sub hb ha)
  rw [←Real.LIM_sub hb ha] at this; linarith

/-- Remark 5.4.11 -/
theorem Real.LIM_mono_fail :
    ∃ (a b:ℕ → ℚ), (a:Sequence).IsCauchy
    ∧ (b:Sequence).IsCauchy
    ∧ (∀ n, a n > b n)
    ∧ ¬LIM a > LIM b := by
  use (fun n ↦ 1 + 1/((n:ℚ) + 1))
  use (fun n ↦ 1 - 1/((n:ℚ) + 1))
  have h1:=Sequence.IsCauchy.const 1
  have hh:=Sequence.IsCauchy.harmonic'
  have ha:=Sequence.IsCauchy.add h1 hh
  have:(fun (x:ℕ)↦(1:ℚ))+(fun (n:ℕ)↦1/((n:ℚ)+1))=fun (n:ℕ)↦(1:ℚ)+1/(n+1):=by
    ext x
    simp
  have hlima:=LIM_add h1 hh
  rw [this] at ha hlima
  rw [LIM.one,LIM.harmonic] at hlima
  have hs:=Sequence.IsCauchy.add h1 (Sequence.IsCauchy.neg hh)
  have:(fun (x:ℕ)↦(1:ℚ))+(-fun (n:ℕ)↦1/((n:ℚ)+1))=fun (n:ℕ)↦(1:ℚ)-1/(n+1):=by
    ext x
    simp
    ring
  have hlims:=LIM_add h1 (Sequence.IsCauchy.neg hh)
  rw [this] at hs hlims
  rw [LIM.one,←neg_LIM hh,LIM.harmonic] at hlims
  refine ⟨ha,hs,?_,by rw [hlima.symm,hlims.symm]; simp⟩
  intro n
  simp only
  rw [Rat.sub_eq_add_neg]
  simp
  linarith

/-- Proposition 5.4.12 (Bounding reals by rationals) -/
theorem Real.exists_rat_le_and_nat_gt {x:Real} (hx: x.IsPos) :
    (∃ q:ℚ, q > 0 ∧ (q:Real) ≤ x) ∧ ∃ N:ℕ, x < (N:Real) := by
  -- This proof is written to follow the structure of the original text.
  rw [isPos_def] at hx; choose a hbound hcauchy heq using hx
  rw [boundedAwayPos_def] at hbound; choose q hq hbound using hbound
  have := Sequence.isBounded_of_isCauchy hcauchy
  rw [Sequence.isBounded_def] at this; choose r hr this using this
  simp [Sequence.boundedBy_def] at this
  refine ⟨ ⟨ q, hq, ?_ ⟩, ?_ ⟩
  . convert LIM_mono (Sequence.IsCauchy.const _) hcauchy hbound
    exact Real.ratCast_def q
  choose N hN using exists_nat_gt r; use N
  calc
    x ≤ r := by
      rw [Real.ratCast_def r]
      convert LIM_mono hcauchy (Sequence.IsCauchy.const r) _
      intro n; specialize this n; simp at this
      exact (le_abs_self _).trans this
    _ < ((N:ℚ):Real) := by simp [hN]
    _ = N := rfl

/-- Corollary 5.4.13 (Archimedean property ) -/
theorem Real.le_mul {ε:Real} (hε: ε.IsPos) (x:Real) : ∃ M:ℕ, M > 0 ∧ M * ε > x := by
  -- This proof is written to follow the structure of the original text.
  obtain rfl | hx | hx := trichotomous x
  . use 1; simpa [isPos_iff] using hε
  . choose N hN using (exists_rat_le_and_nat_gt (div_of_pos hx hε)).2
    set M := N+1; refine ⟨ M, by positivity, ?_ ⟩
    replace hN : x/ε < M := hN.trans (by simp [M])
    simp
    convert mul_lt_mul_right hN hε
    rw [isPos_iff] at hε; field_simp
  use 1; simp_all [isPos_iff]; linarith

lemma Real.isPos_one: IsPos 1:=by
  rw [isPos_iff]
  simp

/-- Proposition 5.4.14 / Exercise 5.4.5 -/
theorem Real.rat_between {x y:Real} (hxy: x < y) : ∃ q:ℚ, x < (q:Real) ∧ (q:Real) < y := by
  change _>_ at hxy
  rw [gt_iff] at hxy
  have:=le_mul hxy 1
  choose M hM using this
  have:∃n:ℤ,M*x<n∧n<M*y:=by
    by_contra h
    rw [not_exists] at h
    have:=le_mul (ε:=1) (by rw [isPos_iff]; simp) (M*x)
    choose N hN using this
    simp at hN
    have hn:∀n:ℕ,M*x+n<N:=by
      intro n
      induction n with
      | zero=>
        simp
        exact hN.2
      | succ n ih=>
        norm_num
        have:M*x<N-n:=by linarith
        have h:=h (N-n)
        simp [this] at h
        have:M*y>M*x+1:=by
          have:y=x+(y-x):=by ring
          rw [this,mul_add]
          simp [hM.2]
        have:M*x+1<N-n:=by linarith
        ring_nf at this ⊢
        linarith
    have:=le_mul (ε:=1) (by rw [isPos_iff]; simp) (N-M*x)
    choose n' hn' using this
    have:=hn n'
    simp at hn'
    have:M*x+n'>N:=by linarith
    linarith
  choose n hn using this
  use n/M
  simp
  have:(M:Real)>0:=by
    have:=(pos_of_coe M).mpr (mod_cast hM.1)
    simp at this
    exact (isPos_iff M).mp this
  field_simp
  ring_nf at hn ⊢
  exact hn

/-- Exercise 5.4.3 -/
theorem Real.floor_exist (x:Real) : ∃! n:ℤ, (n:Real) ≤ x ∧ x < (n:Real)+1 := by
  have:∃n:ℤ,n≤x∧x<n+1:=by
    by_contra h
    rw [not_exists] at h
    have:=rat_between (show x-1<x by simp)
    choose q hq using this
    have hq':(Int.floor q:Real)≤(q:Real):=mod_cast Int.floor_le q
    have hn:∀n:ℕ,Int.floor q+n≤x:=by
      intro n
      induction n with
      | zero=>
        simp
        linarith
      | succ n ih=>
        have h:=h (Int.floor q+n)
        simp [ih] at h
        norm_num
        rw [←add_assoc]
        exact h
    have:=le_mul (ε:=1) (by rw [isPos_iff]; simp) (x-Int.floor q)
    choose M hM using this
    simp at hM
    have:Int.floor q+M>x:=by linarith
    have:=hn M
    linarith
  choose n hn using this
  refine ⟨n,hn,?_⟩
  intro y hy
  by_contra h
  by_cases hyn:y<n
  . have:y+1≤n:=by omega
    have:(y:Real)+1≤(n:Real):=mod_cast this
    linarith
  simp at hyn
  rw [le_iff_eq_or_lt,eq_comm] at hyn
  simp [h] at hyn
  have:n+1≤y:=by omega
  have:(n:Real)+1≤(y:Real):=mod_cast this
  linarith

/-- Exercise 5.4.4 -/
theorem Real.exist_inv_nat_le {x:Real} (hx: x.IsPos) : ∃ N:ℤ, N>0 ∧ (N:Real)⁻¹ < x := by
  have:=le_mul isPos_one x⁻¹
  choose M hM using this
  simp at hM
  use M
  have:(M:Real)>0:=by simp [hM]
  simp [hM]
  rw [isPos_iff] at hx
  field_simp at hM ⊢
  exact hM.2

/-- Exercise 5.4.6 (a) -/
theorem Real.dist_lt_iff (ε x y:Real) : |x-y| < ε ↔ y-ε < x ∧ x < y+ε := by
  rw [abs_eq_max_neg]
  simp only [neg_sub, sup_lt_iff]
  grind

/-- Exercise 5.4.6 (b) -/
theorem Real.dist_le_iff (ε x y:Real) : |x-y| ≤ ε ↔ y-ε ≤ x ∧ x ≤ y+ε := by
  rw [abs_eq_max_neg]
  simp only [neg_sub, sup_le_iff]
  grind

/-- Exercise 5.4.7 (a) -/
theorem Real.le_add_eps_iff (x y:Real) : (∀ ε > 0, x ≤ y+ε) ↔ x ≤ y := by
  constructor
  . intro h
    by_contra
    simp at this
    have h:=h ((x-y)/2) (by simp [this])
    linarith
  intro h ε hε
  linarith

/-- Exercise 5.4.7 (b) -/
theorem Real.dist_le_eps_iff (x y:Real) : (∀ ε > 0, |x-y| ≤ ε) ↔ x = y := by
  constructor
  . intro h
    by_contra
    have:|x-y| >0:=by
      simp
      intro h
      have h:=congrArg (fun x↦x+y) h
      simp at h
      exact this h
    have h:=h (|x-y|/2) (by simp [this])
    linarith
  intro h
  rw [h]
  intro ε hε
  simp
  exact hε.le

/-- Exercise 5.4.8 (a) -/
theorem Real.LIM_of_le {x:Real} {a:ℕ → ℚ} (hcauchy: (a:Sequence).IsCauchy) (h: ∀ n, a n ≤ x) :
    LIM a ≤ x := by
  by_contra h'
  simp at h'
  have:=rat_between h'
  choose q hq using this
  let b:ℕ→ℚ:=fun n↦q
  have hb:=Sequence.IsCauchy.const q
  have:=LIM_mono hcauchy hb (by
    intro n
    have:=h n
    have:=le_trans this hq.1.le
    exact_mod_cast this
  )
  rw [←ratCast_def] at this
  linarith

/-- Exercise 5.4.8 (b) -/
theorem Real.LIM_of_ge {x:Real} {a:ℕ → ℚ} (hcauchy: (a:Sequence).IsCauchy) (h: ∀ n, a n ≥ x) :
    LIM a ≥ x := by
  have:=LIM_of_le (x:=-x) (Sequence.IsCauchy.neg hcauchy) (by
    intro n
    simp
    exact h n
  )
  rw [←neg_LIM hcauchy] at this
  simp at this
  exact this

theorem Real.max_eq (x y:Real) : max x y = if x ≥ y then x else y := max_def' x y

theorem Real.min_eq (x y:Real) : min x y = if x ≤ y then x else y := rfl

/-- Exercise 5.4.9 (a) -/
theorem Real.neg_max (x y:Real) : max x y = - min (-x) (-y) := by
  simp [max_eq,min_eq]
  grind

/-- Exercise 5.4.9 (b) -/
theorem Real.neg_min (x y:Real) : min x y = - max (-x) (-y) := by
  simp [max_eq,min_eq]
  grind

/-- Exercise 5.4.9 (c) -/
theorem Real.max_comm (x y:Real) : max x y = max y x := by
  simp [max_eq]
  grind

/-- Exercise 5.4.9 (d) -/
theorem Real.max_self (x:Real) : max x x = x := by
  grind

/-- Exercise 5.4.9 (e) -/
theorem Real.max_add (x y z:Real) : max (x + z) (y + z) = max x y + z := by
  grind

/-- Exercise 5.4.9 (f) -/
theorem Real.max_mul (x y :Real) {z:Real} (hz: z.IsPos) : max (x * z) (y * z) = max x y * z := by
  simp only [max_eq]
  rw [isPos_iff] at hz
  by_cases h:x≥y
  . have:x*z≥y*z:=by nlinarith
    simp [this,h]
  simp at h
  have:x*z<y*z:=by nlinarith
  have:¬(x*z≥y*z):=by simp [this]
  simp [this,h]
/- Additional exercise (after 5.4.9 (f)): What happens if z is negative? -/

/-- Exercise 5.4.9 (g) -/
theorem Real.min_comm (x y:Real) : min x y = min y x := by
  grind

/-- Exercise 5.4.9 (h) -/
theorem Real.min_self (x:Real) : min x x = x := by grind

/-- Exercise 5.4.9 (i) -/
theorem Real.min_add (x y z:Real) : min (x + z) (y + z) = min x y + z := by grind

/-- Exercise 5.4.9 (j) -/
theorem Real.min_mul (x y :Real) {z:Real} (hz: z.IsPos) : min (x * z) (y * z) = min x y * z := by
  rw [isPos_iff] at hz
  simp only [min_eq]
  by_cases h:x≤y
  . have:x*z≤y*z:=by nlinarith
    simp [this,h]
  simp at h
  have:x*z>y*z:=by nlinarith
  have:¬(x*z≤y*z):=by simp [this]
  simp [this,h]

/-- Exercise 5.4.9 (k) -/
theorem Real.inv_max {x y :Real} (hx:x.IsPos) (hy:y.IsPos) : (max x y)⁻¹ = min x⁻¹ y⁻¹ := by
  rw [isPos_iff] at hx hy
  rw [max_eq,min_eq]
  by_cases h:x≥y
  . have:x⁻¹≤y⁻¹:=by field_simp; exact h
    simp [h,this]
  simp at h
  have:¬(x⁻¹≤y⁻¹):=by simp; field_simp; exact h
  simp [h,this]

/-- Exercise 5.4.9 (l) -/
theorem Real.inv_min {x y :Real} (hx:x.IsPos) (hy:y.IsPos) : (min x y)⁻¹ = max x⁻¹ y⁻¹ := by
  rw [isPos_iff] at hx hy
  have:=inv_max (x:=x⁻¹) (y:=y⁻¹) (by rw [isPos_iff]; simp [hx]) (by rw [isPos_iff]; simp [hy])
  simp at this
  field_simp at this ⊢
  exact this

/-- Not from textbook: the rationals map as an ordered ring homomorphism into the reals. -/
abbrev Real.ratCast_ordered_hom : ℚ →+*o Real where
  toRingHom := ratCast_hom
  monotone' := by
    intro a b hab
    simp only
    change (a:Real)≤(b:Real)
    rw [le_iff]
    rw [le_iff_eq_or_lt] at hab
    rcases hab with h|h
    . right
      rw [h]
    left
    exact (lt_of_coe a b).mp h

end Chapter5
