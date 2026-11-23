import Mathlib.Tactic
import Analysis.Section_5_1


/-!
# Analysis I, Section 5.2: Equivalent Cauchy sequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Notion of an ε-close and eventually ε-close sequences of rationals.
- Notion of an equivalent Cauchy sequence of rationals.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/


abbrev Rat.CloseSeq (ε: ℚ) (a b: Chapter5.Sequence) : Prop :=
  ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n)

abbrev Rat.EventuallyClose (ε: ℚ) (a b: Chapter5.Sequence) : Prop :=
  ∃ N, ε.CloseSeq (a.from N) (b.from N)

namespace Chapter5

/-- Definition 5.2.1 ($ε$-close sequences) -/
lemma Rat.closeSeq_def (ε: ℚ) (a b: Sequence) :
    ε.CloseSeq a b ↔ ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n) := by rfl

/-- Example 5.2.2 (a) -/
example : (0.1:ℚ).CloseSeq ((fun n:ℕ ↦ ((-1)^n:ℚ)):Sequence)
((fun n:ℕ ↦ ((1.1:ℚ) * (-1)^n)):Sequence) := by
  simp [Rat.CloseSeq]
  intro n hn
  simp [hn,Rat.Close]
  have:=Nat.even_or_odd n.toNat
  rcases this with h|h
  . simp [h]
    norm_num
  simp [h]
  norm_num

/-- Example 5.2.2 (b) -/
example : ¬ (0.1:ℚ).Steady ((fun n:ℕ ↦ ((-1)^n:ℚ)):Sequence) := by
  intro h
  have h:=h 0 (by simp) 1 (by simp)
  simp [Rat.Close] at h
  norm_num at h

/-- Example 5.2.2 (c) -/
example : ¬ (0.1:ℚ).Steady ((fun n:ℕ ↦ ((1.1:ℚ) * (-1)^n)):Sequence) := by
  intro h
  have h:=h 0 (by simp) 1 (by simp)
  simp [Rat.Close] at h
  norm_num at h

/-- Definition 5.2.3 (Eventually ε-close sequences) -/
lemma Rat.eventuallyClose_def (ε: ℚ) (a b: Sequence) :
    ε.EventuallyClose a b ↔ ∃ N, ε.CloseSeq (a.from N) (b.from N) := by rfl

/-- Definition 5.2.3 (Eventually ε-close sequences) -/
lemma Rat.eventuallyClose_iff (ε: ℚ) (a b: ℕ → ℚ) :
    ε.EventuallyClose (a:Sequence) (b:Sequence) ↔ ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  have:=eventuallyClose_def ε a b
  rw [this]
  constructor
  . intro h
    choose N hN using h
    use N.toNat
    intro n hn
    have:N≤n:=by
      by_cases h:N≥0
      . have h:=Int.toNat_of_nonneg h
        have:(n:ℤ)≥N.toNat:=mod_cast hn
        rw [h] at this
        exact this
      simp at h
      linarith
    have hN:=hN n (by simp [this]) (by simp [this])
    simp [this,Rat.Close] at hN
    exact hN
  intro h
  choose N hN using h
  use N
  intro n hn _
  simp at hn
  have:0≤n:=by linarith
  simp [hn,this,Rat.Close]
  exact hN n.toNat (by
    have:=Int.toNat_of_nonneg this
    rw [this.symm] at hn
    exact_mod_cast hn
  )

/-- Example 5.2.5 -/
example : ¬ (0.1:ℚ).CloseSeq ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  intro h
  have h:=h 0 (by simp) (by simp)
  simp [Rat.Close] at h
  norm_num at h

example : (0.1:ℚ).EventuallyClose ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  rw [Rat.eventuallyClose_iff]
  use 1
  intro n hn
  simp [←mul_two]
  have:(10:ℚ)^(-(n:ℤ)-1)≤1/100:=by
    have:∀n:ℕ,∀k:ℕ,(10:ℚ)^(-(n+k:ℤ)-1)≤10^(-(n:ℤ)-1):=by
      intro n k
      simp
    have:=this 1 (n-1)
    rw [
      show ((1:ℕ):ℤ)+(n-1:ℕ)=n by
        simp [hn]
    ] at this
    norm_num at this
    exact this
  linarith

example : (0.01:ℚ).EventuallyClose ((fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)):Sequence)
  ((fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)):Sequence) := by
  rw [Rat.eventuallyClose_iff]
  use 2
  intro n hn
  simp [←mul_two]
  have:(10:ℚ)^(-(n:ℤ)-1)≤1/1000:=by
    have:∀n:ℕ,∀k:ℕ,(10:ℚ)^(-(n+k:ℤ)-1)≤10^(-(n:ℤ)-1):=by
      intro n k
      simp
    have:=this 2 (n-2)
    rw [
      show ((2:ℕ):ℤ)+(n-2:ℕ)=n by
        simp [hn]
    ] at this
    norm_num at this
    exact this
  linarith

/-- Definition 5.2.6 (Equivalent sequences) -/
abbrev Sequence.Equiv (a b: ℕ → ℚ) : Prop :=
  ∀ ε > (0:ℚ), ε.EventuallyClose (a:Sequence) (b:Sequence)

/-- Definition 5.2.6 (Equivalent sequences) -/
lemma Sequence.equiv_def (a b: ℕ → ℚ) :
    Equiv a b ↔ ∀ (ε:ℚ), ε > 0 → ε.EventuallyClose (a:Sequence) (b:Sequence) := by rfl

/-- Definition 5.2.6 (Equivalent sequences) -/
lemma Sequence.equiv_iff (a b: ℕ → ℚ) : Equiv a b ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - b n| ≤ ε := by
  rw [equiv_def]
  constructor
  . intro h ε hε
    have h:=h ε hε
    rw [Rat.eventuallyClose_iff] at h
    exact h
  intro h ε hε
  rw [Rat.eventuallyClose_iff]
  exact h ε hε

lemma Sequence.equiv_symm {a b:ℕ→ℚ}:Equiv a b→Equiv b a:=by
  intro hab
  rw [equiv_iff]
  intro ε hε
  rw [equiv_iff] at hab
  have hab:=hab ε hε
  choose N hN using hab
  use N
  intro n hn
  rw [abs_sub_comm]
  exact hN n hn

/-- Proposition 5.2.8 -/
lemma Sequence.equiv_example :
  -- This proof is perhaps more complicated than it needs to be; a shorter version may be
  -- possible that is still faithful to the original text.
  Equiv (fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)) (fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)) := by
  set a := fun n:ℕ ↦ (1:ℚ)+10^(-(n:ℤ)-1)
  set b := fun n:ℕ ↦ (1:ℚ)-10^(-(n:ℤ)-1)
  rw [equiv_iff]
  intro ε hε
  have hab (n:ℕ) : |a n - b n| = 2 * 10 ^ (-(n:ℤ)-1) := calc
    _ = |((1:ℚ) + (10:ℚ)^(-(n:ℤ)-1)) - ((1:ℚ) - (10:ℚ)^(-(n:ℤ)-1))| := rfl
    _ = |2 * (10:ℚ)^(-(n:ℤ)-1)| := by ring_nf
    _ = _ := abs_of_nonneg (by positivity)
  have hab' (N:ℕ) : ∀ n ≥ N, |a n - b n| ≤ 2 * 10 ^(-(N:ℤ)-1) := by
    intro n hn; rw [hab n]; gcongr; norm_num
  have hN : ∃ N:ℕ, 2 * (10:ℚ) ^(-(N:ℤ)-1) ≤ ε := by
    have hN' (N:ℕ) : 2 * (10:ℚ)^(-(N:ℤ)-1) ≤ 2/(N+1) := calc
      _ = 2 / (10:ℚ)^(N+1) := by
        field_simp
        simp [←Section_4_3.pow_eq_zpow, ←zpow_add₀ (show 10 ≠ (0:ℚ) by norm_num)]
      _ ≤ _ := by
        gcongr
        apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ (2:ℚ) by norm_num)
          (show (2:ℚ) ≤ 10 by norm_num) _)
        convert Nat.cast_le.mpr (Section_4_3.two_pow_geq (N+1)) using 1 <;> try infer_instance
        all_goals simp
    choose N hN using exists_nat_gt (2 / ε)
    refine ⟨ N, (hN' N).trans ?_ ⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    grind [mul_comm]
  choose N hN using hN; use N; intro n hn
  linarith [hab' N n hn]

/-- Exercise 5.2.1 -/
theorem Sequence.isCauchy_of_equiv {a b: ℕ → ℚ} (hab: Equiv a b) :
    (a:Sequence).IsCauchy ↔ (b:Sequence).IsCauchy := by
  wlog ha:(a:Sequence).IsCauchy generalizing a b
  . simp only [ha,false_iff]
    intro h
    have:=this (equiv_symm hab) h
    have:=this.mp h
    exact ha this
  rw [iff_true_intro ha,true_iff]
  intro ε hε
  have ha:=ha (ε/3) (by simp [hε])
  choose n hn using ha
  simp at hn
  have hab:=hab (ε/3) (by simp [hε])
  rw [Rat.eventuallyClose_iff] at hab
  choose m hm using hab
  use max n m
  constructor
  . simp
  simp only [Rat.Steady]
  intro x hx y hy
  simp at hx hy
  have hx0:=le_trans hn.1 hx.1
  have hy0:=le_trans hn.1 hy.1
  simp [hx,hy,hx0,hy0,Rat.Close]
  have:=Int.toNat_of_nonneg hx0
  have hmx:=hm x.toNat (by
    have hx:=hx.2
    rw [this.symm] at hx
    exact_mod_cast hx
  )
  rw [abs_sub_comm] at hmx
  have:=Int.toNat_of_nonneg hy0
  have hmy:=hm y.toNat (by
    have hy:=hy.2
    rw [this.symm] at hy
    exact_mod_cast hy
  )
  have:=abs_add_le (b x.toNat-a x.toNat) (a y.toNat-b y.toNat)
  have hn:=hn.2 x (by simp [hx.1,hx0]) y (by simp [hy.1,hy0])
  simp [hx.1,hx0,hy.1,hy0,Rat.Close] at hn
  have:=abs_add_le (b x.toNat-a x.toNat+(a y.toNat-b y.toNat)) (a x.toNat-a y.toNat)
  ring_nf at this
  linarith

/-- Exercise 5.2.2 -/
theorem Sequence.isBounded_of_eventuallyClose {ε:ℚ} {a b: ℕ → ℚ} (hab: ε.EventuallyClose a b) :
    (a:Sequence).IsBounded ↔ (b:Sequence).IsBounded := by
  wlog ha:(a:Sequence).IsBounded generalizing a b
  . simp only [ha,false_iff]
    intro hb
    have:=this (a:=b) (b:=a) (by
      rw [Rat.eventuallyClose_iff]
      rw [Rat.eventuallyClose_iff] at hab
      choose N hN using hab
      use N
      intro n hn
      rw [abs_sub_comm]
      exact hN n hn
    ) hb
    have:=this.mp hb
    exact ha this
  rw [iff_true_intro ha,true_iff]
  choose M hM using ha
  rw [Rat.eventuallyClose_iff] at hab
  choose n hn using hab
  let N:=prefix_max b n
  have hN:0≤N:=by
    simp [N]
    have:=prefix_max_ge b n 0 (by simp)
    simp at this
    have:=abs_nonneg (b 0)
    linarith
  use max N (M+ε)
  simp [hN]
  intro x
  by_cases hx:x≤n
  . by_cases h:¬(0≤x)
    . simp [h,hN]
    simp at h
    lift x to ℕ using h
    simp at hx
    have:=prefix_max_ge b n x hx
    simp at this
    simp [N,this]
  simp at hx
  have:0≤x:=by omega
  lift x to ℕ using this
  simp at hx
  simp
  right
  have hn:=hn x hx.le
  rw [abs_sub_comm] at hn
  have hM:=hM.2 x
  simp at hM
  have:=abs_add_le (b x-a x) (a x)
  ring_nf at this
  linarith

end Chapter5
