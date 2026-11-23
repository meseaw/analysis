import Mathlib.Tactic
import Analysis.Section_5_1
import Analysis.Section_5_3
import Analysis.Section_5_epilogue

/-!
# Analysis I, Section 6.1: Convergence and limit laws

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of $`ε`-closeness, $`ε`-steadiness, and their eventual counterparts.
- Notion of a Cauchy sequence, convergent sequence, and bounded sequence of reals.

-/


/- Definition 6.1.1 (Distance).  Here we use the Mathlib distance. -/
#check Real.dist_eq

abbrev Real.Close (ε x y : ℝ) : Prop := dist x y ≤ ε

/--
  Definition 6.1.2 (ε-close). This is similar to the previous notion of ε-closeness, but where
  all quantities are real instead of rational.
-/
theorem Real.close_def (ε x y : ℝ) : ε.Close x y ↔ dist x y ≤ ε := by rfl

namespace Chapter6

/--
  Definition 6.1.3 (Sequence). This is similar to the Chapter 5 sequence, except that now the
  sequence is real-valued. As with Chapter 5, we start sequences from 0 by default.
-/
@[ext]
structure Sequence where
  m : ℤ
  seq : ℤ → ℝ
  vanish : ∀ n < m, seq n = 0

/-- Sequences can be thought of as functions from {lean}`ℤ` to {lean}`ℝ`. -/
instance Sequence.instCoeFun : CoeFun Sequence (fun _ ↦ ℤ → ℝ) where
  coe a := a.seq

@[coe]
abbrev Sequence.ofNatFun (a:ℕ → ℝ) : Sequence :=
 {
    m := 0
    seq n := if n ≥ 0 then a n.toNat else 0
    vanish := by simp_all
 }

/-- Functions from {lean}`ℕ` to {lean}`ℝ` can be thought of as sequences. -/
instance Sequence.instCoe : Coe (ℕ → ℝ) Sequence where
  coe := ofNatFun

abbrev Sequence.mk' (m:ℤ) (a: { n // n ≥ m } → ℝ) : Sequence where
  m := m
  seq n := if h : n ≥ m then a ⟨n, h⟩ else 0
  vanish := by simp_all

lemma Sequence.eval_mk {n m:ℤ} (a: { n // n ≥ m } → ℝ) (h: n ≥ m) :
    (Sequence.mk' m a) n = a ⟨ n, h ⟩ := by simp [h]

@[simp]
lemma Sequence.eval_coe (n:ℕ) (a: ℕ → ℝ) : (a:Sequence) n = a n := by simp

/--
  {given -show}`n₁, n₀`
  {lean}`a.from n₁` starts {lean}`a : Sequence` from {name}`n₁`.  It is intended for use when {lean}`n₁ ≥ n₀`, but returns
  the "junk" value of the original sequence {name}`a` otherwise.
-/
abbrev Sequence.from (a:Sequence) (m₁:ℤ) : Sequence := mk' (max a.m m₁) (a ↑·)

lemma Sequence.from_eval (a:Sequence) {m₁ n:ℤ} (hn: n ≥ m₁) :
  (a.from m₁) n = a n := by
  simp [hn]; intros; symm; solve_by_elim [a.vanish]

end Chapter6

/-- Definition 6.1.3 (ε-steady) -/
abbrev Real.Steady (ε: ℝ) (a: Chapter6.Sequence) : Prop :=
  ∀ n ≥ a.m, ∀ m ≥ a.m, ε.Close (a n) (a m)

/-- Definition 6.1.3 (ε-steady, def) -/
lemma Real.steady_def (ε: ℝ) (a: Chapter6.Sequence) :
  ε.Steady a ↔ ∀ n ≥ a.m, ∀ m ≥ a.m, ε.Close (a n) (a m) := by rfl

/-- Definition 6.1.3 (Eventually ε-steady) -/
abbrev Real.EventuallySteady (ε: ℝ) (a: Chapter6.Sequence) : Prop :=
  ∃ N ≥ a.m, ε.Steady (a.from N)

/-- Definition 6.1.3 (Eventually ε-steady, def) -/
lemma Real.eventuallySteady_def (ε: ℝ) (a: Chapter6.Sequence) :
  ε.EventuallySteady a ↔ ∃ N, (N ≥ a.m) ∧ ε.Steady (a.from N) := by rfl

/-- For fixed {name}`a`, the function `ε ↦ ε.Steady s` is monotone -/
theorem Real.Steady.mono {a: Chapter6.Sequence} {ε₁ ε₂: ℝ} (hε: ε₁ ≤ ε₂) (hsteady: ε₁.Steady a) :
    ε₂.Steady a := by grind

/-- For fixed {name}`a`, the function `ε ↦ ε.EventuallySteady s` is monotone -/
theorem Real.EventuallySteady.mono {a: Chapter6.Sequence} {ε₁ ε₂: ℝ} (hε: ε₁ ≤ ε₂)
  (hsteady: ε₁.EventuallySteady a) :
    ε₂.EventuallySteady a := by peel 2 hsteady; grind [Steady.mono]

namespace Chapter6

/-- Definition 6.1.3 (Cauchy sequence) -/
abbrev Sequence.IsCauchy (a:Sequence) : Prop := ∀ ε > (0:ℝ), ε.EventuallySteady a

/-- Definition 6.1.3 (Cauchy sequence, def) -/
lemma Sequence.isCauchy_def (a:Sequence) :
  a.IsCauchy ↔ ∀ ε > (0:ℝ), ε.EventuallySteady a := by rfl

/-- This is almost the same as {name}`Chapter5.Sequence.IsCauchy.coe` -/
lemma Sequence.IsCauchy.coe (a:ℕ → ℝ) :
    (a:Sequence).IsCauchy ↔ ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, dist (a j) (a k) ≤ ε := by
  peel with ε hε
  constructor
  · rintro ⟨ N, hN, h' ⟩
    lift N to ℕ using hN; use N
    intro j hj k hk
    simp [Real.steady_def] at h'
    specialize h' j ?_ k ?_ <;> try omega
    simp_all
  rintro ⟨ N, h' ⟩; refine ⟨ max N 0, by simp, ?_ ⟩
  intro n hn m hm; simp at hn hm
  have npos : 0 ≤ n := by omega
  have mpos : 0 ≤ m := by omega
  simp [hn, hm, npos, mpos]
  lift n to ℕ using npos
  lift m to ℕ using mpos
  specialize h' n ?_ m ?_ <;> try grind

lemma Sequence.IsCauchy.mk {n₀:ℤ} (a: {n // n ≥ n₀} → ℝ) :
    (mk' n₀ a).IsCauchy
    ↔ ∀ ε > 0, ∃ N ≥ n₀, ∀ j ≥ N, ∀ k ≥ N, dist (mk' n₀ a j) (mk' n₀ a k) ≤ ε := by
  peel with ε hε
  constructor
  · rintro ⟨ N, hN, h' ⟩; refine ⟨ N, hN, ?_ ⟩
    dsimp at hN
    intro j hj k hk
    simp only [Real.Steady, show max n₀ N = N by omega] at h'
    specialize h' j ?_ k ?_ <;> try omega
    simp_all [show n₀ ≤ j by omega, show n₀ ≤ k by omega]
  rintro ⟨ N, _, _ ⟩; use max n₀ N; grind

@[coe]
abbrev Sequence.ofChapter5Sequence (a: Chapter5.Sequence) : Sequence :=
{
  m := a.n₀
  seq n := a n
  vanish n hn := by simp [a.vanish n hn]
}

instance Chapter5.Sequence.inst_coe_sequence : Coe Chapter5.Sequence Sequence where
  coe := Sequence.ofChapter5Sequence

@[simp]
theorem Chapter5.coe_sequence_eval (a: Chapter5.Sequence) (n:ℤ) : (a:Sequence) n = (a n:ℝ) := rfl

theorem Sequence.is_steady_of_rat (ε:ℚ) (a: Chapter5.Sequence) :
    ε.Steady a ↔ (ε:ℝ).Steady (a:Sequence) := by
  constructor
  . intro h x hx y hy
    simp at hx hy
    have:=h x hx y hy
    simp [Rat.Close] at this
    simp [dist,←Rat.cast_sub,←Rat.cast_abs]
    exact this
  intro h x hx y hy
  have:=h x (by simp [hx]) y (by simp [hy])
  simp [dist,←Rat.cast_sub,←Rat.cast_abs] at this
  exact this

theorem Sequence.is_eventuallySteady_of_rat (ε:ℚ) (a: Chapter5.Sequence) :
    ε.EventuallySteady a ↔ (ε:ℝ).EventuallySteady (a:Sequence) := by
  constructor
  . intro h
    choose N hN using h
    use N
    simp [hN]
    intro x hx y hy
    simp at hx hy
    simp [hx,hy,dist,←Rat.cast_sub,←Rat.cast_abs]
    have:=hN.2 x (by simp [hx]) y (by simp [hy])
    simp [hx,hy] at this
    exact this
  intro h
  choose N hN using h
  use N
  simp at hN
  simp [hN]
  intro x hx y hy
  simp at hx hy
  have hN:=hN.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy,dist,←Rat.cast_sub,←Rat.cast_abs] at hN
  simp [hx,hy]
  exact hN

/-- Proposition 6.1.4 -/
theorem Sequence.isCauchy_of_rat (a: Chapter5.Sequence) : a.IsCauchy ↔ (a:Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  constructor
  swap
  . intro h; rw [isCauchy_def] at h
    rw [Chapter5.Sequence.isCauchy_def]
    intro ε hε
    specialize h ε (by positivity)
    rwa [is_eventuallySteady_of_rat]
  intro h
  rw [Chapter5.Sequence.isCauchy_def] at h
  rw [isCauchy_def]
  intro ε hε
  choose ε' hε' hlt using exists_pos_rat_lt hε
  specialize h ε' hε'
  rw [is_eventuallySteady_of_rat] at h
  exact h.mono (le_of_lt hlt)

end Chapter6

/-- Definition 6.1.5 (CloseSeq) -/
abbrev Real.CloseSeq (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) : Prop := ∀ n ≥ a.m, ε.Close (a n) L

/-- Definition 6.1.5 (CloseSeq, def) -/
theorem Real.closeSeq_def (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) :
  ε.CloseSeq a L ↔ ∀ n ≥ a.m, dist (a n) L ≤ ε := by rfl

/-- Definition 6.1.5 (EventuallyClose) -/
abbrev Real.EventuallyClose (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) : Prop :=
  ∃ N ≥ a.m, ε.CloseSeq (a.from N) L

/-- Definition 6.1.5 (EventuallyClose, def) -/
theorem Real.eventuallyClose_def (ε: ℝ) (a: Chapter6.Sequence) (L:ℝ) :
  ε.EventuallyClose a L ↔ ∃ N, (N ≥ a.m) ∧ ε.CloseSeq (a.from N) L := by rfl

theorem Real.CloseSeq.coe (ε : ℝ) (a : ℕ → ℝ) (L : ℝ):
  (ε.CloseSeq a L) ↔ ∀ n, dist (a n) L ≤ ε := by
  constructor
  . intro h n; specialize h n; grind
  . intro h n hn; lift n to ℕ using (by omega); specialize h n; grind

theorem Real.CloseSeq.mono {a: Chapter6.Sequence} {ε₁ ε₂ L: ℝ} (hε: ε₁ ≤ ε₂)
  (hclose: ε₁.CloseSeq a L) :
    ε₂.CloseSeq a L := by peel 2 hclose; rw [Real.Close, Real.dist_eq] at *; linarith

theorem Real.EventuallyClose.mono {a: Chapter6.Sequence} {ε₁ ε₂ L: ℝ} (hε: ε₁ ≤ ε₂)
  (hclose: ε₁.EventuallyClose a L) :
    ε₂.EventuallyClose a L := by peel 2 hclose; grind [CloseSeq.mono]
namespace Chapter6

abbrev Sequence.TendsTo (a:Sequence) (L:ℝ) : Prop :=
  ∀ ε > (0:ℝ), ε.EventuallyClose a L

theorem Sequence.tendsTo_def (a:Sequence) (L:ℝ) :
  a.TendsTo L ↔ ∀ ε > (0:ℝ), ε.EventuallyClose a L := by rfl

/-- Exercise 6.1.2 -/
theorem Sequence.tendsTo_iff (a:Sequence) (L:ℝ) :
  a.TendsTo L ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| ≤ ε := by
  rw [tendsTo_def]
  constructor
  . intro h ε hε
    have h:=h ε hε
    choose N hN using h
    simp at hN
    use N
    intro n hn
    have hn':=le_trans hN.1 hn
    have:=hN.2 n (by simp [hn,hn'])
    simp [hn,hn'] at this
    exact this
  intro h ε hε
  have h:=h ε hε
  choose N hN using h
  simp at hN
  use max N a.m
  simp
  intro n hn
  simp at hn
  have:=hN n hn.1
  simp [hn]
  exact this

noncomputable def seq_6_1_6 : Sequence := (fun (n:ℕ) ↦ 1-(10:ℝ)^(-(n:ℤ)-1):Sequence)

/-- Examples 6.1.6 (0.1 close) -/
example : (0.1:ℝ).CloseSeq seq_6_1_6 1 := by
  rw [seq_6_1_6, Real.CloseSeq.coe]
  intro n
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg]
    rw (occs := .pos [2]) [show (1:ℝ) = 1 - 0 by norm_num]
    gcongr
    positivity
  ), sub_sub_cancel, show (0.1:ℝ) = (10:ℝ)^(-1:ℤ) by norm_num]
  gcongr <;> grind


/-- Examples 6.1.6 (0.01 not close) -/
example : ¬ (0.01:ℝ).CloseSeq seq_6_1_6 1 := by
  intro h; specialize h 0 (by positivity); simp [seq_6_1_6] at h; norm_num at h

/-- Examples 6.1.6 (0.01 eventually close) -/
example : (0.01:ℝ).EventuallyClose seq_6_1_6 1 := by
  use 1
  simp [seq_6_1_6]
  intro n hn
  simp at hn
  simp [hn,show 0≤n by linarith]
  rw [show (0.01:ℝ)=(10:ℝ)^(-2:ℤ) by norm_num]
  gcongr <;> grind

/-- Examples 6.1.6 (tends to 1) -/
example : seq_6_1_6.TendsTo 1 := by
  rw [Sequence.tendsTo_def]
  intro ε hε
  choose N hN using exists_nat_gt (1/ε)
  field_simp at hN
  use N
  simp [seq_6_1_6]
  intro n hn
  simp at hn
  have:n≥0:=by linarith
  lift n to ℕ using this
  simp at hn
  simp [hn]
  rw [show -(n:ℤ)-1=-(n+1:ℕ) by simp; ring,zpow_neg]
  field_simp
  rw [zpow_natCast]
  have:(10:ℝ)^(n+1)≥N:=by
    have:10^(n+1)≥N:=by
      have:∀N,10^(N+1)≥N:=by
        intro N
        induction N with
        | zero=>simp
        | succ N ih=>
          rw [pow_succ]
          grind
      have:=this N
      have:10^(n+1)≥10^(N+1):=by gcongr; simp
      linarith
    exact_mod_cast this
  nlinarith

/-- Proposition 6.1.7 (Uniqueness of limits) -/
theorem Sequence.tendsTo_unique (a:Sequence) {L L':ℝ} (h:L ≠ L') :
    ¬ (a.TendsTo L ∧ a.TendsTo L') := by
  -- This proof is written to follow the structure of the original text.
  by_contra this
  choose hL hL' using this
  replace h : L - L' ≠ 0 := by grind
  replace h : |L-L'| > 0 := by positivity
  set ε := |L-L'| / 3
  have hε : ε > 0 := by positivity
  rw [tendsTo_iff] at hL hL'
  specialize hL ε hε; choose N hN using hL
  specialize hL' ε hε; choose M hM using hL'
  set n := max N M
  specialize hN n (by omega)
  specialize hM n (by omega)
  have : |L-L'| ≤ 2 * |L-L'|/3 := calc
    _ = dist L L' := by rw [Real.dist_eq]
    _ ≤ dist L (a.seq n) + dist (a.seq n) L' := dist_triangle _ _ _
    _ ≤ ε + ε := by rw [←Real.dist_eq] at hN hM; rw [dist_comm] at hN; gcongr
    _ = 2 * |L-L'|/3 := by grind
  linarith

/-- Definition 6.1.8 (Convergent) -/
abbrev Sequence.Convergent (a:Sequence) : Prop := ∃ L, a.TendsTo L

/-- Definition 6.1.8 (Convergent, def) -/
theorem Sequence.convergent_def (a:Sequence) : a.Convergent ↔ ∃ L, a.TendsTo L := by rfl

/-- Definition 6.1.8 (Divergent) -/
abbrev Sequence.Divergent (a:Sequence) : Prop := ¬ a.Convergent

/-- Definition 6.1.8 (Divergent, def) -/
theorem Sequence.divergent_def (a:Sequence) : a.Divergent ↔ ¬ a.Convergent := by rfl

open Classical in
/--
  Definition 6.1.8.  We give the limit of a sequence the junk value of {lean}`0` if it is not convergent.
-/
noncomputable abbrev lim (a:Sequence) : ℝ := if h: a.Convergent then h.choose else 0

/-- Definition 6.1.8 (lim, def) -/
theorem Sequence.lim_def {a:Sequence} (h: a.Convergent) : a.TendsTo (lim a) := by
  simp [lim, h]; exact h.choose_spec

/-- Definition 6.1.8 (lim, characterization) -/
theorem Sequence.lim_eq {a:Sequence} {L:ℝ} :
a.TendsTo L ↔ a.Convergent ∧ lim a = L := by
  constructor
  . intro h; by_contra! eq
    have : a.Convergent := by rw [convergent_def]; use L
    replace eq := a.tendsTo_unique (eq this)
    apply lim_def at this; tauto
  intro ⟨ h, rfl ⟩; convert lim_def h


/-- Proposition 6.1.11 -/
theorem Sequence.lim_harmonic :
    ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence).Convergent ∧ lim ((fun (n:ℕ) ↦ (n+1:ℝ)⁻¹):Sequence) = 0 := by
  -- This proof is written to follow the structure of the original text.
  rw [←lim_eq, tendsTo_iff]
  intro ε hε
  choose N hN using exists_int_gt (1 / ε); use N; intro n hn
  have hNpos : (N:ℝ) > 0 := by apply LT.lt.trans _ hN; positivity
  simp at hNpos
  have hnpos : n ≥ 0 := by linarith
  simp [hnpos, abs_inv]
  calc
    _ ≤ (N:ℝ)⁻¹ := by
      rw [inv_le_inv₀] <;> try positivity
      calc
        _ ≤ (n:ℝ) := by simp [hn]
        _ = (n.toNat:ℤ) := by simp [hnpos]
        _ = n.toNat := rfl
        _ ≤ (n.toNat:ℝ) + 1 := by linarith
        _ ≤ _ := le_abs_self _
    _ ≤ ε := by
      rw [inv_le_comm₀] <;> try positivity
      rw [←inv_eq_one_div _] at hN; order

/-- Proposition 6.1.12 / Exercise 6.1.5 -/
theorem Sequence.IsCauchy.convergent {a:Sequence} (h:a.Convergent) : a.IsCauchy := by
  choose L hL using h
  intro ε hε
  have hL:=hL (ε/2) (by simp [hε])
  choose N hN using hL
  use N
  simp [hN]
  intro x hx y hy
  simp at hx hy
  simp [hx,hy,dist]
  have hxL:=hN.2 x (by simp [hx])
  have hyL:=hN.2 y (by simp [hy])
  simp [hx,hy,dist] at hxL hyL
  rw [abs_sub_comm] at hyL
  have:=abs_add_le (a.seq x-L) (L-a.seq y)
  simp at this
  linarith

/-- Example 6.1.13 (not eventually steady) -/
lemma example_6_1_13 : ¬ (0.1:ℝ).EventuallySteady ((fun n ↦ (-1:ℝ)^n):Sequence) := by
  intro h
  choose N hN using h
  simp at hN
  lift N to ℕ using hN.1
  have:=hN.2 N (by simp) (N+1) (by simp)
  simp [show 0≤(N:ℤ)+1 by linarith,dist] at this
  by_cases h:Even N
  . simp [h] at this
    norm_num at this
  simp at h
  simp [h] at this
  norm_num at this

/-- Example 6.1.13 (not Cauchy) -/
lemma example_6_1_13' : ¬ ((fun n ↦ (-1:ℝ)^n):Sequence).IsCauchy := by
  intro h
  have:=h 0.1 (by linarith)
  exact example_6_1_13 this

/-- Example 6.1.13 (not convergent) -/
lemma example_6_1_13_divergent : ¬ ((fun n ↦ (-1:ℝ)^n):Sequence).Convergent := by
  intro h
  have:=Sequence.IsCauchy.convergent h
  exact example_6_1_13' this

/-- Proposition 6.1.15 / Exercise 6.1.6 (Formal limits are genuine limits) -/
theorem Sequence.lim_eq_LIM {a:ℕ → ℚ} (h: (a:Chapter5.Sequence).IsCauchy) :
    ((a:Chapter5.Sequence):Sequence).TendsTo (Chapter5.Real.equivR (Chapter5.LIM a)) := by
  intro ε hε
  have:=Chapter5.Sequence.difference_approaches_zero h
  choose ε' hε' using exists_rat_btwn hε
  have:=this ε' (mod_cast hε'.1)
  choose N hN using this
  use N
  constructor
  . simp
  intro n hn
  simp at hn
  lift n to ℕ using (by linarith)
  simp at hn
  have hN:=hN n hn
  rw [abs_sub_comm,abs_le] at hN
  simp only [Chapter5.Sequence.n0_coe, Nat.cast_nonneg, sup_of_le_right, ge_iff_le, Nat.cast_le, hn,
    ↓reduceDIte, Chapter5.Sequence.eval_coe_at_int, ↓reduceIte, Int.toNat_natCast,dist]
  rw [abs_le]
  constructor
  . have hN:=hN.1
    rw [←Chapter5.Real.equivR_ratCast,←Chapter5.Real.equivR_sub]
    have:(-ε':ℚ)≤Chapter5.Real.equivR (a n-Chapter5.LIM a):=by
      rw [←Chapter5.Real.equivR_ratCast,Chapter5.Real.equivR_le,show (-ε':ℚ)=-(ε':Chapter5.Real) by simp]
      exact hN
    rw [show (-ε':ℚ)=-(ε':ℝ) by simp] at this
    linarith
  have hN:=hN.2
  rw [←Chapter5.Real.equivR_ratCast,←Chapter5.Real.equivR_sub]
  have:Chapter5.Real.equivR (a n-Chapter5.LIM a)≤ε':=by
    rw [←Chapter5.Real.equivR_ratCast,Chapter5.Real.equivR_le]
    exact hN
  linarith

/-- Definition 6.1.16 (BoundedBy) -/
abbrev Sequence.BoundedBy (a:Sequence) (M:ℝ) : Prop :=
  ∀ n, |a n| ≤ M

/-- Definition 6.1.16 (BoundedBy, def) -/
lemma Sequence.boundedBy_def (a:Sequence) (M:ℝ) :
  a.BoundedBy M ↔ ∀ n, |a n| ≤ M := by rfl

/-- Definition 6.1.16 (IsBounded) -/
abbrev Sequence.IsBounded (a:Sequence) : Prop := ∃ M ≥ 0, a.BoundedBy M

/-- Definition 6.1.16 (IsBounded, def) -/
lemma Sequence.isBounded_def (a:Sequence) :
  a.IsBounded ↔ ∃ M ≥ 0, a.BoundedBy M := by rfl

def Sequence.prefix_max (a:Sequence):ℕ→ℝ
| 0=>
  abs a.seq (a.m+0)
| n+1=>
  max (abs a.seq (a.m+n+1)) (prefix_max a n)

lemma Sequence.prefix_max_ge (a:Sequence) (n:ℕ):∀i≤n,(prefix_max a n)≥abs a.seq (a.m+i):=by
  induction n with
  | zero=>
    simp [prefix_max]
  | succ n ih=>
    intro i hi
    simp [prefix_max]
    by_cases h:i=n+1
    . left
      rw [h,add_assoc,show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by norm_num]
    right
    exact ih i (by omega)

theorem Sequence.bounded_of_cauchy {a:Sequence} (h: a.IsCauchy) : a.IsBounded := by
  have h:=h 1 (by simp)
  choose N hN using h
  have:N-a.m≥0:=by linarith
  have hi:=Int.toNat_of_nonneg this
  set i:=(N-a.m).toNat
  use (prefix_max a i)+1
  constructor
  . have:=prefix_max_ge a i 0 (by omega)
    simp at this
    grind
  intro n
  by_cases hn:n≥N
  . have hn':=le_trans hN.1 hn
    have:=hN.2 N (by simp [hN]) n (by simp [hn,hn'])
    simp [hN,hn,dist] at this
    have:=prefix_max_ge a i i (by omega)
    simp [hi] at this
    grind
  simp at hn
  by_cases h:n≥a.m
  . have:n-a.m≥0:=by linarith
    have hj:=Int.toNat_of_nonneg this
    set j:=(n-a.m).toNat
    have:=prefix_max_ge a i j (by linarith)
    simp [hj] at this
    linarith
  simp at h
  have:=a.vanish _ h
  rw [this]
  simp
  have:=prefix_max_ge a i 0 (by omega)
  simp at this
  grind

/-- Corollary 6.1.17 -/
theorem Sequence.bounded_of_convergent {a:Sequence} (h: a.Convergent) : a.IsBounded := by
  have:=IsCauchy.convergent h
  exact bounded_of_cauchy this

/-- Example 6.1.18 (not bounded) -/
lemma example_6_1_18 : ¬ ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).IsBounded := by
  intro h
  choose M hM using h
  choose N hN using exists_nat_ge M
  have:=hM.2 N
  simp at this
  rw [abs_of_nonneg (by linarith)] at this
  linarith

/-- Example 6.1.18 (not convergent) -/
example : ¬ ((fun (n:ℕ) ↦ (n+1:ℝ)):Sequence).Convergent := by
  intro h
  have:=Sequence.bounded_of_convergent h
  exact example_6_1_18 this

instance Sequence.inst_add : Add Sequence where
  add a b := {
    m := min a.m b.m
    seq n := a n + b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.add_eval {a b: Sequence} (n:ℤ) : (a + b) n = a n + b n := rfl

theorem Sequence.add_coe (a b: ℕ → ℝ) : (a:Sequence) + (b:Sequence) = (fun n ↦ a n + b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(a) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_add {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) :
  (a+b).TendsTo (X+Y) := by
  intro ε hε
  have ha:=ha (ε/2) (by simp [hε])
  choose N hN using ha
  have hb:=hb (ε/2) (by simp [hε])
  choose M hM using hb
  use max N M
  constructor
  . simp
    have:(a+b).m=min a.m b.m:=by rfl
    rw [this]
    simp [hN]
  intro n hn
  simp at hn
  have hna:n≥a.m:=by linarith
  have hnb:n≥b.m:=by linarith
  have hN:=hN.2 n (by simp [hn,hna])
  have hM:=hM.2 n (by simp [hn,hnb])
  simp [hn,dist]
  simp [hn,hna,hnb,dist] at hN hM
  have:=abs_add_le (a.seq n-X) (b.seq n-Y)
  ring_nf at this ⊢
  linarith

theorem Sequence.lim_add {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
  (a + b).Convergent ∧ lim (a + b) = lim a + lim b := by
  choose X hX using ha
  choose Y hY using hb
  have hab:=tendsTo_add hX hY
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]

instance Sequence.inst_mul : Mul Sequence where
  mul a b := {
    m := min a.m b.m
    seq n := a n * b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.mul_eval {a b: Sequence} (n:ℤ) : (a * b) n = a n * b n := rfl

theorem Sequence.mul_coe (a b: ℕ → ℝ) : (a:Sequence) * (b:Sequence) = (fun n ↦ a n * b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(b) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_mul {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) :
    (a * b).TendsTo (X * Y) := by
  choose V hV using bounded_of_convergent <| lim_eq.mp hb |>.1
  intro ε hε
  have ha:=ha (ε/(2*(V+1))) (by simp [hε]; linarith)
  choose N hN using ha
  have hb:=hb (ε/(2*(|X|+1))) (by simp [hε]; have:=abs_nonneg X; linarith)
  choose M hM using hb
  use max N M
  constructor
  . simp
    have:(a*b).m=min a.m b.m:=rfl
    rw [this]
    simp [hN]
  intro n hn
  simp at hn
  simp [hn,dist]
  have:n≥a.m:=by linarith
  have hN:=hN.2 n (by simp [hn,this])
  simp [hn,this,dist] at hN
  have:n≥b.m:=by linarith
  have hM:=hM.2 n (by simp [hn,this])
  simp [hn,this,dist] at hM
  have hV:=hV.2 n
  have:|a.seq n*b.seq n-X*b.seq n|≤ε/2:=by
    have:V+1>0:=by linarith
    field_simp at hN ⊢
    rw [abs_mul,←mul_assoc,mul_comm 2]
    have:|b.seq n|<V+1:=by linarith
    have:(|a.seq n-X|)*2≥0:=by simp
    nlinarith
  have:|X*b.seq n-X*Y|≤ε/2:=by
    field_simp at hM ⊢
    rw [abs_mul,←mul_assoc,mul_comm 2]
    have:(|b.seq n-Y|)*2≥0:=by simp
    nlinarith
  have:=abs_add_le (a.seq n*b.seq n-X*b.seq n) (X*b.seq n-X*Y)
  simp at this
  linarith

theorem Sequence.lim_mul {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (a * b).Convergent ∧ lim (a * b) = lim a * lim b := by
  choose X hX using ha
  choose Y hY using hb
  have hab:=tendsTo_mul hX hY
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]


instance Sequence.inst_smul : SMul ℝ Sequence where
  smul c a := {
    m := a.m
    seq n := c * a n
    vanish n hn := by simp [a.vanish n hn]
  }

@[simp]
theorem Sequence.smul_eval {a: Sequence} (c: ℝ) (n:ℤ) : (c • a) n = c * a n := rfl

theorem Sequence.smul_coe (c:ℝ) (a:ℕ → ℝ) : (c • (a:Sequence)) = (fun n ↦ c * a n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h, HSMul.hSMul, SMul.smul]

/-- Theorem 6.1.19(c) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_smul (c:ℝ) {a:Sequence} {L:ℝ} (ha: a.TendsTo L) :
    (c • a).TendsTo (c * L) := by
  by_cases hc:c=0
  . rw [hc]
    intro ε hε
    use a.m
    rw [show ((0:ℝ)•a).m=a.m by rfl]
    simp
    intro n hn
    simp [hε.le]
  intro ε hε
  have ha:=ha (ε/|c|) (by simp [hε,hc])
  choose N hN using ha
  use N
  rw [show (c•a).m=a.m by rfl]
  simp [hN]
  intro n hn
  simp at hn
  have:n≥a.m:=by linarith
  have hN:=hN.2 n (by simp [hn,this])
  simp [hn,this,dist] at hN
  field_simp at hN
  simp [hn,dist]
  rw [←mul_sub,abs_mul,mul_comm]
  exact hN

theorem Sequence.lim_smul (c:ℝ) {a:Sequence} (ha: a.Convergent) :
    (c • a).Convergent ∧ lim (c • a) = c * lim a := by
  choose X hX using ha
  have hc:=tendsTo_smul c hX
  have ha:=lim_eq.mp hX
  have hc:=lim_eq.mp hc
  simp [hc,ha]

instance Sequence.inst_sub : Sub Sequence where
  sub a b := {
    m := min a.m b.m
    seq n := a n - b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.sub_eval {a b: Sequence} (n:ℤ) : (a - b) n = a n - b n := rfl

theorem Sequence.sub_coe (a b: ℕ → ℝ) : (a:Sequence) - (b:Sequence) = (fun n ↦ a n - b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(d) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_sub {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) :
    (a - b).TendsTo (X - Y) := by
  intro ε hε
  have ha:=ha (ε/2) (by simp [hε])
  choose N hN using ha
  have hb:=hb (ε/2) (by simp [hε])
  choose M hM using hb
  use max N M
  constructor
  . simp
    have:(a-b).m=min a.m b.m:=by rfl
    rw [this]
    simp [hN]
  intro n hn
  simp at hn
  have hna:n≥a.m:=by linarith
  have hnb:n≥b.m:=by linarith
  have hN:=hN.2 n (by simp [hn,hna])
  have hM:=hM.2 n (by simp [hn,hnb])
  simp [hn,dist]
  simp [hn,hna,hnb,dist] at hN hM
  rw [abs_sub_comm] at hM
  have:=abs_add_le (a.seq n-X) (Y-b.seq n)
  ring_nf at this ⊢
  linarith

theorem Sequence.LIM_sub {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (a - b).Convergent ∧ lim (a - b) = lim a - lim b := by
  choose X hX using ha
  choose Y hY using hb
  have hab:=tendsTo_sub hX hY
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]

noncomputable instance Sequence.inst_inv : Inv Sequence where
  inv a := {
    m := a.m
    seq n := (a n)⁻¹
    vanish n hn := by simp [a.vanish n hn]
  }

@[simp]
theorem Sequence.inv_eval {a: Sequence} (n:ℤ) : (a⁻¹) n = (a n)⁻¹ := rfl

theorem Sequence.inv_coe (a: ℕ → ℝ) : (a:Sequence)⁻¹ = (fun n ↦ (a n)⁻¹) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(e) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_inv {a:Sequence} {L:ℝ} (ha: a.TendsTo L) (hnon: L ≠ 0) :
    (a⁻¹).TendsTo (L⁻¹) := by
  intro ε hε
  have hL:|L| >0:=by simp [hnon]
  have ha:=ha (min (|L|/2) ((ε*|L| * |L|)/2) ) (by simp [hnon,hε])
  choose N hN using ha
  use N
  rw [show a⁻¹.m=a.m by rfl]
  simp [hN]
  intro n hn
  simp at hn
  have:n≥a.m:=by linarith
  have hN:=hN.2 n (by simp [hn,this])
  simp [hn,this,dist] at hN
  have h:|a.seq n|≥|L|/2:=by grind
  have:|a.seq n| >0:=by linarith
  simp at this
  simp [hn,dist]
  have:(a.seq n)⁻¹-L⁻¹=(L-a.seq n)/((a.seq n)*L):=by field_simp
  rw [this,abs_div,abs_sub_comm,abs_mul]
  have hN:=hN.2
  have:|a.seq n-L|/(|a.seq n| * |L|)≤|a.seq n-L|/(|L|/2 * |L|):=by
    field_simp at h ⊢
    have:=abs_nonneg (a.seq n-L)
    nlinarith
  have:|a.seq n-L|/(|L|/2 * |L|)≤ε:=by
    field_simp at hN ⊢
    exact hN
  linarith

theorem Sequence.lim_inv {a:Sequence} (ha: a.Convergent) (hnon: lim a ≠ 0) :
  (a⁻¹).Convergent ∧ lim (a⁻¹) = (lim a)⁻¹ := by
  choose X hX using ha
  have ha:=lim_eq.mp hX
  rw [ha.2] at hnon
  have hc:=tendsTo_inv hX hnon
  have hc:=lim_eq.mp hc
  simp [hc,ha]

noncomputable instance Sequence.inst_div : Div Sequence where
  div a b := {
    m := min a.m b.m
    seq n := a n / b n
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.div_eval {a b: Sequence} (n:ℤ) : (a / b) n = a n / b n := rfl

theorem Sequence.div_coe (a b: ℕ → ℝ) : (a:Sequence) / (b:Sequence) = (fun n ↦ a n / b n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(f) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_div {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) (hnon: Y ≠ 0) :
    (a / b).TendsTo (X / Y) := by
  have:=tendsTo_inv hb hnon
  have h:=tendsTo_mul ha this
  field_simp at h
  have:a/b=a*b⁻¹:=by
    ext n
    . rfl
    simp
    field_simp
  rw [this]
  exact h

theorem Sequence.lim_div {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) (hnon: lim b ≠ 0) :
  (a / b).Convergent ∧ lim (a / b) = lim a / lim b := by
  choose X hX using ha
  choose Y hY using hb
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  rw [hb.2] at hnon
  have hab:=tendsTo_div hX hY hnon
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]

instance Sequence.inst_max : Max Sequence where
  max a b := {
    m := min a.m b.m
    seq n := max (a n) (b n)
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.max_eval {a b: Sequence} (n:ℤ) : (a ⊔ b) n = (a n) ⊔ (b n) := rfl

theorem Sequence.max_coe (a b: ℕ → ℝ) : (a:Sequence) ⊔ (b:Sequence) = (fun n ↦ max (a n) (b n)) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(g) (limit laws).  The {name}`Sequence.TendsTo` version is more usable than the {name}`lim` version
    in applications. -/
theorem Sequence.tendsTo_max {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) :
    (max a b).TendsTo (max X Y) := by
  rcases lt_trichotomy X Y with h|h|h
  . have:max X Y=Y:=by simp [h.le]
    rw [this]
    intro ε hε
    have ha:=ha (min ε ((Y-X)/2)) (by simp [hε,h])
    choose N hN using ha
    have hb:=hb (min ε ((Y-X)/2)) (by simp [hε,h])
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(max a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    have han:a.seq n≤Y-(Y-X)/2:=by grind
    have hbn:b.seq n≥Y-(Y-X)/2:=by grind
    have hba:=le_trans han hbn
    simp [hn,dist,hba,hM]
  . rw [h]
    simp
    intro ε hε
    have ha:=ha ε hε
    choose N hN using ha
    have hb:=hb ε hε
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(max a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    simp [hn,dist]
    grind
  . have:max X Y=X:=by simp [h.le]
    rw [this]
    intro ε hε
    have ha:=ha (min ε ((X-Y)/2)) (by simp [hε,h])
    choose N hN using ha
    have hb:=hb (min ε ((X-Y)/2)) (by simp [hε,h])
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(max a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    have han:a.seq n≥X-(X-Y)/2:=by grind
    have hbn:b.seq n≤X-(X-Y)/2:=by grind
    have hba:=le_trans hbn han
    simp [hn,dist,hba,hN]

theorem Sequence.lim_max {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (max a b).Convergent ∧ lim (max a b) = max (lim a) (lim b) := by
  choose X hX using ha
  choose Y hY using hb
  have hab:=tendsTo_max hX hY
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]

instance Sequence.inst_min : Min Sequence where
  min a b := {
    m := min a.m b.m
    seq n := min (a n) (b n)
    vanish n hn := by simp [a.vanish n (by grind), b.vanish n (by grind)]
  }

@[simp]
theorem Sequence.min_eval {a b: Sequence} (n:ℤ) : (a ⊓ b) n = (a n) ⊓ (b n) := rfl

theorem Sequence.min_coe (a b: ℕ → ℝ) : (a:Sequence) ⊓ (b:Sequence) = (fun n ↦ min (a n) (b n)) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h]

/-- Theorem 6.1.19(h) (limit laws) -/
theorem Sequence.tendsTo_min {a b:Sequence} {X Y:ℝ} (ha: a.TendsTo X) (hb: b.TendsTo Y) :
    (min a b).TendsTo (min X Y) := by
  rcases lt_trichotomy X Y with h|h|h
  . have:min X Y=X:=by simp [h.le]
    rw [this]
    intro ε hε
    have ha:=ha (min ε ((Y-X)/2)) (by simp [hε,h])
    choose N hN using ha
    have hb:=hb (min ε ((Y-X)/2)) (by simp [hε,h])
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(min a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    have han:a.seq n≤Y-(Y-X)/2:=by grind
    have hbn:b.seq n≥Y-(Y-X)/2:=by grind
    have hba:=le_trans han hbn
    simp [hn,dist,hba,hN]
  . rw [h]
    simp
    intro ε hε
    have ha:=ha ε hε
    choose N hN using ha
    have hb:=hb ε hε
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(min a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    simp [hn,dist]
    grind
  . have:min X Y=Y:=by simp [h.le]
    rw [this]
    intro ε hε
    have ha:=ha (min ε ((X-Y)/2)) (by simp [hε,h])
    choose N hN using ha
    have hb:=hb (min ε ((X-Y)/2)) (by simp [hε,h])
    choose M hM using hb
    use max N M
    constructor
    . simp
      have:(min a b).m=min a.m b.m:=rfl
      rw [this]
      simp [hN]
    intro n hn
    simp at hn
    have:n≥a.m:=by linarith
    have hN:=hN.2 n (by simp [hn,this])
    simp [hn,this,dist] at hN
    have:n≥b.m:=by linarith
    have hM:=hM.2 n (by simp [hn,this])
    simp [hn,this,dist] at hM
    have han:a.seq n≥X-(X-Y)/2:=by grind
    have hbn:b.seq n≤X-(X-Y)/2:=by grind
    have hba:=le_trans hbn han
    simp [hn,dist,hba,hM]

theorem Sequence.lim_min {a b:Sequence} (ha: a.Convergent) (hb: b.Convergent) :
    (min a b).Convergent ∧ lim (min a b) = min (lim a) (lim b) := by
  choose X hX using ha
  choose Y hY using hb
  have hab:=tendsTo_min hX hY
  have ha:=lim_eq.mp hX
  have hb:=lim_eq.mp hY
  have hab:=lim_eq.mp hab
  simp [hab,ha,hb]

/-- Exercise 6.1.1 -/
theorem Sequence.mono_if {a: ℕ → ℝ} (ha: ∀ n, a (n+1) > a n) {n m:ℕ} (hnm: m > n) : a m > a n := by
  have:∀i>0,a (n+i)>a n:=by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      intro _
      by_cases h:i>0
      . have ih:=ih h
        have:=ha (n+i)
        rw [←add_assoc]
        linarith
      have h:i=0:=by omega
      rw [h]
      simp
      exact ha n
  have:=this (m-n)
  simp [hnm,hnm.le] at this
  exact this

/-- Exercise 6.1.3 -/
theorem Sequence.tendsTo_of_from {a: Sequence} {c:ℝ} (m:ℤ) :
    a.TendsTo c ↔ (a.from m).TendsTo c := by
  constructor
  . intro h ε hε
    have h:=h ε hε
    choose N hN using h
    use max N m
    constructor
    . simp [hN]
      grind
    intro n hn
    simp at hn
    simp [hn]
    have hN:=hN.2 n (by simp [hn])
    simp [hn] at hN
    exact hN
  intro h ε hε
  have h:=h ε hε
  choose N hN using h
  simp at hN
  use N
  simp [hN]
  intro n hn
  simp at hn
  simp [hn]
  have hmn:m≤n:=by linarith
  have:=hN.2 n (by simp [hn,hmn])
  simp [hn,hmn] at this
  exact this

/-- Exercise 6.1.4 -/
theorem Sequence.tendsTo_of_shift {a: Sequence} {c:ℝ} (k:ℕ) :
    a.TendsTo c ↔ (Sequence.mk' a.m (fun n : {n // n ≥ a.m} ↦ a (n+k))).TendsTo c := by
  constructor
  . intro h ε hε
    have h:=h ε hε
    choose N hN using h
    use N
    constructor
    . simp
      linarith
    intro n hn
    simp at hn
    simp [hn]
    have hnk:n + ↑k ≥ (a.from N).m:=by simp; grind
    have:=hN.2 (n+k) hnk
    simp at hnk
    simp [hnk] at this
    exact this
  intro h ε hε
  have h:=h ε hε
  choose N hN using h
  simp at hN
  use N+k
  constructor
  . linarith
  intro n hn
  simp at hn
  simp [hn]
  have hNn:N≤n-k:=by linarith
  have han:a.m≤n-k:=by linarith
  have hN:=hN.2 (n-k) (by simp [hNn,han])
  simp [hNn,han] at hN
  exact hN

/-- Exercise 6.1.7 -/
theorem Sequence.isBounded_of_rat (a: Chapter5.Sequence) :
    a.IsBounded ↔ (a:Sequence).IsBounded := by
  constructor
  . intro h
    choose M hM using h
    use M
    simp [hM]
    intro n
    have:=hM.2 n
    simp
    exact_mod_cast this
  intro h
  choose M hM using h
  choose M' hM' using exists_nat_ge M
  use M'
  simp
  intro n
  have:=hM.2 n
  simp at this
  have:=le_trans this hM'
  exact_mod_cast this

/-- Exercise 6.1.9 -/
theorem Sequence.lim_div_fail :
    ∃ a b, a.Convergent
    ∧ b.Convergent
    ∧ lim b = 0
    ∧ ¬ ((a / b).Convergent ∧ lim (a / b) = lim a / lim b) := by
  let a:ℕ→ℝ:=fun n↦1
  have ha:(a:Sequence).TendsTo 1:=by
    intro ε hε
    use 0
    simp
    intro n hn
    simp at hn
    simp [hn,a,hε.le]
  let b:ℕ→ℝ:=fun n↦((-1)^n)/(n+1)
  have hb:(b:Sequence).TendsTo 0:=by
    intro ε hε
    choose N hN using exists_nat_ge (1/ε)
    use N
    simp
    intro n hn
    simp at hn
    have:0≤n:=by linarith
    lift n to ℕ using this
    simp [hn,b]
    field_simp at hN ⊢
    rw [abs_of_nonneg (by linarith)]
    have:(N:ℝ)≤n:=mod_cast hn
    nlinarith
  have ha':=lim_eq.mp ha
  have hb':=lim_eq.mp hb
  refine ⟨a,b,ha'.1,hb'.1,hb'.2,?_⟩
  intro h
  have h:=h.1
  choose X hX using h
  have:=hX 0.5 (by linarith)
  choose N hN using this
  have hN0:N≥0:=by
    have:(a/b:Sequence).m=0:=rfl
    linarith
  lift N to ℕ using hN0
  have h1:=hN.2 N (by simp [hN])
  simp [hN,dist,a,b] at h1
  have h2:=hN.2 (N+1) (by simp [hN])
  simp [hN,show 0≤(N:ℤ)+1 by omega,dist,a,b] at h2
  rw [abs_sub_comm] at h2
  by_cases h:Even N
  . simp [h] at h1 h2
    ring_nf at h1 h2
    have:=abs_add_le (1+(N-X)) (2+N+X)
    ring_nf at this
    have:|3+(N:ℝ)*2|≤1:=by linarith
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  simp at h
  simp [h] at h1 h2
  ring_nf at h1 h2
  have:=abs_add_le (-1+(-N-X)) (-2-N+X)
  ring_nf at this
  have:|-3-(N:ℝ)*2|≤1:=by linarith
  rw [abs_of_nonpos (by linarith)] at this
  simp at this
  linarith

theorem Chapter5.Sequence.IsCauchy_iff (a:Chapter5.Sequence) :
    a.IsCauchy ↔ ∀ ε > (0:ℝ), ∃ N ≥ a.n₀, ∀ n ≥ N, ∀ m ≥ N, |a n - a m| ≤ ε := by
  constructor
  . intro h ε hε
    choose ε' hε' using exists_rat_btwn hε
    have h:=h ε' (mod_cast hε'.1)
    choose N hN using h
    use N
    simp [hN]
    intro n hn m hm
    have hn':=le_trans hN.1 hn
    have hm':=le_trans hN.1 hm
    have:=hN.2 n (by simp [hn,hn']) m (by simp [hm,hm'])
    simp [hn,hn',hm,hm',Rat.Close] at this
    have:|(a.seq n-a.seq m:ℝ)|≤(ε':ℝ):=mod_cast this
    linarith
  intro h ε hε
  have h:=h ε (mod_cast hε)
  choose N hN using h
  use N
  simp [hN]
  intro n hn m hm
  simp at hn hm
  have:=hN.2 n hn.2 m hm.2
  simp [hn,hm,Rat.Close]
  exact_mod_cast this
end Chapter6

-- additional definitions for exercise 6.1.10
abbrev Real.SeqCloseSeq (ε: ℝ) (a b: Chapter5.Sequence) : Prop :=
  ∀ n, n ≥ a.n₀ → n ≥ b.n₀ → ε.Close (a n) (b n)

abbrev Real.SeqEventuallyClose (ε: ℝ) (a b: Chapter5.Sequence): Prop :=
  ∃ N, ε.SeqCloseSeq (a.from N) (b.from N)

-- extended definition of rational sequences equivalence but with positive real ε
abbrev Chapter5.Sequence.RatEquiv (a b: ℕ → ℚ) : Prop :=
  ∀ (ε:ℝ), ε > 0 → ε.SeqEventuallyClose (a:Chapter5.Sequence) (b:Chapter5.Sequence)

namespace Chapter6
/-- Exercise 6.1.10 -/
theorem Chapter5.Sequence.equiv_rat (a b: ℕ → ℚ) :
  Chapter5.Sequence.Equiv a b ↔ Chapter5.Sequence.RatEquiv a b := by
  constructor
  . intro h ε hε
    rw [Chapter5.Sequence.equiv_iff] at h
    choose ε' hε' using exists_rat_btwn hε
    have h:=h ε' (mod_cast hε'.1)
    choose N hN using h
    use N
    intro n hn _
    simp at hn
    have hn0:0≤n:=by linarith
    lift n to ℕ using hn0
    simp at hn
    simp [hn,dist]
    have hN:=hN n hn
    have:|(a n-b n:ℝ)|≤(ε':ℝ):=mod_cast hN
    linarith
  intro h
  rw [Chapter5.Sequence.equiv_iff]
  intro ε hε
  have h:=h ε <| mod_cast hε
  choose N hN using h
  by_cases h:N≥0
  . lift N to ℕ using h
    use N
    intro n hn
    have hN:=hN n (by simp [hn]) (by simp [hn])
    simp [hn,dist] at hN
    exact_mod_cast hN
  simp at h
  use 0
  intro n hn
  have hn:n≥N:=by linarith
  have hN:=hN n (by simp [hn]) (by simp [hn])
  simp [hn,dist] at hN
  exact_mod_cast hN

end Chapter6
