import Mathlib.Tactic

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 7.1: Finite series

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Technical note: it is convenient in Lean to extend finite sequences (usually by zero) to be
functions on the entire integers.

Main constructions and results of this section:
-/

-- This makes available the convenient notation `∑ n ∈ A, f n` to denote summation of `f n` for
-- `n` ranging over a finite set `A`.
open BigOperators

/-!
- API for summation over finite sets (encoded using Mathlib's {name}`Finset` type), using the
  {name}`Finset.sum` method and the `∑ n ∈ A, f n` notation.
- Fubini's theorem for finite series

We do not attempt to replicate the full API for {name}`Finset.sum` here, but in subsequent sections we
shall make liberal use of this API.

-/

-- This is a technical device to avoid Mathlib's insistence on decidable equality for finite sets.
open Classical

namespace Finset

-- We use `Finset.Icc` to describe finite intervals in the integers. `Finset.mem_Icc` is the
-- standard Mathlib tool for checking membership in such intervals.
#check mem_Icc

/-- Definition 7.1.1 -/
theorem sum_of_empty {n m:ℤ} (h: n < m) (a: ℤ → ℝ) : ∑ i ∈ Icc m n, a i = 0 := by
  rw [sum_eq_zero]; intro _; rw [mem_Icc]; grind

/--
  Definition 7.1.1. This is similar to Mathlib's {name}`Finset.sum_Icc_succ_top` except that the
  latter involves summation over the natural numbers rather than integers.
-/
theorem sum_of_nonempty {n m:ℤ} (h: n ≥ m-1) (a: ℤ → ℝ) :
    ∑ i ∈ Icc m (n+1), a i = ∑ i ∈ Icc m n, a i + a (n+1) := by
  rw [add_comm _ (a (n+1))]
  convert sum_insert _
  . ext; simp; omega
  . infer_instance
  simp

example (a: ℤ → ℝ) (m:ℤ) : ∑ i ∈ Icc m (m-2), a i = 0 := by exact sum_of_empty (by linarith) a

example (a: ℤ → ℝ) (m:ℤ) : ∑ i ∈ Icc m (m-1), a i = 0 := by exact sum_of_empty (by linarith) a

example (a: ℤ → ℝ) (m:ℤ) : ∑ i ∈ Icc m m, a i = a m := by
  have:=sum_of_nonempty (show m-1≥m-1 by simp) a
  simp only [sub_add_cancel] at this
  rw [this]
  simp

example (a: ℤ → ℝ) (m:ℤ) : ∑ i ∈ Icc m (m+1), a i = a m + a (m+1) := by
  have:=sum_of_nonempty (show m≥m-1 by simp) a
  rw [this]
  simp

example (a: ℤ → ℝ) (m:ℤ) : ∑ i ∈ Icc m (m+2), a i = a m + a (m+1) + a (m+2) := by
  have:=sum_of_nonempty (show m+1≥m-1 by omega) a
  ring_nf at this ⊢
  rw [this]
  have:=sum_of_nonempty (show m≥m-1 by simp) a
  ring_nf at this
  rw [this]
  simp
  ring

/-- Remark 7.1.3 -/
example (a: ℤ → ℝ) (m n:ℤ) : ∑ i ∈ Icc m n, a i = ∑ j ∈ Icc m n, a j := rfl

/-- Lemma 7.1.4(a) / Exercise 7.1.1 -/
theorem concat_finite_series {m n p:ℤ} (hmn: m ≤ n+1) (hpn : n ≤ p) (a: ℤ → ℝ) :
  ∑ i ∈ Icc m n, a i + ∑ i ∈ Icc (n+1) p, a i = ∑ i ∈ Icc m p, a i := by
  have:∀j:ℕ,∑ i∈Icc m n,a i+∑ i∈Icc (n+1) (n+j),a i=∑ i∈Icc m (n+j),a i:=by
    intro j
    induction j with
    | zero=>
      simp
    | succ j ih=>
      have:=sum_of_nonempty (show n+j≥n+1-1 by linarith) a
      simp
      rw [←add_assoc,this,←add_assoc,ih]
      have:=sum_of_nonempty (show n+j≥m-1 by linarith) a
      rw [this]
  let j:=(p-n).toNat
  have:=this j
  have hj:n+j=p:=by
    simp [j,hpn]
  rw [hj] at this
  exact this

/-- Lemma 7.1.4(b) / Exercise 7.1.1 -/
theorem shift_finite_series {m n k:ℤ} (a: ℤ → ℝ) :
  ∑ i ∈ Icc m n, a i = ∑ i ∈ Icc (m+k) (n+k), a (i-k) := by
  simp only [←Finset.Ico_succ_right_eq_Icc]
  rw [
    show Order.succ (n+k)=Order.succ n + k by
      simp
      ring
  ]
  exact Finset.sum_Ico_add_right_sub_eq _ _ _ |>.symm

/-- Lemma 7.1.4(c) / Exercise 7.1.1 -/
theorem finite_series_add {m n:ℤ} (a b: ℤ → ℝ) :
  ∑ i ∈ Icc m n, (a i + b i) = ∑ i ∈ Icc m n, a i + ∑ i ∈ Icc m n, b i := by
  have:∀j:ℕ,∑ i∈Icc m (m+j),(a+b <|i)=∑ i∈Icc m (m+j),a i+∑ i∈Icc m (m+j),b i:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      simp at ih ⊢
      rw [
        ←add_assoc,
        sum_of_nonempty (show m+j≥m-1 by omega),
        ih,
        sum_of_nonempty (show m+j≥m-1 by omega),
        sum_of_nonempty (show m+j≥m-1 by omega),
      ]
      ring
  simp at this
  by_cases hn:n<m
  . rw [
      sum_of_empty hn,
      sum_of_empty hn,
      sum_of_empty hn,
    ]
    simp
  simp at hn
  specialize this <| n-m|>.toNat
  simp [hn] at this
  exact this

/-- Lemma 7.1.4(d) / Exercise 7.1.1 -/
theorem finite_series_const_mul {m n:ℤ} (a: ℤ → ℝ) (c:ℝ) :
  ∑ i ∈ Icc m n, c * a i = c * ∑ i ∈ Icc m n, a i := by
  have:∀j:ℕ,∑ i∈Icc m (m+j),c*a i=c*∑ i∈Icc m (m+j),a i:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      simp
      rw [
        ←add_assoc,
        sum_of_nonempty (show m+j≥m-1 by omega),
        sum_of_nonempty (show m+j≥m-1 by omega),
        ih
      ]
      ring
  by_cases hn:n<m
  . rw [
      sum_of_empty hn,
      sum_of_empty hn,
    ]
    simp
  simp at hn
  specialize this <| n-m|>.toNat
  simp [hn] at this
  exact this

/-- Lemma 7.1.4(e) / Exercise 7.1.1 -/
theorem abs_finite_series_le {m n:ℤ} (a: ℤ → ℝ) :
  |∑ i ∈ Icc m n, a i| ≤ ∑ i ∈ Icc m n, |a i| := by
  have:∀j:ℕ,|∑ i∈Icc m (m+j),a i|≤∑ i∈Icc m (m+j),|a i|:=by
    intro j
    induction j with
    | zero=>
      simp
    | succ j ih=>
      simp
      have hj:m+j≥m-1:=by omega
      rw [
        ←add_assoc,
        sum_of_nonempty hj,
        sum_of_nonempty hj,
      ]
      have:=add_le_add_iff_right |a (m+j+1)| |>.mpr ih
      apply le_trans _ this
      exact abs_add_le _ _
  by_cases hn:n<m
  . rw [
      sum_of_empty hn,
      sum_of_empty hn,
    ]
    simp
  simp at hn
  specialize this <| n-m|>.toNat
  simp [hn] at this
  exact this

/-- Lemma 7.1.4(f) / Exercise 7.1.1 -/
theorem finite_series_of_le {m n:ℤ}  {a b: ℤ → ℝ} (h: ∀ i, m ≤ i → i ≤ n → a i ≤ b i) :
  ∑ i ∈ Icc m n, a i ≤ ∑ i ∈ Icc m n, b i := by
  have:∀j:ℕ,m+j≤n→∑ i∈Icc m (m+j),a i≤∑ i∈Icc m (m+j),b i:=by
    intro j
    induction j with
    | zero=>
      simp
      intro hmn
      exact h m (by simp) hmn
    | succ j ih=>
      by_cases hmj:m+j≤n
      . intro hm
        specialize ih hmj
        simp
        have hj:m+j≥m-1:=by omega
        rw [
          ←add_assoc,
          sum_of_nonempty hj,
          sum_of_nonempty hj
        ]
        specialize h _ (by linarith) hm
        simp at h
        rw [←add_assoc] at h
        nlinarith
      simp at hmj
      intro h
      simp at h
      linarith
  by_cases hn:n<m
  . rw [
      sum_of_empty hn,
      sum_of_empty hn,
    ]
  simp at hn
  specialize this <| n-m|>.toNat
  simp [hn] at this
  exact this

#check sum_congr

set_option maxHeartbeats 420000 in
/--
  Proposition 7.1.8.
-/
theorem finite_series_of_rearrange {n:ℕ} {X':Type*} (X: Finset X') (hcard: X.card = n)
  (f: X' → ℝ) (g h: Icc (1:ℤ) n → X) (hg: Function.Bijective g) (hh: Function.Bijective h) :
    ∑ i ∈ Icc (1:ℤ) n, (if hi:i ∈ Icc (1:ℤ) n then f (g ⟨ i, hi ⟩) else 0)
    = ∑ i ∈ Icc (1:ℤ) n, (if hi: i ∈ Icc (1:ℤ) n then f (h ⟨ i, hi ⟩) else 0) := by
  -- This proof is written to broadly follow the structure of the original text.
  revert X n; intro n
  induction' n with n hn
  . simp
  intro X hX g h hg hh
  -- A technical step: we extend g, h to the entire integers using a slightly artificial map π
  set π : ℤ → Icc (1:ℤ) (n+1) :=
    fun i ↦ if hi: i ∈ Icc (1:ℤ) (n+1) then ⟨ i, hi ⟩ else ⟨ 1, by simp ⟩
  have hπ (g : Icc (1:ℤ) (n+1) → X) :
      ∑ i ∈ Icc (1:ℤ) (n+1), (if hi:i ∈ Icc (1:ℤ) (n+1) then f (g ⟨ i, hi ⟩) else 0)
      = ∑ i ∈ Icc (1:ℤ) (n+1), f (g (π i)) := by
    apply sum_congr rfl _
    intro i hi; simp [hi, π, -mem_Icc]
  simp [-mem_Icc, hπ]
  rw [sum_of_nonempty (by linarith) _]
  set x := g (π (n+1))
  have ⟨⟨j, hj'⟩, hj⟩ := hh.surjective x
  simp at hj'; obtain ⟨ hj1, hj2 ⟩ := hj'
  set h' : ℤ → X := fun i ↦ if (i:ℤ) < j then h (π i) else h (π (i+1))
  have : ∑ i ∈ Icc (1:ℤ) (n + 1), f (h (π i)) = ∑ i ∈ Icc (1:ℤ) n, f (h' i) + f x := calc
    _ = ∑ i ∈ Icc (1:ℤ) j, f (h (π i)) + ∑ i ∈ Icc (j+1:ℤ) (n + 1), f (h (π i)) := by
      symm; apply concat_finite_series <;> linarith
    _ = ∑ i ∈ Icc (1:ℤ) (j-1), f (h (π i)) + f ( h (π j) )
        + ∑ i ∈ Icc (j+1:ℤ) (n + 1), f (h (π i)) := by
      congr; convert sum_of_nonempty _ _ <;> simp [hj1]
    _ = ∑ i ∈ Icc (1:ℤ) (j-1), f (h (π i)) + f x + ∑ i ∈ Icc (j:ℤ) n, f (h (π (i+1))) := by
      congr 1
      . simp [←hj, π,hj1, hj2]
      symm; convert shift_finite_series _; simp
    _ = ∑ i ∈ Icc (1:ℤ) (j-1), f (h (π i)) + ∑ i ∈ Icc (j:ℤ) n, f (h (π (i+1))) + f x := by abel
    _ = ∑ i ∈ Icc (1:ℤ) (j-1), f (h' i) + ∑ i ∈ Icc (j:ℤ) n, f (h' i) + f x := by
      congr 2
      all_goals apply sum_congr rfl _; intro i hi; simp [h'] at *
      . simp [show i < j by linarith]
      simp [show ¬ i < j by linarith]
    _ = _ := by congr; convert concat_finite_series _ _ _ <;> linarith
  rw [this]
  congr 1
  have g_ne_x {i:ℤ} (hi : i ∈ Icc (1:ℤ) n) : g (π i) ≠ x := by
    simp at hi
    simp [x, hg.injective.eq_iff, π, hi.1, show i ≤ n+1 by linarith]
    linarith
  have h'_ne_x {i:ℤ} (hi : i ∈ Icc (1:ℤ) n) : h' i ≠ x := by
    simp at hi
    have hi' : 0 ≤ i := by linarith
    have hi'' : i ≤ n+1 := by linarith
    by_cases hlt: i < j <;> by_contra! heq
    all_goals simp [h', hlt, ←hj, hh.injective.eq_iff, ←Subtype.val_inj,
                    π, hi.1, hi.2, hi',hi''] at heq
    . linarith
    contrapose! hlt; linarith
  set gtil : Icc (1:ℤ) n → X.erase x :=
    fun i ↦ ⟨ (g (π i)).val, by simp [mem_erase, g_ne_x] ⟩
  set htil : Icc (1:ℤ) n → X.erase x :=
    fun i ↦ ⟨ (h' i).val, by simp [mem_erase, h'_ne_x] ⟩
  set ftil : X.erase x → ℝ := fun y ↦ f y.val
  have why : Function.Bijective gtil := by
    constructor
    . intro i j hij
      simp [gtil] at hij
      apply hg.injective at hij
      have hi:i.val∈Icc 1 (n+1:ℤ):=by
        have hi:=mem_Icc.mp i.property
        simp [hi]
        omega
      have hj:j.val∈Icc 1 (n+1:ℤ):=by
        have hj:=mem_Icc.mp j.property
        simp [hj]
        omega
      simp only [π,hi,hj] at hij
      simp at hij
      exact hij
    intro k
    have hk:=k.property
    rw [mem_erase] at hk
    let invk:=Function.surjInv hg.surjective ⟨k.val,by
      exact hk.2
    ⟩
    have hinvk:=invk.property
    rw [mem_Icc] at hinvk
    simp at hinvk
    use ⟨invk.val,by
      simp
      by_cases hn:(invk:ℤ)≤n
      . exact ⟨hinvk.1,hn⟩
      simp at hn
      have hn:(invk:ℤ)=n+1:=by omega
      have hx:g (π invk)=x:=by
        simp [x,hn]
      simp [π,hinvk] at hx
      simp only [invk,Function.surjInv_eq hg.surjective] at hx
      exfalso
      apply hk.1
      exact congrArg Subtype.val hx
    ⟩
    simp [gtil,π,hinvk]
    simp only [invk,Function.surjInv_eq hg.surjective]
  have why2 : Function.Bijective htil := by
    constructor
    . intro a b hab
      have han:=a.property
      have hbn:=b.property
      rw [mem_Icc] at han hbn
      have han1:a.val∈Icc 1 (n+1:ℤ):=by
        simp [han]
        omega
      have hbn1:b.val∈Icc 1 (n+1:ℤ):=by
        simp [hbn]
        omega
      simp at han hbn han1 hbn1
      simp [htil,h'] at hab
      by_cases ha:a.val<j
      . simp [ha,π,han1] at hab
        by_cases hb:b.val<j
        . simp [hb,hbn1] at hab
          apply hh.injective at hab
          simp at hab
          exact hab
        simp [hb,hbn,show 0≤b.val by omega] at hab
        apply hh.injective at hab
        simp at hab
        simp at hb
        linarith
      simp [ha,π,han,show 0≤a.val by omega] at hab
      by_cases hb:b.val<j
      . simp [hb,hbn1] at hab
        apply hh.injective at hab
        simp at hab
        simp at ha
        linarith
      simp [hb,hbn,show 0≤b.val by omega] at hab
      apply hh.injective at hab
      simp at hab
      exact hab
    intro c
    have hc:=c.property
    rw [mem_erase] at hc
    let invc:=Function.surjInv hh.surjective ⟨c.val,hc.2⟩
    have hinvc:=invc.property
    rw [mem_Icc] at hinvc
    simp at hinvc
    by_cases hcj:invc.val<j
    . have hn1:=lt_of_lt_of_le hcj hj2
      have hn:invc.val≤n:=by omega
      use ⟨invc.val,by
        simp [hinvc,hn]
      ⟩
      simp [htil,h',hcj,π,hinvc]
      simp only [invc,Function.surjInv_eq hh.surjective]
    simp at hcj
    have hcj:j<(invc.val):=by
      rw [lt_iff_le_and_ne]
      simp [hcj]
      intro heq
      have:h ⟨j,hj'⟩=h invc:=by
        congr
      rw [hj] at this
      simp only [invc,Function.surjInv_eq hh.surjective] at this
      have:=congrArg Subtype.val this
      simp at this
      exact hc.1 this.symm
    use ⟨invc.val-1,by
      simp [hinvc]
      exact lt_of_le_of_lt hj1 hcj
    ⟩
    simp [htil,h',show ¬(invc.val≤j) by simp [hcj],π,hinvc]
    simp only [invc,Function.surjInv_eq hh.surjective]
  calc
    _ = ∑ i ∈ Icc (1:ℤ) n, if hi: i ∈ Icc (1:ℤ) n then ftil (gtil ⟨ i, hi ⟩ ) else 0 := by
      apply sum_congr rfl; grind
    _ = ∑ i ∈ Icc (1:ℤ) n, if hi: i ∈ Icc (1:ℤ) n then ftil (htil ⟨ i, hi ⟩ ) else 0 := by
      convert hn _ _ gtil htil why why2
      rw [Finset.card_erase_of_mem _, hX] <;> simp
    _ = _ := by apply sum_congr rfl; grind

/--
  This fact ensures that Definition 7.1.6 would be well-defined even if we did not appeal to the
  existing {name}`Finset.sum` method.
-/
theorem exist_bijection {n:ℕ} {Y:Type*} (X: Finset Y) (hcard: X.card = n) :
    ∃ g: Icc (1:ℤ) n → X, Function.Bijective g := by
  have := Finset.equivOfCardEq (show (Icc (1:ℤ) n).card = X.card by simp [hcard])
  exact ⟨ this, this.bijective ⟩

/-- Definition 7.1.6 -/
theorem finite_series_eq {n:ℕ} {Y:Type*} (X: Finset Y) (f: Y → ℝ) (g: Icc (1:ℤ) n → X)
  (hg: Function.Bijective g) :
    ∑ i ∈ X, f i = ∑ i ∈ Icc (1:ℤ) n, (if hi:i ∈ Icc (1:ℤ) n then f (g ⟨ i, hi ⟩) else 0) := by
  symm
  convert sum_bij (t:=X) (fun i hi ↦ g ⟨ i, hi ⟩ ) _ _ _ _
  . aesop
  . intro _ _ _ _ h; simpa [Subtype.val_inj, hg.injective.eq_iff] using h
  . intro b hb; have := hg.surjective ⟨ b, hb ⟩; grind
  intros; simp_all

/-- Proposition 7.1.11(a) / Exercise 7.1.2 -/
theorem finite_series_of_empty {X':Type*} (f: X' → ℝ) : ∑ i ∈ ∅, f i = 0 := by
  choose g hg using exist_bijection (n:=0) (∅:Finset X') (by simp)
  rw [
    finite_series_eq (∅:Finset X') f g hg,
    sum_of_empty (by simp)
  ]

/-- Proposition 7.1.11(b) / Exercise 7.1.2 -/
theorem finite_series_of_singleton {X':Type*} (f: X' → ℝ) (x₀:X') : ∑ i ∈ {x₀}, f i = f x₀ := by
  choose g hg using exist_bijection (n:=1) ({x₀}:Finset X') (by simp)
  rw [
    finite_series_eq ({x₀}:Finset X') f g hg,
  ]
  simp
  congr
  choose i hgi using hg.surjective ⟨x₀,by simp⟩
  have hi:=i.property
  rw [mem_Icc] at hi
  have:i.val=1:=by omega
  have:g i=g ⟨1,by simp⟩:=by
    congr
    apply Subtype.val_inj.mp
    rw [this]
  rw [this.symm,hgi]

/--
  A technical lemma relating a sum over a finset with a sum over a fintype. Combines well with
  tools such as `map_finite_series` below.
-/
theorem finite_series_of_fintype {X':Type*} (f: X' → ℝ) (X: Finset X') :
    ∑ x ∈ X, f x = ∑ x:X, f x.val := (sum_coe_sort X f).symm

/-- Proposition 7.1.11(c) / Exercise 7.1.2 -/
theorem map_finite_series {X:Type*} [Fintype X] [Fintype Y] (f: X → ℝ) {g:Y → X}
  (hg: Function.Bijective g) :
    ∑ x, f x = ∑ y, f (g y) := by
  choose φ hφ using exist_bijection (Y:=X) (Finset.univ) (rfl)
  let eq:=Equiv.ofBijective g hg
  let γ:=fun i↦(⟨eq.symm <|φ i,by simp⟩:Finset.univ)
  have hγ:Function.Bijective γ:=by
    constructor
    . intro i j hij
      simp [γ] at hij
      apply hφ.injective
      exact hij
    intro y
    choose i hi using hφ.surjective ⟨eq y,by simp⟩
    use i
    simp [γ,hi]
  rw [
    finite_series_eq (Finset.univ) f φ hφ,
    finite_series_eq (Finset.univ) _ γ hγ,
    show g=eq by rfl,
    finite_series_of_rearrange _ rfl f φ (fun i↦⟨eq <|γ i,by simp⟩) hφ (by
      constructor
      . intro i j hij
        simp at hij
        apply hγ.injective
        exact hij
      intro x
      choose i hi using hγ.surjective ⟨eq.symm x,by simp⟩
      use i
      simp [hi]
    )
  ]

-- Proposition 7.1.11(d) is `rfl` in our formalism and is therefore omitted.

/-- Proposition 7.1.11(e) / Exercise 7.1.2 -/
theorem finite_series_of_disjoint_union {Z:Type*} {X Y: Finset Z} (hdisj: Disjoint X Y) (f: Z → ℝ) :
    ∑ z ∈ X ∪ Y, f z = ∑ z ∈ X, f z + ∑ z ∈ Y, f z := by
  have:∀n,∀X:Finset Z,X.card=n→Disjoint X Y→∑ z∈(X∪Y),f z=∑ z∈X,f z+∑ z∈Y,f z:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro X hX hd
      choose x hx using Finset.card_pos (s:=X) |>.mp (by omega)
      let X':=X.erase x
      have hX':X'.card=n:=by
        simp [X']
        rw [Finset.card_erase_of_mem hx]
        omega
      specialize ih X' hX' (by
        apply Finset.disjoint_left.mpr
        intro a ha
        simp [X'] at ha
        exact Finset.disjoint_left.mp hd ha.2
      )
      have hxY:x∈X∪Y:=by
        simp [hx]
      rw [
        show ∑ z∈X,f z=f x+∑ z∈X',f z by
          rw [←Finset.insert_erase hx]
          simp [X']
        ,
        add_assoc,
        ←ih,
        ←Finset.insert_erase hxY,
        show (X∪Y).erase x=(X'∪Y) by
          ext a
          constructor
          . intro ha
            simp at ha
            simp [X',ha]
          intro ha
          simp [X'] at ha
          rcases ha with ha|ha
          . simp [ha]
          simp [ha]
          intro hax
          rw [hax] at ha
          exact Finset.disjoint_left.mp hd hx ha
        ,
        sum_insert (by
          intro h
          simp [X'] at h
          exact Finset.disjoint_left.mp hd hx h
        )
      ]
  exact this X.card X rfl hdisj

/-- Proposition 7.1.11(f) / Exercise 7.1.2 -/
theorem finite_series_of_add {X':Type*} (f g: X' → ℝ) (X: Finset X') :
    ∑ x ∈ X, (f + g) x = ∑ x ∈ X, f x + ∑ x ∈ X, g x := by
  have:∀n,∀X:Finset X',X.card=n→∑ x∈X,(f+g) x=∑ x∈X,f x+∑ x∈X,g x:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro X hX
      choose x hx using Finset.card_pos (s:=X) |>.mp (by omega)
      have hx':x∉X.erase x:=by
        simp
      specialize ih (X.erase x) (by
        rw [card_erase_of_mem hx]
        omega
      )
      rw [
        ←Finset.insert_erase hx,
        sum_insert hx',
        ih,
        sum_insert hx',
        sum_insert hx'
      ]
      simp
      ring
  exact this X.card X rfl

/-- Proposition 7.1.11(g) / Exercise 7.1.2 -/
theorem finite_series_of_const_mul {X':Type*} (f: X' → ℝ) (X: Finset X') (c:ℝ) :
    ∑ x ∈ X, c * f x = c * ∑ x ∈ X, f x := by
  have:∀n,∀X:Finset X',X.card=n→∑ x∈X,c*f x=c*∑ x∈X,f x:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro X hX
      choose x hx using Finset.card_pos (s:=X) |>.mp (by omega)
      have hx':x∉X.erase x:=by
        simp
      specialize ih (X.erase x) (by
        rw [card_erase_of_mem hx]
        omega
      )
      rw [
        ←Finset.insert_erase hx,
        sum_insert hx',
        ih,
        sum_insert hx',
      ]
      ring
  exact this X.card X rfl

/-- Proposition 7.1.11(h) / Exercise 7.1.2 -/
theorem finite_series_of_le' {X':Type*} (f g: X' → ℝ) (X: Finset X') (h: ∀ x ∈ X, f x ≤ g x) :
    ∑ x ∈ X, f x ≤ ∑ x ∈ X, g x := by
  have:∀n,∀X:Finset X',X.card=n→(∀x∈X,f x≤g x)→∑ x∈X,f x≤∑ x∈X,g x:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro X hX h
      choose x hx using Finset.card_pos (s:=X) |>.mp (by omega)
      have hx':x∉X.erase x:=by
        simp
      specialize ih (X.erase x) (by
        rw [card_erase_of_mem hx]
        omega
      )
      rw [
        ←Finset.insert_erase hx,
        sum_insert hx',
        sum_insert hx',
      ]
      specialize ih (by
        intro a ha
        simp at ha
        exact h a ha.2
      )
      specialize h x hx
      nlinarith
  exact this X.card X rfl h

/-- Proposition 7.1.11(i) / Exercise 7.1.2 -/
theorem abs_finite_series_le' {X':Type*} (f: X' → ℝ) (X: Finset X') :
    |∑ x ∈ X, f x| ≤ ∑ x ∈ X, |f x| := by
  have:∀n,∀X:Finset X',X.card=n→|∑ x∈X,f x|≤∑ x∈X,|f x|:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro X hX
      choose x hx using Finset.card_pos (s:=X) |>.mp (by omega)
      have hx':x∉X.erase x:=by
        simp
      specialize ih (X.erase x) (by
        rw [card_erase_of_mem hx]
        omega
      )
      rw [
        ←Finset.insert_erase hx,
        sum_insert hx',
        sum_insert hx',
      ]
      apply le_trans (abs_add_le _ _) _
      simp [ih]
  exact this X.card X rfl

/-- Lemma 7.1.13 -/
theorem finite_series_of_finite_series {XX YY:Type*} (X: Finset XX) (Y: Finset YY)
  (f: XX × YY → ℝ) :
    ∑ x ∈ X, ∑ y ∈ Y, f (x, y) = ∑ z ∈ X.product Y, f z := by
  generalize h: X.card = n
  revert X; induction' n with n hn
  . simp
  intro X hX
  have hnon : X.Nonempty := by grind [card_ne_zero]
  choose x₀ hx₀ using hnon.exists_mem
  set X' := X.erase x₀
  have hcard : X'.card = n := by simp [X', card_erase_of_mem hx₀, hX]
  have hunion : X = X' ∪ {x₀} := by ext x; by_cases x = x₀ <;> grind
  have hdisj : Disjoint X' {x₀} := by simp [X']
  calc
    _ = ∑ x ∈ X', ∑ y ∈ Y, f (x, y) + ∑ x ∈ {x₀}, ∑ y ∈ Y, f (x, y) := by
      convert finite_series_of_disjoint_union hdisj _
    _ = ∑ x ∈ X', ∑ y ∈ Y, f (x, y) + ∑ y ∈ Y, f (x₀, y) := by
      rw [finite_series_of_singleton]
    _ = ∑ z ∈ X'.product Y, f z + ∑ y ∈ Y, f (x₀, y) := by rw [hn X' hcard]
    _ = ∑ z ∈ X'.product Y, f z + ∑ z ∈ .product {x₀} Y, f z := by
      congr 1
      rw [finite_series_of_fintype, finite_series_of_fintype f]
      set π : Finset.product {x₀} Y → Y :=
        fun z ↦ ⟨ z.val.2, by obtain ⟨ z, hz ⟩ := z; simp at hz ⊢; grind ⟩
      have hπ : Function.Bijective π := by
        constructor
        . intro ⟨ ⟨ x, y ⟩, hz ⟩ ⟨ ⟨ x', y' ⟩, hz' ⟩ hzz'; simp [π] at hz hz' hzz' ⊢; grind
        intro ⟨ y, hy ⟩; use ⟨ (x₀, y), by simp [hy] ⟩
      convert map_finite_series _ hπ with z
      obtain ⟨⟨x, y⟩, hz ⟩ := z
      simp at hz ⊢; grind
    _ = _ := by
      symm; convert finite_series_of_disjoint_union _ _
      . rw [
          hunion,
          product_eq_sprod,
          union_product,
          ←product_eq_sprod,
          ←product_eq_sprod,
        ]
        ext
        simp
      rw [disjoint_left]
      intro a ha hax
      simp at ha hax
      choose y hy hax using hax
      have:a.1=(x₀,y).1:=by
        rw [hax]
      simp at this
      rw [this] at ha
      simp [X'] at ha

/-- Corollary 7.1.14 (Fubini's theorem for finite series). -/
theorem finite_series_refl {XX YY:Type*} (X: Finset XX) (Y: Finset YY) (f: XX × YY → ℝ) :
    ∑ z ∈ X.product Y, f z = ∑ z ∈ Y.product X, f (z.2, z.1) := by
  set h : Y.product X → X.product Y :=
    fun z ↦ ⟨ (z.val.2, z.val.1), by obtain ⟨ z, hz ⟩ := z; simp at hz ⊢; tauto ⟩
  have hh : Function.Bijective h := by
    constructor
    . intro ⟨ ⟨ _, _ ⟩, _ ⟩ ⟨ ⟨ _, _ ⟩, _ ⟩ _
      simp_all [h]
    intro ⟨ z, hz ⟩; simp at hz
    use ⟨ (z.2, z.1), by simp [hz] ⟩
  rw [finite_series_of_fintype]
  nth_rewrite 2 [finite_series_of_fintype]
  convert map_finite_series _ hh with z

theorem finite_series_comm {XX YY:Type*} (X: Finset XX) (Y: Finset YY) (f: XX × YY → ℝ) :
    ∑ x ∈ X, ∑ y ∈ Y, f (x, y) = ∑ y ∈ Y, ∑ x ∈ X, f (x, y) := by
  rw [finite_series_of_finite_series, finite_series_refl,
      finite_series_of_finite_series _ _ (fun z ↦ f (z.2, z.1))]


-- Exercise 7.1.3 : develop as many analogues as you can of the above theory for finite products
-- instead of finite sums.

#check Nat.factorial_zero
#check Nat.factorial_succ

/--
  Exercise 7.1.4. Note: there may be some technicalities passing back and forth between natural
  numbers and integers. Look into the tactics {tactic}`zify`, {tactic}`norm_cast`, and {tactic}`omega`
-/
noncomputable abbrev Cmn(m:ℕ) (n:ℤ):=(m.factorial/(n.toNat.factorial*(m-n).toNat.factorial):ℝ)

lemma Cmn_eq_one{m:ℕ} {n:ℤ} (hn:n=0∨n=m):Cmn m n=1:=by
  simp [Cmn]
  rcases hn with hn|hn
  . rw [hn]
    simp
    exact Nat.factorial_ne_zero _
  rw [hn]
  simp
  exact Nat.factorial_ne_zero _

lemma Cmn_succ{m:ℕ} {n:ℤ} (hn:0<n∧n<m):Cmn m n=Cmn (m-1) (n-1)+Cmn (m-1) n:=by
  lift n to ℕ using by omega
  simp at hn
  have hm:=lt_trans hn.1 hn.2
  simp at hm
  let m':=m-1
  have hm':m=m'+1:=by simp [m']; omega
  let n':=n-1
  have hn':n=n'+1:=by simp [n']; omega
  simp [Cmn]
  rw [hm',hn']
  simp
  field_simp
  set mn:=m'-(n'+1)
  have hmn:m'-n'=mn+1:=by simp [mn]; omega
  rw [hmn]
  rw [
    Nat.factorial_succ m',
    Nat.factorial_succ n',
    Nat.factorial_succ mn,
  ]
  simp
  ring_nf
  have:(↑m' * ↑m'.factorial * ↑n'.factorial * ↑mn.factorial:ℝ)=
    ↑m'.factorial * ↑n'.factorial * ↑mn.factorial
    +↑m'.factorial * ↑n'.factorial * ↑mn.factorial * ↑n' +
    ↑m'.factorial * ↑n'.factorial * ↑mn.factorial * ↑mn:=by
    set mnf:=mn.factorial
    simp [mn]
    rw [
      show ((m'-(n'+1):ℕ):ℝ)=m'-(n'+1) by
        rw [Nat.cast_sub (by omega)]
        simp
    ]
    ring
  rw [this]
  ring

theorem binomial_theorem (x y:ℝ) (n:ℕ) :
    (x + y)^n
    = ∑ j ∈ Icc (0:ℤ) n,
    n.factorial / (j.toNat.factorial * (n-j).toNat.factorial) * x^j * y^(n - j) := by
  have hx:∀n:ℕ,∑ i ∈ Icc (0:ℤ) ↑n, x * (↑n.factorial / (↑i.toNat.factorial * ↑(↑n - i).toNat.factorial) * x ^ i * y ^ (↑n - i))
              =∑ i ∈ Icc (0:ℤ) ↑n, (↑n.factorial / (↑i.toNat.factorial * ↑(↑n - i).toNat.factorial) * x ^ (i + 1) * y ^ (↑n - i)):=by
    intro n
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
    by_cases hx:x=0
    . rw [hx]
      simp
      right
      simp at hi
      exact zero_zpow _ (by omega)
    rw [zpow_add₀ hx]
    simp
    ring
  have hy:∀n:ℕ,∑ i ∈ Icc (0:ℤ) ↑n, y * (↑n.factorial / (↑i.toNat.factorial * ↑(↑n - i).toNat.factorial) * x ^ i * y ^ (↑n - i))
              =∑ i ∈ Icc (0:ℤ) ↑n, (↑n.factorial / (↑i.toNat.factorial * ↑(↑n - i).toNat.factorial) * x ^ i * y ^ (↑n + 1 - i)):=by
    intro n
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
    by_cases hy:y=0
    . rw [hy]
      simp
      right
      simp at hi
      exact zero_zpow _ (by omega)
    rw [show n+1-i=n-i+1 by ring,zpow_add₀ hy]
    simp
    ring
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [
      pow_succ,
      mul_comm,
      add_mul,
      ih,
      ←finite_series_const_mul,
      ←finite_series_const_mul,
      hx,
      hy,
    ]
    let a:ℤ→ℝ:=fun i↦(Cmn (n+1) i)*x^i*y^(n+1-i)
    change
      ∑ i∈Icc (0:ℤ) n,(Cmn n i)*x^(i+1)*y^(n-i)+
      ∑ i∈Icc (0:ℤ) n,(Cmn n i)*x^i*y^(n+1-i)
      =∑ i∈Icc (0:ℤ) (n+1),a i
    rw [
      ←concat_finite_series (m:=0) (n:=n) (p:=n+1) (by omega) (by omega) a,
      ←concat_finite_series (m:=0) (n:=0) (p:=n) (by omega) (by omega) a,
    ]
    simp
    have ha0:a 0=y^(n+1:ℤ):=by simp [a,Cmn_eq_one]
    have ha1:a (n+1)=x^(n+1:ℤ):=by simp [a,Cmn_eq_one]
    rw [
      ha0,
      ha1,
      show
        ∑ i∈Icc (1:ℤ) n,a i=
        ∑ i∈Icc (1:ℤ) n,(Cmn n (i-1))*x^i*y^(n-(i-1))+
        ∑ i∈Icc (1:ℤ) n,(Cmn n i)*x^i*y^(n+1-i) by
        rw [←finite_series_add]
        apply Finset.sum_congr rfl
        intro i hi
        simp at hi
        simp [a]
        rw [Cmn_succ (by omega)]
        simp
        rw [show n-(i-1)=n+1-i by omega]
        ring
      ,
      shift_finite_series (m:=0) (n:=n) (k:=1),
      ←concat_finite_series (m:=0) (n:=0) (p:=n) (by omega) (by omega) _,
    ]
    simp
    rw [sum_of_nonempty (by omega)]
    simp [Cmn_eq_one]
    ring

/-- Exercise 7.1.5 -/
theorem lim_of_finite_series {X:Type*} [Fintype X] (a: X → ℕ → ℝ) (L : X → ℝ)
  (h: ∀ x, Filter.atTop.Tendsto (a x) (nhds (L x))) :
    Filter.atTop.Tendsto (fun n ↦ ∑ x, a x n) (nhds (∑ x, L x)) := by
  have:∀s:Finset X,Filter.atTop.Tendsto (fun n↦∑ x∈s,a x n) (nhds (∑ x∈s,L x)):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      simp
    | insert x s hx ih=>
      simp [sum_insert hx]
      exact h x |>.add ih
  exact this Finset.univ

/-- Exercise 7.1.6 -/
theorem sum_union_disjoint {n : ℕ} {S : Type*} [Fintype S]
    (E : Fin n → Finset S)
    (disj : ∀ i j : Fin n, i ≠ j → Disjoint (E i) (E j))
    (cover : ∀ s : S, ∃ i, s ∈ E i)
    (f : S → ℝ) :
    ∑ s, f s = ∑ i, ∑ s ∈ E i, f s := by
  revert S
  induction n with
  | zero=>
    intro S _ E disj cover f
    simp
    have hE:(Finset.univ:Finset S)=∅:=by
      ext s
      simp
      choose i _ using cover s
      have hi:=i.isLt
      simp at hi
    simp [hE]
  | succ n ih=>
    intro S _ E disj cover f
    let S':=Finset.univ\E ⟨n,by simp⟩
    have hmem{s:S} (i:Fin n) (hs:s∈E ⟨i,by simp⟩):s∈S':=by
      simp [S']
      intro h
      specialize disj ⟨i,by simp⟩ ⟨n,by simp⟩ (by
        intro h
        simp at h
        have:=i.isLt
        omega
      )
      exact disjoint_left.mp disj hs h
    let E':Fin n→Finset S':=fun i↦
      E ⟨i,by simp⟩ |>.attach.map ⟨
        fun s↦⟨s.val,hmem i s.property⟩,by
          intro a b hab
          simp at hab
          exact hab
      ⟩
    have hE'(i:Fin n) (s:S'):s∈E' i↔(s:S)∈E ⟨i,by simp⟩:=by
      constructor
      . intro hs
        simp [E'] at hs
        choose s' hs' hs using hs
        rw [hs.symm]
        simp [hs']
      intro hs
      simp [E']
      refine ⟨s,hs,?_⟩
      simp
    let f':S'→ℝ:=fun s↦f s
    specialize ih E' (by
      intro i j hij
      rw [disjoint_left]
      intro s hsi hsj
      rw [hE'] at hsi hsj
      specialize disj ⟨i,by simp⟩ ⟨j,by simp⟩ (by
        intro h
        simp at h
        apply hij
        ext
        exact h
      )
      exact disjoint_left.mp disj hsi hsj
    ) (by
      intro s
      choose i hi using cover s
      use ⟨i,by
        have:=i.isLt
        simp at this
        rw [lt_iff_le_and_ne]
        simp [this]
        intro h
        have:E i=E ⟨n,by simp⟩:=by
          congr
          ext
          rw [h]
        rw [this] at hi
        have hs:=s.property
        simp only [S',mem_sdiff] at hs
        exact hs.2 hi
      ⟩
      rw [hE']
      simp [hi]
    ) f'
    rw [
      show ∑ i,∑ s∈E i,f s=∑ i,∑s∈E' i,f' s+∑ s∈E ⟨n,by simp⟩,f s by
        rw [
          Fin.sum_univ_castSucc,
          show ∑ (i:Fin n),∑ s∈E i.castSucc,f s=∑ i,∑ s∈E' i,f' s by
            apply sum_congr rfl
            intro i hi
            simp [E',f',sum_attach]
            apply sum_congr rfl
            simp
          ,
          show ∑ s∈E (Fin.last n),f s=∑ s∈E ⟨n,by simp⟩,f s by
            apply sum_congr rfl
            simp
        ]
      ,
      ←ih
    ]
    simp [f',sum_attach]
    rw [
      show ∑ s,f s=∑ s∈(S'∪E ⟨n,by simp⟩),f s by
        apply sum_congr
        . simp [S']
        simp
    ]
    exact finite_series_of_disjoint_union (by
      rw [disjoint_left]
      intro s hs
      simp [S'] at hs
      exact hs
    ) _

/-- {given}`aᵢ` Exercise 7.1.7. Uses {lean}`Fin m` (so {lean}`aᵢ < m`) instead of the book's {lean}`aᵢ ≤ m`;
  the bound is baked into the type, and {kw (of := «term_<_»)}`<` replaces {kw (of := «term_≤_»)}`≤` to match the 0-indexed shift. -/
theorem sum_finite_col_row_counts {n m : ℕ} (a : Fin n → Fin m) :
    ∑ i, (a i : ℕ) = ∑ j : Fin m, {i : Fin n | j < a i}.toFinset.card := by
  have hj{m:ℕ} (x:Fin m):(x:ℕ)=∑ j,if j<x then 1 else 0:=by
    induction m with
    | zero=>
      have:=x.isLt
      omega
    | succ m ih=>
      rw [Fin.sum_univ_castSucc]
      by_cases hx:x<m
      . let y:Fin m:=⟨x.val,hx⟩
        have hy:x=y.castSucc:=rfl
        rw [hy]
        specialize ih y
        simp [ih]
        rw [←hy,Fin.le_def]
        simp [hx.le]
      have:x=m:=by omega
      have:x=Fin.last m:=by ext; simp [this]
      rw [this]
      simp
  induction n with
  | zero=>
    simp
  | succ n ih=>
    let a':Fin n→Fin m:=fun i↦ a i.castSucc
    specialize ih a'
    rw [
      Fin.sum_univ_castSucc,
      ih,
      hj,
      ←Finset.sum_add_distrib
    ]
    apply sum_congr rfl
    intro j hj
    simp
    rw [
      show #{x:Fin (n+1)|j<a x}=∑ (i:Fin (n+1)),if j<a i then 1 else 0 by simp,
      Fin.sum_univ_castSucc,
      show #{x:Fin n|j<a' x}=∑ (i:Fin n),if j<a' i then 1 else 0 by simp,
    ]

end Finset
