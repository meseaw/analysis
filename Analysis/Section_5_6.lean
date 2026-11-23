import Mathlib.Tactic
import Analysis.Section_5_5

/-!
# Analysis I, Section 5.6: Real exponentiation, part I

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Exponentiating reals to natural numbers and integers.
- nth roots.
- Raising a real to a rational number.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/-- Definition 5.6.1 (Exponentiating a real by a natural number). Here we use the
    Mathlib definition coming from {name}`Monoid`. -/

lemma Real.pow_zero (x: Real) : x ^ 0 = 1 := rfl

lemma Real.pow_succ (x: Real) (n:ℕ) : x ^ (n+1) = (x ^ n) * x := rfl

lemma Real.pow_of_coe (q: ℚ) (n:ℕ) : (q:Real) ^ n = (q ^ n:ℚ) := by induction' n with n hn <;> simp

/- The claims below can be handled easily by existing Mathlib API (as `Real` already is known
to be a `Field`), but the spirit of the exercises is to adapt the proofs of
Proposition 4.3.10 that you previously established. -/

/-- Analogue of Proposition 4.3.10(a) (sum of exponents) -/
theorem Real.pow_add (x:Real) (m n:ℕ) : x^n * x^m = x^(n+m) := by grind

/-- Analogue of Proposition 4.3.10(a) (product of exponents) -/
theorem Real.pow_mul (x:Real) (m n:ℕ) : (x^n)^m = x^(n*m) := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,mul_add,ih,pow_add,mul_one]

/-- Analogue of Proposition 4.3.10(a) (power of a product) -/
theorem Real.mul_pow (x y:Real) (n:ℕ) : (x*y)^n = x^n * y^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,ih,pow_succ,pow_succ]
    ring

lemma Real.pow_nz {x:Real} (hx:x≠0):∀n:ℕ,x^n≠0:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,mul_ne_zero_iff]
    tauto

/-- Analogue of Proposition 4.3.10(b) -/
theorem Real.pow_eq_zero (x:Real) (n:ℕ) (hn : 0 < n) : x^n = 0 ↔ x = 0 := by
  constructor
  . intro h
    by_contra
    have:=pow_nz this n
    tauto
  intro h
  rw [h]
  simp
  omega

/-- Analogue of Proposition 4.3.10(c) (nonnegativity) -/
theorem Real.pow_nonneg {x:Real} (n:ℕ) (hx: x ≥ 0) : x^n ≥ 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    nlinarith

/-- Analogue of Proposition 4.3.10(c) (positivity) -/
theorem Real.pow_pos {x:Real} (n:ℕ) (hx: x > 0) : x^n > 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    nlinarith

/-- Analogue of Proposition 4.3.10(c) (monotone, non-strict) -/
theorem Real.pow_ge_pow (x y:Real) (n:ℕ) (hxy: x ≥ y) (hy: y ≥ 0) : x^n ≥ y^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,pow_succ]
    have:x^n*x≥y^n*x:=by nlinarith
    have:=pow_nonneg n hy
    nlinarith

/-- Analogue of Proposition 4.3.10(c) (monotone, strict) -/
theorem Real.pow_gt_pow (x y:Real) (n:ℕ) (hxy: x > y) (hy: y ≥ 0) (hn: n > 0) : x^n > y^n := by
  induction n with
  | zero=>tauto
  | succ n ih=>
    rw [pow_succ,pow_succ]
    by_cases h:n=0
    . rw [h]
      simp [hxy]
    have h:n>0:=by omega
    have ih:=ih h
    have:x^n*x>y^n*x:=by nlinarith
    have:=pow_nonneg n hy
    nlinarith

/-- Analogue of Proposition 4.3.10(d) -/
theorem Real.pow_abs (x:Real) (n:ℕ) : |x|^n = |x^n| := by grind

/-- Definition 5.6.2 (Exponentiating a real by an integer). Here we use the Mathlib definition coming from {name}`DivInvMonoid`. -/
lemma Real.pow_eq_pow (x: Real) (n:ℕ): x ^ (n:ℤ) = x ^ n := by rfl

@[simp]
lemma Real.zpow_zero (x: Real) : x ^ (0:ℤ) = 1 := by rfl

lemma Real.zpow_neg {x:Real} (n:ℕ) : x^(-n:ℤ) = 1 / (x^n) := by simp

/-- Analogue of Proposition 4.3.12(a) (sum of exponents) -/
theorem Real.zpow_add (x:Real) (n m:ℤ) (hx: x ≠ 0): x^n * x^m = x^(n+m) := by
  have:=zpow_add' (a:=x) (m:=n) (n:=m) (by simp [hx])
  exact this.symm

/-- Analogue of Proposition 4.3.12(a) (product of exponents) -/
theorem Real.zpow_mul (x:Real) (n m:ℤ) : (x^n)^m = x^(n*m) := by
  have:=zpow_mul' x m n
  ring_nf at this ⊢
  exact this.symm

/-- Analogue of Proposition 4.3.12(a) (power of a product) -/
theorem Real.mul_zpow (x y:Real) (n:ℤ) : (x*y)^n = x^n * y^n := by
  cases n with
  | ofNat n=>
    simp
    exact mul_pow x y n
  | negSucc n=>
    simp
    rw [mul_pow]
    ring

/-- Analogue of Proposition 4.3.12(b) (positivity) -/
theorem Real.zpow_pos {x:Real} (n:ℤ) (hx: x > 0) : x^n > 0 := by
  cases n with
  | ofNat n=>
    simp
    exact pow_pos n hx
  | negSucc n=>
    simp
    exact pow_pos (n+1) hx

/-- Analogue of Proposition 4.3.12(b) (monotone) -/
theorem Real.zpow_ge_zpow {x y:Real} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n > 0): x^n ≥ y^n := by
  lift n to ℕ using hn.le
  simp
  exact pow_ge_pow x y n hxy hy.le

theorem Real.zpow_gt_zpow {x y:Real} {n:ℤ} (hxy: x > y) (hy: y > 0) (hn: n > 0): x^n > y^n := by
  lift n to ℕ using hn.le
  simp at hn
  simp
  exact pow_gt_pow x y n hxy hy.le hn

theorem Real.zpow_ge_zpow_ofneg {x y:Real} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n < 0) : x^n ≤ y^n := by
  let m:=-n
  have h:=zpow_ge_zpow hxy hy (show m>0 by simp [m,hn])
  simp [m] at h
  have:=zpow_pos n (show x>0 by linarith)
  field_simp at h
  exact h

/-- Analogue of Proposition 4.3.12(c) -/
theorem Real.zpow_inj {x y:Real} {n:ℤ} (hx: x > 0) (hy : y > 0) (hn: n ≠ 0) (hxy: x^n = y^n) : x = y := by
  cases n with
  | ofNat n=>
    simp at hxy hn
    have hn:n>0:=by omega
    by_contra
    by_cases h:x>y
    . have:=pow_gt_pow x y n h hy.le hn
      linarith
    simp [le_iff_eq_or_lt,this] at h
    have:=pow_gt_pow y x n h hx.le hn
    linarith
  | negSucc n=>
    simp at hxy
    by_contra
    by_cases h:x>y
    . have:=pow_gt_pow x y (n+1) h hy.le (by omega)
      linarith
    simp [le_iff_eq_or_lt,this] at h
    have:=pow_gt_pow y x (n+1) h hx.le (by omega)
    linarith

/-- Analogue of Proposition 4.3.12(d) -/
theorem Real.zpow_abs (x:Real) (n:ℤ) : |x|^n = |x^n| := by
  cases n with
  | ofNat n=>
    simp
  | negSucc n=>
    simp

/-- Definition 5.6.2. We permit "junk values" when {lean}`x` is negative or {lean}`n` vanishes. -/
noncomputable abbrev Real.root (x:Real) (n:ℕ) : Real := sSup { y:Real | y ≥ 0 ∧ y^n ≤ x }

noncomputable abbrev Real.sqrt (x:Real) := x.root 2

/-- Lemma 5.6.5 (Existence of n^th roots) -/
theorem Real.rootset_nonempty {x:Real} (hx: x ≥ 0) (n:ℕ) (hn: n ≥ 1) : { y:Real | y ≥ 0 ∧ y^n ≤ x }.Nonempty := by
  use 0
  simp
  have:∀n≥1,(0:Real)^n=0:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      intro hn
      rw [pow_succ]
      simp
  rw [this n hn]
  exact hx

theorem Real.rootset_bddAbove {x:Real} (n:ℕ) (hn: n ≥ 1) : BddAbove { y:Real | y ≥ 0 ∧ y^n ≤ x } := by
  -- This proof is written to follow the structure of the original text.
  rw [_root_.bddAbove_def]
  obtain h | h := le_or_gt x 1
  . use 1; intro y hy; simp at hy
    by_contra! hy'
    replace hy' : 1 < y^n := by
      have:=pow_gt_pow y 1 n hy' (by simp) (by omega)
      simp at this
      exact this
    linarith
  use x; intro y hy; simp at hy
  by_contra! hy'
  replace hy' : x < y^n := by
    have:=pow_gt_pow y x n hy' (by linarith) (by omega)
    have:∀n≥1,x≤x^n:=by
      intro n hn
      have:n=n-1+1:=by simp [hn]
      rw [this,pow_succ]
      by_cases hn:n>1
      . have:=pow_gt_pow x 1 (n-1) h (by simp) (by simp [hn])
        simp at this
        nlinarith
      simp at hn
      have:n=1:=by omega
      rw [this]
      simp
    have:=this n hn
    linarith
  linarith

lemma Real.pow_addε{y ε:Real} (hy:y≥0) (h0:ε≥0) (h1:ε≤1) (n:ℕ):
    (y+ε)^n≤y^n+ε*n*(y+1)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    have:(y^n+ε*n*(y+1)^n)*(y+ε)≤y^(n+1)+ε*(n+1:ℕ)*(y+1)^(n+1):=by
      norm_num
      ring_nf
      have:y^n*ε≤ε*(1+y)^n:=by
        have:=pow_ge_pow (1+y) y n (by simp) hy
        nlinarith
      have:ε*(1+y)^n≥0:=by
        have:=pow_nonneg n (show 1+y≥0 by linarith)
        nlinarith
      have:ε^2*n*(1+y)^n≤n*ε*(1+y)^n:=by
        rw [show ε^2*n*(1+y)^n=ε*(n*ε*(1+y)^n) by ring]
        have:n*ε*(1+y)^n≥0:=by
          nlinarith
        nlinarith
      have:y*ε*(1+y)^n≥0:=by
        nlinarith
      nlinarith
    nlinarith

/-- Lemma 5.6.6 (ab) / Exercise 5.6.1 -/
theorem Real.eq_root_iff_pow_eq {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  y = x.root n ↔ y^n = x := by
  have hnR:(n:Real)>0:=by simp; omega
  have hy1n:=pow_pos n (show y+1>0 by linarith)
  constructor
  . intro h
    simp [root] at h
    have:=ExtendedReal.sSup_of_bounded (rootset_nonempty hx n hn) (rootset_bddAbove n hn)
    rw [h.symm,IsLUB,IsLeast] at this
    rcases (trichotomous' (y^n) x) with h|h|h
    . have hy0:y>0:=by
        by_contra
        simp at this
        have:y=0:=by linarith
        rw [this,zero_pow (show n≠0 by omega)] at h
        linarith
      have:∃y',y'≥0∧y'<y∧y'^n≥x:=by
        --y^n≤(y-ε)^n+n*ε*(y-ε+1)^n ε≤y,ε≤1
        --(y-ε)^n≥y^n-n*ε*(y+1)^n=x
        --y^n-x=n*ε*(y+1)^n
        let ε:=(y^n-x)/(n*(y+1)^n)
        have h0:ε>0:=by
          simp [ε]
          have:n*(y+1)^n>0:=by
            nlinarith
          field_simp
          simp [h]
        have hεy:ε<y:=by
          simp [ε]
          field_simp
          have:y^n<n*y*(y+1)^n:=by
            have:y^(n-1)<n*(y+1)*(y+1)^(n-1):=by
              by_cases h1:n=1
              . rw [h1]
                simp
                exact hy0
              have h1:n>1:=by omega
              have:=pow_gt_pow _ _ (n-1) (show y+1>y by linarith) hy (by omega)
              have:n*(y+1)≥1:=by
                have:(n:Real)≥1:=by simp [hn]
                nlinarith
              have:=pow_pos (n-1) (show y+1>0 by linarith)
              nlinarith
            rw [mul_assoc,show (y+1)*(y+1)^(n-1)=(y+1)^n by
              have:(y+1)^n=(y+1)^((n-1)+1):=by simp [hn]
              rw [this,←pow_add]
              simp
              ring
            ] at this
            have:y*y^(n-1)<n*y*(y+1)^n:=by nlinarith
            rw [
              show y^n=y^((n-1)+1) by simp [hn],
              ←pow_add
            ]
            simp
            ring_nf at this ⊢
            exact this
          linarith
        use y-(min 1 ε)
        simp
        constructor
        . right
          exact hεy.le
        simp [h0]
        have:(y-(min 1 ε))^n≥(y-ε)^n:=by
          have:(min 1 ε)≤ε:=by simp
          have:y-(min 1 ε)≥y-ε:=by linarith
          exact pow_ge_pow _ _ n this (by simp [hεy.le])
        have hε:=pow_addε (y:=y-min 1 ε) (ε:=min 1 ε) (by simp [hεy.le]) (by simp [h0.le]) (by simp) n
        simp at hε
        have:(y-(min 1 ε)+1)^n≥0:=by
          exact pow_nonneg n (by
            have:-(min 1 ε)+1≥0:=by
              simp
            linarith
          )
        have:(y-(min 1 ε)+1)^n≤(y+1)^n:=by
          have:y-(min 1 ε)+1≤y+1:=by simp [h0.le]
          exact pow_ge_pow _ _ n this (by
            have:-(min 1 ε)+1≥0:=by
              simp
            linarith
          )
        have:min 1 ε≥0:=by simp [h0.le]
        have:min 1 ε≤ε:=by simp
        have:(min 1 ε)*n≥0:=by nlinarith
        have:n*(y+1)^n≥0:=by nlinarith
        have:y^n≤(y-min 1 ε)^n+ε*n*(y+1)^n:=by
          have:(min 1 ε)*n*(y-(min 1 ε)+1)^n≤(min 1 ε)*n*(y+1)^n:=by nlinarith
          have:(min 1 ε)*n*(y+1)^n≤ε*n*(y+1)^n:=by nlinarith
          linarith
        have:(y-min 1 ε)^n≥y^n-ε*n*(y+1)^n:=by linarith
        rw [
          show x=y^n-ε*n*(y+1)^n by
            simp [ε]
            field_simp
            ring
        ]
        exact this
      choose y' hy' using this
      have:=this.2
      rw [lowerBound_def] at this
      have:=this y' (by
        rw [upperBound_def]
        intro u hu
        simp at hu
        have:=le_trans hu.2 hy'.2.2
        by_contra
        simp at this
        have:=pow_gt_pow u y' n this hy'.1 (by omega)
        linarith
      )
      linarith
    . have:∃y',y'>y∧y'^n≤x:=by
        let ε:=((x-y^n)/(n*(y+1)^n))
        have h0:ε>0:=by
          simp [ε]
          have:n*(y+1)^n>0:=by
            nlinarith
          field_simp
          simp [h]
        use y+(min 1 ε)
        constructor
        . simp [h0]
        have hε:=pow_addε hy (ε:=min 1 ε) (by simp [h0.le]) (by simp) n
        have:y^n+n*(min 1 ε)*(y+1)^n≤x:=by
          have:min 1 ε≤ε:=by simp
          have:y^n+n*(min 1 ε)*(y+1)^n≤y^n+n*ε*(y+1)^n:=by
            simp
            have:n*min 1 ε≤n*ε:=by
              nlinarith
            nlinarith
          have:y^n+n*ε*(y+1)^n=x:=by
            simp [ε]
            field_simp
            ring
          linarith
        linarith
      choose y' hy' using this
      have:=this.1
      rw [upperBound_def] at this
      have:=this y' (by simp [hy']; linarith)
      linarith
    exact h
  intro h
  simp [root]
  have:=ExtendedReal.sSup_of_bounded (rootset_nonempty hx n hn) (rootset_bddAbove n hn)
  have h:IsLUB {y|y≥0∧y^n≤x} y:=by
    rw [IsLUB,IsLeast]
    constructor
    . rw [upperBound_def]
      intro y' hy'
      simp at hy'
      by_contra
      simp at this
      have:=pow_gt_pow y' y n this hy (by omega)
      rw [h] at this
      linarith
    rw [lowerBound_def]
    intro y' hy'
    rw [upperBound_def] at hy'
    exact hy' y (by simp [h,hy])
  exact LUB_unique h this

/-- Lemma 5.6.6 (c) (nonnegativity) / Exercise 5.6.1 -/
theorem Real.root_nonneg {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) : x.root n ≥ 0 := by
  simp [root]
  have:=ExtendedReal.sSup_of_bounded (rootset_nonempty hx n hn) (rootset_bddAbove n hn)
  rw [IsLUB,IsLeast] at this
  set y:=sSup {y|0≤y∧y^n≤x}
  have:=this.1
  rw [upperBound_def] at this
  exact this 0 (by
    simp
    have:=zero_pow (M₀:=Real) (n:=n) (by omega)
    rw [this]
    exact hx
  )

/-- Lemma 5.6.6 (c) (positivity) / Exercise 5.6.1 -/
theorem Real.root_pos {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) : x.root n > 0 ↔ x > 0 := by
  have hy:=ExtendedReal.sSup_of_bounded (rootset_nonempty hx n hn) (rootset_bddAbove n hn)
  rw [root]
  set y:=sSup {y|y≥0∧y^n≤x}
  rw [IsLUB,IsLeast] at hy
  constructor
  . intro h
    rw [ge_iff] at hx
    rcases hx with hx|hx
    . exact hx
    rw [hx] at hy
    have:=hy.2
    rw [lowerBound_def] at this
    have:=this 0 (by
      rw [upperBound_def]
      intro x hx
      simp at hx
      have:=pow_nonneg n hx.1
      have:x^n=0:=by linarith
      simp [show n≠0 by omega] at this
      simp [this]
    )
    linarith
  intro h
  have h:x≠0:=by linarith
  have:y≠0:=by
    by_contra h0
    have:=(eq_root_iff_pow_eq (y:=y) hx (by simp [h0]) hn).mp (by rw [root])
    rw [h0,zero_pow (M₀:=Real) (n:=n) (by omega)] at this
    linarith
  have:y≥0:=by
    have:=root_nonneg hx hn
    rw [root] at this
    exact this
  rw [ge_iff] at this
  tauto

theorem Real.pow_of_root {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  (x.root n)^n = x := by
  exact (eq_root_iff_pow_eq hx (root_nonneg hx hn) hn).mp rfl

lemma Real.pow_inj {x y:Real} (hx:x≥0) (hy:y≥0) {n:ℕ} (hn:n≥1):
    x^n=y^n→x=y:=by
  intro h
  rcases (trichotomous' x y) with h|h|h
  . have:=pow_gt_pow x y n h hy (by omega)
    linarith
  . have:=pow_gt_pow y x n h hx (by omega)
    linarith
  exact h

theorem Real.root_of_pow {x:Real} (hx: x ≥ 0) {n:ℕ} (hn: n ≥ 1) :
  (x^n).root n = x := by
  have hxn:=pow_nonneg n hx
  have hy:=root_nonneg hxn hn
  have:=(eq_root_iff_pow_eq hxn hy hn).mp rfl
  set y:=(x^n).root n
  exact pow_inj hy hx hn this

/-- Lemma 5.6.6 (d) / Exercise 5.6.1 -/
theorem Real.root_mono {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) : x > y ↔ x.root n > y.root n := by
  constructor
  . intro h
    by_contra
    simp at this
    have:=pow_ge_pow (y.root n) (x.root n) n this (root_nonneg hx hn)
    rw [pow_of_root hx hn,pow_of_root hy hn] at this
    linarith
  intro h
  have:=pow_gt_pow (x.root n) (y.root n) n h (root_nonneg hy hn) hn
  rw [pow_of_root hx hn,pow_of_root hy hn] at this
  exact this

/-- Lemma 5.6.6 (e) (base greater than one) / Exercise 5.6.1 -/
theorem Real.root_mono_of_gt_one {x : Real} (hx: x > 1) {k l: ℕ} (hkl: k > l) (hl: l ≥ 1) : x.root k < x.root l := by
  have hk:k≥1:=by linarith
  have h1:=hx
  have hx:x≥0:=by linarith
  have:(x.root k)^k<(x.root l)^(l+(k-l)):=by
    rw [←pow_add,pow_of_root hx hk,pow_of_root hx hl]
    have:x.root l>1:=by
      have:=(root_mono hx (show (1^l)≥0 by simp) hl).mp (by
        simp [h1]
      )
      rw [root_of_pow (show 1≥0 by linarith) hl] at this
      exact this
    have:=pow_gt_pow (x.root l) 1 (k-l) this (by linarith) (by omega)
    simp at this
    nlinarith
  simp [hkl.le] at this
  have:=(root_mono (x:=(x.root l)^k) (y:=(x.root k)^k) (pow_nonneg k (root_nonneg hx hl)) (by
    rw [pow_of_root hx hk]
    exact hx
  ) (n:=k) hk).mp this
  rw [root_of_pow (root_nonneg hx hl) hk,
    root_of_pow (root_nonneg hx hk) hk] at this
  exact this

/-- Lemma 5.6.6 (e) (base less than one) / Exercise 5.6.1 -/
theorem Real.root_mono_of_lt_one {x : Real} (hx0: 0 < x) (hx: x < 1) {k l: ℕ} (hkl: k > l) (hl: l ≥ 1) : x.root k > x.root l := by
  have hk:k≥1:=by linarith
  have h1:=hx
  have hx:=hx0.le
  have:(x.root k)^k>(x.root l)^(l+(k-l)):=by
    rw [←pow_add,pow_of_root hx hk,pow_of_root hx hl]
    have:x.root l<1:=by
      have:=(root_mono (show (1^l)≥0 by simp) hx hl).mp (by
        simp [h1]
      )
      rw [root_of_pow (show 1≥0 by linarith) hl] at this
      exact this
    have:=pow_gt_pow 1 (x.root l) (k-l) this (root_nonneg hx hl) (by omega)
    simp at this
    nlinarith
  simp [hkl.le] at this
  have:=(root_mono (x:=(x.root k)^k) (y:=(x.root l)^k) (by
    rw [pow_of_root hx hk]
    exact hx
  ) (pow_nonneg k (root_nonneg hx hl)) (n:=k) hk).mp this
  rw [root_of_pow (root_nonneg hx hl) hk,
    root_of_pow (root_nonneg hx hk) hk] at this
  exact this

/-- Lemma 5.6.6 (e) (base one) / Exercise 5.6.1 -/
theorem Real.root_of_one {k: ℕ} (hk: k ≥ 1): (1:Real).root k = 1 := by
  have:=root_of_pow (show 1≥0 by linarith) hk
  simp at this
  exact this

/-- Lemma 5.6.6 (f) / Exercise 5.6.1 -/
theorem Real.root_mul {x y:Real} (hx: x ≥ 0) (hy: y ≥ 0) {n:ℕ} (hn: n ≥ 1) : (x*y).root n = (x.root n) * (y.root n) := by
  set l:=(x*y).root n
  set r:=x.root n*y.root n
  have hl:=root_nonneg (show x*y≥0 by nlinarith) hn
  have hxn:=root_nonneg hx hn
  have hyn:=root_nonneg hy hn
  have hr:r≥0:=by nlinarith
  have:l^n=r^n:=by
    rw [pow_of_root (by nlinarith) hn,mul_pow,pow_of_root hx hn,pow_of_root hy hn]
  exact pow_inj hl hr hn this

/-- Lemma 5.6.6 (g) / Exercise 5.6.1 -/
theorem Real.root_root {x:Real} (hx: x ≥ 0) {n m:ℕ} (hn: n ≥ 1) (hm: m ≥ 1): (x.root n).root m = x.root (n*m) := by
  set l:=(x.root n).root m
  set r:=x.root (n*m)
  have hxn:=root_nonneg hx hn
  have hnm:n*m≥1:=by nlinarith
  have:l^(n*m)=r^(n*m):=by
    rw [pow_of_root hx hnm,mul_comm,←pow_mul,pow_of_root hxn hm,pow_of_root hx hn]
  exact pow_inj (root_nonneg hxn hm) (root_nonneg hx hnm) hnm this

theorem Real.root_one {x:Real} (hx: x > 0): x.root 1 = x := by
  have:=pow_of_root hx.le (show 1≥1 by simp)
  simp at this
  exact this

theorem Real.pow_cancel {y z:Real} (hy: y > 0) (hz: z > 0) {n:ℕ} (hn: n ≥ 1)
  (h: y^n = z^n) : y = z := by
  exact pow_inj hy.le hz.le hn h

example : ¬(∀ (y:Real) (z:Real) (n:ℕ) (_: n ≥ 1) (_: y^n = z^n), y = z) := by
  simp; refine ⟨ (-3), 3, 2, ?_, ?_, ?_ ⟩ <;> norm_num

/-- Definition 5.6.7 -/
noncomputable abbrev Real.ratPow (x:Real) (q:ℚ) : Real := (x.root q.den)^(q.num)

noncomputable instance Real.instRatPow : Pow Real ℚ where
  pow x q := x.ratPow q

theorem Rat.eq_quot (q:ℚ) : ∃ a:ℤ, ∃ b:ℕ, b > 0 ∧ q = a / b := by
  use q.num, q.den; have := q.den_nz
  refine ⟨ by omega, (Rat.num_div_den q).symm ⟩

/-- Lemma 5.6.8 -/
theorem Real.pow_root_eq_pow_root {a a':ℤ} {b b':ℕ} (hb: b > 0) (hb' : b' > 0)
  (hq : (a/b:ℚ) = (a'/b':ℚ)) {x:Real} (hx: x > 0) :
    (x.root b')^(a') = (x.root b)^(a) := by
  -- This proof is written to follow the structure of the original text.
  wlog ha: a > 0 generalizing a b a' b'
  . simp at ha
    obtain ha | ha := le_iff_lt_or_eq.mp ha
    . replace hq : ((-a:ℤ)/b:ℚ) = ((-a':ℤ)/b':ℚ) := by
        push_cast at *; ring_nf at *; simp [hq]
      specialize this hb hb' hq (by linarith)
      simpa [zpow_neg] using this
    have : a' = 0 := by
      field_simp at hq
      simp [ha] at hq
      have:b≠0:=by omega
      tauto
    simp_all
  have : a' > 0 := by
    field_simp at hq
    have:a*b'=b*a':=mod_cast hq
    nlinarith
  field_simp at hq
  lift a to ℕ using by order
  lift a' to ℕ using by order
  norm_cast at *
  set y := x.root (a*b')
  have h1 : y = (x.root b').root a := by rw [root_root, mul_comm] <;> linarith
  have h2 : y = (x.root b).root a' := by rw [root_root, ←hq] <;> linarith
  have h3 : y^a = x.root b' := by rw [h1]; apply pow_of_root (root_nonneg _ _) <;> linarith
  have h4 : y^a' = x.root b := by rw [h2]; apply pow_of_root (root_nonneg _ _) <;> linarith
  rw [←h3, pow_mul, mul_comm, ←pow_mul, h4]

theorem Real.ratPow_def {x:Real} (hx: x > 0) (a:ℤ) {b:ℕ} (hb: b > 0) : x^(a/b:ℚ) = (x.root b)^a := by
  set q := (a/b:ℚ)
  convert pow_root_eq_pow_root hb _ _ hx
  . have := q.den_nz; omega
  rw [Rat.num_div_den q]

theorem Real.ratPow_eq_root {x:Real} (hx: x > 0) {n:ℕ} (hn: n ≥ 1) : x^(1/n:ℚ) = x.root n := by
  have:=ratPow_def hx 1 (show n>0 by omega)
  simp only [Int.cast_one,zpow_one] at this
  exact this

theorem Real.ratPow_eq_pow {x:Real} (hx: x > 0) (n:ℤ) : x^(n:ℚ) = x^n := by
  have:(n:ℚ)=n/(1:ℕ):=by simp
  rw [this,ratPow_def hx _ (by simp),root_one hx]

/-- Lemma 5.6.9(a) / Exercise 5.6.2 -/
theorem Real.ratPow_pos {x:Real} (hx: x > 0) (q:ℚ) : x^q > 0 := by
  rw [←Rat.num_div_den q,ratPow_def hx _ q.den_pos]
  have:=(root_pos hx.le (n:=q.den) (by have:=q.den_pos; omega)).mpr hx
  exact zpow_pos q.num this

/-- Lemma 5.6.9(b) (sum of exponents) / Exercise 5.6.2 -/
theorem Real.ratPow_add {x:Real} (hx: x > 0) (q r:ℚ) : x^(q+r) = x^q * x^r := by
  set tmp:ℚ:=((q.num*r.den+r.num*q.den):ℤ)/((q.den*r.den):ℕ)
  have hq:=q.den_pos
  have hr:=r.den_pos
  have:q+r=tmp:=by
    rw [←Rat.num_div_den q,←Rat.num_div_den r]
    simp [tmp]
    field_simp
  rw [this,←Rat.num_div_den q,ratPow_def hx _ q.den_pos,←Rat.num_div_den r,ratPow_def hx _ r.den_pos]
  simp only [tmp]
  have:=(root_pos hx.le (n:=q.den*r.den) (by nlinarith)).mpr hx
  rw [ratPow_def hx _ (by nlinarith),←zpow_add _ _ _ (by linarith),
    ←root_root hx.le (by omega) (by omega),
    mul_comm q.num,←zpow_mul,zpow_natCast,pow_of_root (root_nonneg hx.le hq) hr,
    root_root hx.le (by omega) (by omega),
    mul_comm q.den,
    ←root_root hx.le (by omega) (by omega),
    mul_comm r.num,←zpow_mul,zpow_natCast,pow_of_root (root_nonneg hx.le hr) hq,
  ]

/-- Lemma 5.6.9(b) (product of exponents) / Exercise 5.6.2 -/
theorem Real.ratPow_ratPow {x:Real} (hx: x > 0) (q r:ℚ) : (x^q)^r = x^(q*r) := by
  have hq:=q.den_pos
  have hr:=r.den_pos
  set tmp:ℚ:=((q.num*r.num):ℤ)/((q.den*r.den):ℕ)
  have:q*r=tmp:=by
    rw [←Rat.num_div_den q,←Rat.num_div_den r]
    simp [tmp]
    field_simp
  rw [this,←Rat.num_div_den q,ratPow_def hx _ q.den_pos,←Rat.num_div_den r,
    ratPow_def (zpow_pos _ ((root_pos hx.le hq).mpr hx)) _ hr]
  simp only [tmp]
  rw [ratPow_def hx _ (by nlinarith)]
  have:(x.root q.den^q.num).root r.den=(x.root q.den).root r.den^q.num:=by
    have hxq:=root_nonneg hx.le hq
    have hxqq:=zpow_nonneg hxq q.num
    have hxqr:=root_nonneg hxq hr
    apply pow_inj (root_nonneg hxqq hr) (zpow_nonneg hxqr q.num) hr
    rw [pow_of_root hxqq hr,←zpow_natCast,zpow_mul,mul_comm,←zpow_mul,zpow_natCast,pow_of_root hxq hr]
  rw [this,root_root hx.le hq hr,zpow_mul]

/-- Lemma 5.6.9(c) / Exercise 5.6.2 -/
theorem Real.ratPow_neg {x:Real} (hx: x > 0) (q:ℚ) : x^(-q) = 1 / x^q := by
  have hq:=q.den_pos
  rw [←Rat.num_div_den q,←neg_div,show -(q.num:ℚ)=(-q.num:ℤ) by simp,ratPow_def hx _ hq,ratPow_def hx _ hq,_root_.zpow_neg]
  ring

/-- Lemma 5.6.9(d) / Exercise 5.6.2 -/
theorem Real.ratPow_mono {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (h0: q > 0) : x > y ↔ x^q > y^q := by
  have hq:=q.den_pos
  rw [←Rat.num_div_den q,ratPow_def hx _ hq,ratPow_def hy _ hq,
    show q.num=(q.num).toNat by simp [h0.le]]
  constructor
  . intro h
    have:=(root_mono hx.le hy.le (n:=q.den) hq).mp h
    exact pow_gt_pow _ _ _ this (root_nonneg hy.le hq) (by simp [h0])
  intro h
  have:x.root q.den>y.root q.den:=by
    by_contra
    simp at this
    have:=zpow_ge_zpow this ((root_pos hx.le hq).mpr hx) (n:=q.num.toNat) (by simp [h0])
    linarith
  exact (root_mono hx.le hy.le hq).mpr this

/-- Lemma 5.6.9(e) (base greater than one) / Exercise 5.6.2 -/
theorem Real.ratPow_mono_of_gt_one {x:Real} (h1: x > 1) {q r:ℚ} : x^q > x^r ↔ q > r := by
  have hq:=q.den_pos
  have hr:=r.den_pos
  have hx:x>0:=by linarith
  rw [←Rat.num_div_den q,←Rat.num_div_den r,ratPow_def hx _ hq,ratPow_def hx _ hr]
  field_simp
  constructor
  . intro h
    have:=zpow_gt_zpow h (zpow_pos r.num ((root_pos hx.le hr).mpr hx)) (n:=r.den) (by simp [hr])
    rw [gt_iff_lt,zpow_mul,mul_comm,←zpow_mul,zpow_natCast,pow_of_root hx.le hr,zpow_mul] at this
    have:=zpow_gt_zpow this (zpow_pos _ hx) (n:=q.den) (by simp [hq])
    rw [gt_iff_lt,zpow_mul,zpow_mul,mul_comm (q.num*r.den),←gt_iff_lt,←zpow_mul,zpow_natCast,pow_of_root hx.le hq] at this
    rw [
      show q.num*r.den=r.num*q.den+(r.den*q.num-r.num*q.den) by ring,
      ←zpow_add _ _ _ (by linarith)
    ] at this
    field_simp at this
    set n:=r.den*q.num-r.num*q.den
    by_cases h:n>0
    . have:r.den*q.num>r.num*q.den:=by linarith
      exact_mod_cast this
    simp at h
    rw [le_iff_eq_or_lt] at h
    rcases h with h|h
    . rw [h] at this
      simp at this
    have h:-n>0:=by linarith
    have:=zpow_gt_zpow h1 (by simp) h
    simp at this
    field_simp at this
    linarith
  intro h
  have:(x.root r.den^r.num)^(r.den*q.den:ℤ)<(x.root q.den^q.num)^(r.den*q.den:ℤ):=by
    rw [zpow_mul,zpow_mul,show r.num*(r.den*q.den)=r.den*(r.num*q.den) by ring,←zpow_mul,zpow_natCast,pow_of_root hx.le hr,
      show q.num*(r.den*q.den)=q.den*(r.den*q.num) by ring,←gt_iff_lt,←zpow_mul,zpow_natCast,pow_of_root hx.le hq]
    have h:r.num*q.den<r.den*q.num:=mod_cast h
    rw [show r.den*q.num=r.num*q.den+(r.den*q.num-r.num*q.den) by ring,←zpow_add _ _ _ (by linarith)]
    field_simp
    have:=zpow_gt_zpow h1 (by simp) (n:=r.den*q.num-r.num*q.den) (by linarith)
    simp at this
    exact this
  by_contra
  simp at this
  have:=zpow_ge_zpow this (zpow_pos q.num ((root_pos hx.le hq).mpr hx)) (n:=r.den*q.den) (by nlinarith)
  linarith

/-- Lemma 5.6.9(e) (base less than one) / Exercise 5.6.2 -/
theorem Real.ratPow_mono_of_lt_one {x:Real} (hx0: 0 < x) (hx: x < 1) {q r:ℚ} : x^q > x^r ↔ q < r := by
  have hq:=q.den_pos
  have hr:=r.den_pos
  have h1:=hx
  have hx:x>0:=by linarith
  rw [←Rat.num_div_den q,←Rat.num_div_den r,ratPow_def hx _ hq,ratPow_def hx _ hr]
  field_simp
  constructor
  . intro h
    have:=zpow_gt_zpow h (zpow_pos r.num ((root_pos hx.le hr).mpr hx)) (n:=r.den) (by simp [hr])
    rw [gt_iff_lt,zpow_mul,mul_comm,←zpow_mul,zpow_natCast,pow_of_root hx.le hr,zpow_mul] at this
    have:=zpow_gt_zpow this (zpow_pos _ hx) (n:=q.den) (by simp [hq])
    rw [gt_iff_lt,zpow_mul,zpow_mul,mul_comm (q.num*r.den),←gt_iff_lt,←zpow_mul,zpow_natCast,pow_of_root hx.le hq] at this
    rw [
      show q.num*r.den=r.num*q.den+(r.den*q.num-r.num*q.den) by ring,
      ←zpow_add _ _ _ (by linarith)
    ] at this
    field_simp at this
    set n:=r.den*q.num-r.num*q.den
    by_cases h:n<0
    . have:q.num*r.den<q.den*r.num:=by linarith
      exact_mod_cast this
    simp at h
    rw [le_iff_eq_or_lt] at h
    rcases h with h|h
    . rw [h.symm] at this
      simp at this
    have:=zpow_gt_zpow h1 hx h
    simp at this
    field_simp at this
    linarith
  intro h
  have:(x.root r.den^r.num)^(r.den*q.den:ℤ)<(x.root q.den^q.num)^(r.den*q.den:ℤ):=by
    rw [zpow_mul,zpow_mul,show r.num*(r.den*q.den)=r.den*(r.num*q.den) by ring,←zpow_mul,zpow_natCast,pow_of_root hx.le hr,
      show q.num*(r.den*q.den)=q.den*(r.den*q.num) by ring,←gt_iff_lt,←zpow_mul,zpow_natCast,pow_of_root hx.le hq]
    have h:q.num*r.den<q.den*r.num:=mod_cast h
    rw [show r.num*q.den=r.den*q.num+(q.den*r.num-q.num*r.den) by ring,←zpow_add _ _ _ (by linarith)]
    field_simp
    have:=zpow_gt_zpow h1 hx (n:=q.den*r.num-q.num*r.den) (by linarith)
    simp at this
    exact this
  by_contra
  simp at this
  have:=zpow_ge_zpow this (zpow_pos q.num ((root_pos hx.le hq).mpr hx)) (n:=r.den*q.den) (by nlinarith)
  linarith

/-- Lemma 5.6.9(f) / Exercise 5.6.2 -/
theorem Real.ratPow_mul {x y:Real} (hx: x > 0) (hy: y > 0) (q:ℚ) : (x*y)^q = x^q * y^q := by
  have hq:=q.den_pos
  rw [←Rat.num_div_den q,ratPow_def (by nlinarith) _ hq,ratPow_def hx _ hq,ratPow_def hy _ hq,←mul_zpow,
    root_mul hx.le hy.le hq]

/-- Exercise 5.6.3 -/
theorem Real.pow_even (x:Real) {n:ℕ} (hn: Even n) : x^n ≥ 0 := by
  choose m hm using hn
  have hm:n=2*m:=by linarith
  rw [hm,←pow_mul,show x^2=x*x by linarith]
  exact pow_nonneg m (by
    by_cases h:x≥0
    . nlinarith
    simp at h
    nlinarith
  )

/-- Exercise 5.6.5 (a) -/
theorem Real.max_ratPow {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q > 0) :
  max (x^q) (y^q) = (max x y)^q := by
  by_cases h:x≥y
  . simp [h]
    by_contra
    simp at this
    have:=(ratPow_mono hy hx hq).mpr this
    linarith
  simp at h
  simp [h.le]
  rw [le_iff]
  left
  exact (ratPow_mono hy hx hq).mp h

/-- Exercise 5.6.5 (b) -/
theorem Real.min_ratPow {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q > 0) :
  min (x^q) (y^q) = (min x y)^q := by
  by_cases h:x≤y
  . simp [h]
    by_contra
    simp at this
    have:=(ratPow_mono hx hy hq).mpr this
    linarith
  simp at h
  simp [h.le]
  rw [le_iff]
  left
  exact (ratPow_mono hx hy hq).mp h

-- Final part of Exercise 5.6.5: state and prove versions of the above lemmas covering the case of negative q.
theorem Real.max_ratPow' {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q < 0) :
  max (x^q) (y^q) = (min x y)^q := by
  by_cases h:x≤y
  . simp [h]
    by_contra
    simp at this
    have:=(ratPow_mono hx hy (q:=-q) (by simp [hq])).mpr (by
      rw [ratPow_neg hy,ratPow_neg hx]
      have hx':=ratPow_pos hx q
      have hy':=ratPow_pos hy q
      field_simp
      exact this
    )
    linarith
  simp at h
  simp [h.le]
  rw [le_iff]
  left
  have:=(ratPow_mono hx hy (q:=-q) (by simp[hq])).mp h
  rw [ratPow_neg hx,ratPow_neg hy] at this
  have hx':=ratPow_pos hx q
  have hy':=ratPow_pos hy q
  field_simp at this
  exact this

theorem Real.min_ratPow' {x y:Real} (hx: x > 0) (hy: y > 0) {q:ℚ} (hq: q < 0) :
  min (x^q) (y^q) = (max x y)^q := by
  by_cases h:x≤y
  . simp [h]
    by_contra
    simp at this
    have:=(ratPow_mono hx hy (q:=-q) (by simp [hq])).mpr (by
      rw [ratPow_neg hy,ratPow_neg hx]
      have hx':=ratPow_pos hx q
      have hy':=ratPow_pos hy q
      field_simp
      exact this
    )
    linarith
  simp at h
  simp [h.le]
  rw [le_iff]
  left
  have:=(ratPow_mono hx hy (q:=-q) (by simp[hq])).mp h
  rw [ratPow_neg hx,ratPow_neg hy] at this
  have hx':=ratPow_pos hx q
  have hy':=ratPow_pos hy q
  field_simp at this
  exact this

end Chapter5
