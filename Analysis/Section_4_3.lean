import Mathlib.Tactic

/-!
# Analysis I, Section 4.3: Absolute value and exponentiation

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Basic properties of absolute value and exponentiation on the rational numbers (here we use the
  Mathlib rational numbers {lean}`ℚ` rather than the Section 4.2 rational numbers).

Note: to avoid notational conflict, we are using the standard Mathlib definitions of absolute
value and exponentiation.  As such, it is possible to solve several of the exercises here rather
easily using the Mathlib API for these operations.  However, the spirit of the exercises is to
solve these instead using the API provided in this section, as well as more basic Mathlib API for
the rational numbers that does not reference either absolute value or exponentiation.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/


/--
  This definition needs to be made outside of the Section 4.3 namespace for technical reasons.
-/
def Rat.Close (ε : ℚ) (x y:ℚ) := |x-y| ≤ ε


namespace Section_4_3

/-- Definition 4.3.1 (Absolute value) -/
abbrev abs (x:ℚ) : ℚ := if x > 0 then x else (if x < 0 then -x else 0)

/-- Definition 4.3.1 (Absolute value) (positive case) -/
theorem abs_of_pos {x: ℚ} (hx: 0 < x) : abs x = x := by grind

/-- Definition 4.3.1 (Absolute value) (negative case) -/
theorem abs_of_neg {x: ℚ} (hx: x < 0) : abs x = -x := by grind

/-- Definition 4.3.1 (Absolute value) (zero case) -/
theorem abs_of_zero : abs 0 = 0 := rfl

/--
  (Not from textbook) This definition of absolute value agrees with the Mathlib one.
  Henceforth we use the Mathlib absolute value.
-/
theorem abs_eq_abs (x: ℚ) : abs x = |x| := by
  grind

abbrev dist (x y : ℚ) := |x - y|

/--
  Definition 4.3.2 (Distance).
  We avoid the Mathlib notion of distance here because it is real-valued.
-/
theorem dist_eq (x y: ℚ) : dist x y = |x-y| := rfl

/-- Proposition 4.3.3(a) (non-negativity) / Exercise 4.3.1 -/
theorem abs_nonneg (x: ℚ) : |x| ≥ 0 := by grind

/-- Proposition 4.3.3(a) (vanishing iff zero) / Exercise 4.3.1 -/
theorem abs_eq_zero_iff (x: ℚ) : |x| = 0 ↔ x = 0 := by grind

/-- Proposition 4.3.3(b) / Exercise 4.3.1 -/
theorem abs_add (x y:ℚ) : |x + y| ≤ |x| + |y| := by grind

/-- Proposition 4.3.3(c) (two-sided bound) / Exercise 4.3.1 -/
theorem abs_le_iff (x y:ℚ) : -y ≤ x ∧ x ≤ y ↔ |x| ≤ y := by grind

/-- Proposition 4.3.3(c) (bounded by own absolute value) / Exercise 4.3.1 -/
theorem le_abs (x:ℚ) : -|x| ≤ x ∧ x ≤ |x| := by grind

/-- Proposition 4.3.3(d) (multiplicativity) / Exercise 4.3.1 -/
theorem abs_mul (x y:ℚ) : |x * y| = |x| * |y| := by grind

/-- Proposition 4.3.3(d) (negation) / Exercise 4.3.1 -/
theorem abs_neg (x:ℚ) : |-x| = |x| := by grind

/-- Proposition 4.3.3(e) (non-negativity) / Exercise 4.3.1 -/
theorem dist_nonneg (x y:ℚ) : dist x y ≥ 0 := by grind

/-- Proposition 4.3.3(e) (vanishing iff equal) / Exercise 4.3.1 -/
theorem dist_eq_zero_iff (x y:ℚ) : dist x y = 0 ↔ x = y := by
  grind

/-- Proposition 4.3.3(f) / Exercise 4.3.1 -/
theorem dist_symm (x y:ℚ) : dist x y = dist y x := by grind

/-- Proposition 4.3.3(g) / Exercise 4.3.1 -/
theorem dist_le (x y z:ℚ) : dist x z ≤ dist x y + dist y z := by grind

/--
  Definition 4.3.4 (eps-closeness).  In the text the notion is undefined for ε zero or negative,
  but it is more convenient in Lean to assign a "junk" definition in this case.  But this also
  allows some relaxations of hypotheses in the lemmas that follow.
-/
theorem close_iff (ε x y:ℚ): ε.Close x y ↔ |x - y| ≤ ε := by rfl

/-- Examples 4.3.6 (a) -/
example : (0.1:ℚ).Close (0.99:ℚ) (1.01:ℚ) := by
  rw [close_iff]
  linarith

/-- Examples 4.3.6 (b) -/
example : ¬ (0.01:ℚ).Close (0.99:ℚ) (1.01:ℚ) := by
  intro h
  rw [close_iff] at h
  linarith

/-- Examples 4.3.6 (c) -/
example (ε : ℚ) (hε : ε > 0) : ε.Close 2 2 := by
  rw [close_iff]
  simp
  grind

theorem close_refl (x:ℚ) : (0:ℚ).Close x x := by
  rw [close_iff]
  simp

/-- Proposition 4.3.7(a) / Exercise 4.3.2 -/
theorem eq_if_close (x y:ℚ) : x = y ↔ ∀ ε:ℚ, ε > 0 → ε.Close x y := by
  constructor
  . intro h ε hε
    rw [close_iff,h]
    simp
    grind
  intro h
  by_contra hx
  have:=h ((dist x y)/2) (by
    observe:dist x y>0
    grind
  )
  rw [close_iff,dist] at this
  grind

/-- Proposition 4.3.7(b) / Exercise 4.3.2 -/
theorem close_symm (ε x y:ℚ) : ε.Close x y ↔ ε.Close y x := by
  simp only [close_iff]
  grind

/-- Proposition 4.3.7(c) / Exercise 4.3.2 -/
theorem close_trans {ε δ x y z:ℚ} (hxy: ε.Close x y) (hyz: δ.Close y z) :
    (ε + δ).Close x z := by
    rw [close_iff] at hxy hyz
    rw [close_iff]
    grind

/-- Proposition 4.3.7(d) (addition) / Exercise 4.3.2 -/
theorem add_close {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε + δ).Close (x+z) (y+w) := by
    rw [close_iff] at hxy hzw
    rw [close_iff]
    grind

/-- Proposition 4.3.7(d) (subtraction) / Exercise 4.3.2 -/
theorem sub_close {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε + δ).Close (x-z) (y-w) := by
    rw [close_iff] at hxy hzw
    rw [close_iff]
    grind

/-- Proposition 4.3.7(e) / Exercise 4.3.2, slightly strengthened -/
theorem close_mono {ε ε' x y:ℚ} (hxy: ε.Close x y) (hε: ε' ≥  ε) :
    ε'.Close x y := by
    rw [close_iff] at hxy
    rw [close_iff]
    exact le_trans hxy hε

/-- Proposition 4.3.7(f) / Exercise 4.3.2 -/
theorem close_between {ε x y z w:ℚ} (hxy: ε.Close x y) (hxz: ε.Close x z)
  (hbetween: (y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) : ε.Close x w := by
  rw [close_iff] at hxy hxz
  rw [close_iff]
  grind

/-- Proposition 4.3.7(g) / Exercise 4.3.2 -/
theorem close_mul_right {ε x y z:ℚ} (hxy: ε.Close x y) :
    (ε*|z|).Close (x * z) (y * z) := by
    rw [close_iff] at hxy
    rw [close_iff]
    have:x*z-y*z=(x-y)*z:=by ring
    rw [this]
    observe:|(x-y)*z| = |x-y| * |z|
    rw [this]
    by_cases h:z=0
    . rw [h]
      simp
    observe:|z| >0
    exact (mul_le_mul_iff_left₀ this).mpr hxy

/-- Proposition 4.3.7(h) / Exercise 4.3.2 -/
theorem close_mul_mul {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε*|z|+δ*|x|+ε*δ).Close (x * z) (y * w) := by
  -- The proof is written to follow the structure of the original text, though
  -- non-negativity of ε and δ are implied and don't need to be provided as
  -- explicit hypotheses.
  have hε : ε ≥ 0 := le_trans (abs_nonneg _) hxy
  set a := y-x
  have ha : y = x + a := by grind
  have haε: |a| ≤ ε := by rwa [close_symm, close_iff] at hxy
  set b := w-z
  have hb : w = z + b := by grind
  have hbδ: |b| ≤ δ := by rwa [close_symm, close_iff] at hzw
  have : y*w = x * z + a * z + x * b + a * b := by grind
  rw [close_symm, close_iff]
  calc
    _ = |a * z + b * x + a * b| := by grind
    _ ≤ |a * z + b * x| + |a * b| := abs_add _ _
    _ ≤ |a * z| + |b * x| + |a * b| := by grind [abs_add]
    _ = |a| * |z| + |b| * |x| + |a| * |b| := by grind [abs_mul]
    _ ≤ _ := by gcongr

/-- This variant of Proposition 4.3.7(h) was not in the textbook, but can be useful
in some later exercises. -/
theorem close_mul_mul' {ε δ x y z w:ℚ} (hxy: ε.Close x y) (hzw: δ.Close z w) :
    (ε*|z|+δ*|y|).Close (x * z) (y * w) := by
    rw [close_iff]
    -- rw [close_iff] at hxy hzw
    have h:=close_mul_right hxy (z:=z)
    rw [close_iff] at h
    have h':=close_mul_right hzw (z:=y)
    rw [close_iff] at h'
    grind

/-- Definition 4.3.9 (exponentiation) (base case).  Here we use the Mathlib definition. -/
lemma pow_zero (x:ℚ) : x^0 = 1 := _root_.pow_zero x

example : (0:ℚ)^0 = 1 := pow_zero 0

/-- Definition 4.3.9 (exponentiation) (inductive step).  Here we use the Mathlib definition. -/
lemma pow_succ (x:ℚ) (n:ℕ) : x^(n+1) = x^n * x := _root_.pow_succ x n

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (exponent sum) / Exercise 4.3.3 -/
theorem pow_add (x:ℚ) (m n:ℕ) : x^n * x^m = x^(n+m) := by grind

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (exponent product) / Exercise 4.3.3 -/
theorem pow_mul (x:ℚ) (m n:ℕ) : (x^n)^m = x^(n*m) := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,ih,pow_add,mul_add]
    simp

/-- Proposition 4.3.10(a) (Properties of exponentiation, I) (product base) / Exercise 4.3.3 -/
theorem mul_pow (x y:ℚ) (n:ℕ) : (x*y)^n = x^n * y^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    simp only [pow_succ,ih]
    ring

/-- Proposition 4.3.10(b) (Properties of exponentiation, I) / Exercise 4.3.3 -/
theorem pow_eq_zero (x:ℚ) (n:ℕ) (hn : 0 < n) : x^n = 0 ↔ x = 0 := by
  constructor
  . intro h
    induction n with
    | zero=>linarith
    | succ n ih=>
      rw [pow_succ] at h
      have:=mul_eq_zero.mp h
      rcases this with hl|hr
      . by_cases h0:n=0
        . rw [h0] at hl
          linarith
        observe:0<n
        exact ih this hl
      exact hr
  intro h
  rw [h]
  simp
  omega

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (non-negativity) / Exercise 4.3.3 -/
theorem pow_nonneg {x:ℚ} (n:ℕ) (hx: x ≥ 0) : x^n ≥ 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    exact mul_nonneg ih hx

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (positivity) / Exercise 4.3.3 -/
theorem pow_pos {x:ℚ} (n:ℕ) (hx: x > 0) : x^n > 0 := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    exact mul_pos ih hx

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (monotonicity) / Exercise 4.3.3 -/
theorem pow_ge_pow (x y:ℚ) (n:ℕ) (hxy: x ≥ y) (hy: y ≥ 0) : x^n ≥ y^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    simp only [pow_succ]
    have:=mul_le_mul_of_nonneg_right ih (le_trans hy hxy)
    have:=mul_le_mul_of_nonneg_right hxy (pow_nonneg n hy)
    grind

/-- Proposition 4.3.10(c) (Properties of exponentiation, I) (strict inequality) / Exercise 4.3.3 -/
theorem pow_gt_pow (x y:ℚ) (n:ℕ) (hxy: x > y) (hy: y ≥ 0) (hn: n > 0) : x^n > y^n := by
  induction n with
  | zero=>linarith
  | succ n ih=>
    by_cases h:n=0
    . rw [h]
      simp [hxy]
    have h:n>0:=by omega
    have ih:=ih h
    have hx:x>0:=lt_of_le_of_lt hy hxy
    by_cases h:y^n=0
    . rw [pow_succ y,h]
      have:=pow_pos (n+1) hx
      simp [this]
    have h:y^n>0:=by
      have:=pow_nonneg n hy
      rw [ge_iff_le,le_iff_eq_or_lt] at this
      grind
    simp only [pow_succ]
    have:=(mul_lt_mul_iff_left₀ hx).mpr ih
    have:=(mul_lt_mul_iff_left₀ h).mpr hxy
    grind

/-- Proposition 4.3.10(d) (Properties of exponentiation, I) / Exercise 4.3.3 -/
theorem pow_abs (x:ℚ) (n:ℕ) : |x|^n = |x^n| := by grind

/--
  Definition 4.3.11 (Exponentiation to a negative number).
  Here we use the Mathlib notion of integer exponentiation
-/
theorem zpow_neg (x:ℚ) (n:ℕ) : x^(-(n:ℤ)) = 1/(x^n) := by simp

example (x:ℚ): x^(-3:ℤ) = 1/(x^3) := zpow_neg x 3

example (x:ℚ): x^(-3:ℤ) = 1/(x*x*x) := by convert zpow_neg x 3; ring

theorem pow_eq_zpow (x:ℚ) (n:ℕ): x^(n:ℤ) = x^n := zpow_natCast x n

lemma zero_zpow (n:ℤ) (hn:n≠0):(0:ℚ)^n=0:=_root_.zero_zpow n hn

lemma zpow_succ (x:ℚ) (n:ℤ) (hx:x≠0):x^(n+1)=x^n*x:=by
  by_cases hn:0≤n
  . have h:=pow_succ x n.toNat
    have:=Int.toNat_of_nonneg hn
    rw [this.symm]
    exact (by exact_mod_cast h)
  simp at hn
  have hn:-n>0:=by simp [hn]
  have:n=-(-n):=by simp
  rw [this]
  have:=Int.toNat_of_nonneg hn.le
  rw [this.symm]
  have:=zpow_neg x (-n).toNat
  rw [this]
  have h:=zpow_neg x (-n-1).toNat
  have:(-n-1).toNat=(-n).toNat-1:=by simp
  rw [this] at h
  have:(-((-n).toNat-1:ℕ):ℤ)=-((-n).toNat:ℤ)+1:=by grind
  rw [this] at h
  rw [h]
  have h:=pow_succ x ((-n).toNat-1)
  have:(-n).toNat≥1:=by grind
  simp [this] at h
  rw [h]
  field_simp

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (exponent sum) / Exercise 4.3.4 -/
theorem zpow_add (x:ℚ) (n m:ℤ) (hx: x ≠ 0): x^n * x^m = x^(n+m) := by
  have hp:∀n:ℕ,x^(n:ℤ)*x^m=x^((n:ℤ)+m):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      simp
      rw [add_assoc,add_comm 1,←add_assoc]
      rw [zpow_succ _ _ hx,zpow_succ _ _ hx,ih.symm]
      ring
  have hn:∀n:ℕ,x^(-n:ℤ)*x^m=x^(-(n:ℤ)+m):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      simp
      have h:=zpow_succ x (-(n+1)) hx
      simp only [neg_add_rev, Int.reduceNeg, neg_add_cancel_comm] at h
      have h:=congrArg (fun p↦p*x^m) h
      simp only at h
      rw [ih,mul_assoc,mul_comm x,←mul_assoc] at h
      have h:=(div_eq_iff hx).mpr h
      rw [h.symm]
      have h:=zpow_succ x (-1+(-n)+m) hx
      have h:=(div_eq_iff hx).mpr h
      rw [h.symm]
      ring_nf
  by_cases h:n≥0
  . have:=Int.toNat_of_nonneg h
    rw [this.symm]
    exact hp n.toNat
  simp at h
  have:-n>0:=by simp [h]
  have:=Int.toNat_of_nonneg this.le
  have:-(-n).toNat=n:=by grind
  rw [this.symm]
  exact hn (-n).toNat

lemma zpow_not_zero (x:ℚ) (n:ℤ) (hx:x≠0):x^n≠0:=by
  cases n with
  | ofNat n=>
    simp [hx]
  | negSucc n=>
    simp [hx]

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (exponent product) / Exercise 4.3.4 -/
theorem zpow_mul (x:ℚ) (n m:ℤ) : (x^n)^m = x^(n*m) := by
  by_cases hx:x=0
  . rw [hx]
    by_cases hnm:n*m=0
    . have:=mul_eq_zero.mp hnm
      rcases this with h|h
      . rw [h]
        simp
      rw [h]
      simp
    have:=mul_ne_zero_iff.mp hnm
    rw [zero_zpow _ this.1,zero_zpow _ this.2,zero_zpow _ hnm]
  have hnz:=zpow_not_zero x n hx
  have hp:∀m:ℕ,(x^n)^m=x^(n*m):=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      have:=zpow_succ (x^n) m hnz
      have:(x^n)^(m+1)=(x^n)^m*x^n:=by exact_mod_cast this
      rw [this,ih,zpow_add _ _ _ hx]
      have:((m+1:ℕ):ℤ)=(m:ℤ)+1:=by simp
      rw [this]
      ring_nf
  have hn:∀m:ℕ,(x^n)^(-m:ℤ)=x^(n*(-m:ℤ)):=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      have:-((m+1:ℕ):ℤ)=(-m:ℤ)-1:=by grind
      rw [this]
      have:=zpow_succ (x^n) (-(m:ℤ)-1) hnz
      simp only [sub_add_cancel] at this
      have:=(div_eq_iff hnz).mpr this
      rw [this.symm,ih]
      have:=zpow_add x (n*(-(m:ℤ)-1)) n hx
      symm at this
      have:=(div_eq_iff hnz).mpr this
      rw [this.symm]
      ring_nf
  by_cases hm:m≥0
  . have:=Int.toNat_of_nonneg hm
    rw [this.symm]
    exact (by exact_mod_cast hp m.toNat)
  simp at hm
  have hm:-m>0:=by simp [hm]
  have:=Int.toNat_of_nonneg hm.le
  have:-(-m).toNat=m:=by grind
  rw [this.symm]
  exact hn (-m).toNat

/-- Proposition 4.3.12(a) (Properties of exponentiation, II) (product base) / Exercise 4.3.4 -/
theorem mul_zpow (x y:ℚ) (n:ℤ) : (x*y)^n = x^n * y^n := by
  by_cases hx:x=0
  . rw [hx]
    simp
    by_cases hn:n=0
    . rw [hn]
      simp
    rw [zero_zpow _ hn]
    simp
  cases n with
  | ofNat n=>
    exact mul_pow x y n
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this]
    simp only [zpow_neg]
    have:=mul_pow x y (n+1)
    rw [this]
    ring

/-- Proposition 4.3.12(b) (Properties of exponentiation, II) (positivity) / Exercise 4.3.4 -/
theorem zpow_pos {x:ℚ} (n:ℤ) (hx: x > 0) : x^n > 0 := by
  cases n with
  | ofNat n=>
    exact pow_pos n hx
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this,zpow_neg]
    have:=pow_pos (n+1) hx
    have:=div_pos (a:=1) (by simp) this
    exact this

/-- Proposition 4.3.12(b) (Properties of exponentiation, II) (monotonicity) / Exercise 4.3.4 -/
theorem zpow_ge_zpow {x y:ℚ} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n > 0): x^n ≥ y^n := by
  cases n with
  | ofNat n=>
    exact pow_ge_pow x y n hxy hy.le
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this] at hn
    linarith

theorem zpow_ge_zpow_ofneg {x y:ℚ} {n:ℤ} (hxy: x ≥ y) (hy: y > 0) (hn: n < 0) : x^n ≤ y^n := by
  cases n with
  | ofNat n=>
    have:Int.ofNat n=n:=by grind
    rw [this] at hn
    linarith
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this]
    simp only [zpow_neg]
    have:=pow_ge_pow x y (n+1) hxy hy.le
    have:x>0:=lt_of_lt_of_le hy hxy
    have:=zpow_pos (n+1) this
    field_simp
    omega

/-- Proposition 4.3.12(c) (Properties of exponentiation, II) / Exercise 4.3.4 -/
theorem zpow_inj {x y:ℚ} {n:ℤ} (hx: x > 0) (hy : y > 0) (hn: n ≠ 0) (hxy: x^n = y^n) : x = y := by
  have hne:∀n>0,x≠y→x^n≠y^n:=by
    intro n hpos hne
    by_cases hxy:x<y
    . have:=pow_gt_pow y x n hxy hx.le hpos
      grind
    have hxy:x>y:=by grind
    have:=pow_gt_pow x y n hxy hy.le hpos
    grind
  have hinj:∀n≠0,x^n=y^n→x=y:=by
    intro n hnz hxy
    by_contra h
    have:=hne n (by omega) h
    exact this hxy
  cases n with
  | ofNat n=>
    have:Int.ofNat n=n:=by simp
    rw [this] at hn hxy
    have hn:n≠0:=by exact_mod_cast hn
    have hxy:x^n=y^n:=by exact_mod_cast hxy
    exact hinj n hn hxy
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this] at hn hxy
    simp only [zpow_neg] at hxy
    have:=zpow_not_zero x (n+1) (by grind)
    have:=zpow_not_zero y (n+1) (by grind)
    field_simp at hxy
    exact hinj (n+1) (by simp) hxy.symm

/-- Proposition 4.3.12(d) (Properties of exponentiation, II) / Exercise 4.3.4 -/
theorem zpow_abs (x:ℚ) (n:ℤ) : |x|^n = |x^n| := by
  cases n with
  | ofNat n=>
    have:Int.ofNat n=n:=by simp
    rw [this]
    exact pow_abs _ _
  | negSucc n=>
    have:Int.negSucc n=-(n+1:ℕ):=by omega
    rw [this]
    simp only [zpow_neg]
    have:=pow_abs x (n+1)
    rw [this]
    have h:=lt_trichotomy (x^(n+1)) 0
    rcases h with h|h|h
    . rw [abs_of_nonpos h.le]
      have:=(div_neg_iff (a:=1) (b:=x^(n+1))).mpr (by
        left
        simp [h]
      )
      rw [abs_of_nonpos this.le]
      simp
    . rw [h]
      simp
    . rw [abs_of_nonneg h.le]
      have:=(div_pos_iff (a:=1) (b:=x^(n+1))).mpr (by
        left
        simp [h]
      )
      rw [abs_of_nonneg this.le]

/-- Exercise 4.3.5 -/
theorem two_pow_geq (N:ℕ) : 2^N ≥ N := by
  have:(2:ℚ)^N≥N:=by
    induction N with
    | zero=>simp
    | succ N ih=>
      rw [pow_succ,mul_two,show ((N+1:ℕ):ℚ)=(N:ℚ)+1 by simp]
      have:2^N+2^N≥(N:ℚ)+N:=by linarith
      by_cases h:N=0
      . rw [h]
        simp
      have:N≥1:=by omega
      have:(N:ℚ)≥1:=by exact_mod_cast this
      linarith
  exact (by exact_mod_cast this)
