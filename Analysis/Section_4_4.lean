import Mathlib.Tactic

/-!
# Analysis I, Section 4.4: gaps in the rational numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Irrationality of √2, and related facts about the rational numbers

Many of the results here can be established more quickly by relying more heavily on the Mathlib
API; one can set oneself the exercise of doing so.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

/-- Proposition 4.4.1 (Interspersing of integers by rationals) / Exercise 4.4.1 -/
theorem Rat.between_int (x:ℚ) : ∃! n:ℤ, n ≤ x ∧ x < n+1 := by
  have:∃n:ℤ,n≤x∧x<n+1:=by
    have:=lt_trichotomy x 0
    rcases this with hlz|hez|hgz
    . by_contra h
      rw [not_exists] at h
      have:∀n:ℤ,n>x→n-1>x:=by
        intro n hn
        have h:=h (n-1)
        grind
      have hn:∀n:ℕ,-n>x:=by
        intro n
        induction n with
        | zero=>simp [hlz]
        | succ n ih=>
          have:=this (-n)
          simp at this
          grind
      have hx:(x.num:ℚ)<0:=by
        have h:=hlz
        rw [←Rat.num_div_den x] at h
        have:0<(x.den:ℚ):=by exact_mod_cast x.den_pos
        have:=div_neg_iff.mp h
        grind
      have:x.num<0:=by exact_mod_cast hx
      have:-x.num>0:=by simp [this]
      have h:=hn (-x.num).toNat
      have:=Int.toNat_of_nonneg this.le
      have:((-x.num).toNat:ℚ)=-x.num:=by exact_mod_cast this
      rw [this] at h
      simp at h
      let p:=x.num
      change x<p at h
      rw [←Rat.num_div_den x] at h
      field_simp at h
      simp [p] at h
      have:x.den≥1:=by
        have:=x.den_pos
        grind
      have:(x.den:ℚ)≥1:=by exact_mod_cast this
      have:(x.den:ℚ)*x.num≤x.num:=by
        have:=mul_le_mul_of_nonpos_left this hx.le
        grind
      linarith
    . use 0
      rw [hez]
      simp
    . by_contra h
      rw [not_exists] at h
      have:∀n:ℤ,n≤x→n+1≤x:=by
        intro n hnx
        have h:=h n
        grind
      have hn:∀n:ℕ,n≤x:=by
        intro n
        induction n with
        | zero=>exact hgz.le
        | succ n ih=>
          norm_num
          exact by exact_mod_cast this n ih
      have hn:=hn ((x.num).toNat+1)
      have hdenpos:(x.den:ℚ)>0:=by exact_mod_cast x.den_pos
      have hnumpos:(x.num:ℚ)>0:=by
        rw [←Rat.num_div_den x] at hgz
        have:=div_pos_iff.mp hgz
        grind
      have:x.num>0:=by exact_mod_cast hnumpos
      have:=Int.toNat_of_nonneg this.le
      have:(x.num.toNat:ℚ)=x.num:=by exact_mod_cast this
      norm_num at hn
      rw [this] at hn
      let p:=x.num
      change p+1≤x at hn
      rw [←Rat.num_div_den x] at hn
      field_simp at hn
      simp [p,add_mul] at hn
      have:(x.num:ℚ)≤x.num*x.den:=by
        have:x.den≥1:=by
          have:=x.den_pos
          grind
        have:(x.den:ℚ)≥1:=by exact_mod_cast this
        nlinarith
      have:=le_trans hn this
      linarith
  choose n hn using this
  refine ⟨n,hn,?_⟩
  intro m hm
  by_contra h
  have:=lt_trichotomy m n
  simp only [h,false_or] at this
  rcases this with h|h
  . have:m+1≤n:=by grind
    have:((m:ℚ)+1)≤n:=by exact_mod_cast this
    have:=lt_of_lt_of_le hm.2 this
    grind
  have:n+1≤m:=by grind
  have:((n:ℚ)+1)≤m:=by exact_mod_cast this
  have:=lt_of_lt_of_le hn.2 this
  grind

theorem Nat.exists_gt (x:ℚ) : ∃ n:ℕ, n > x := by
  choose n hn huniq using Rat.between_int x
  by_cases h:n<0
  . use 1
    have:(n:ℚ)+1<1:=by simp [h]
    have:=lt_trans hn.2 this
    simp [this]
  simp at h
  use n.toNat+1
  norm_num
  have:n.toNat=n:=by simp [h]
  have:(n.toNat:ℚ)=n:=by exact_mod_cast this
  rw [this]
  exact hn.2

/-- Proposition 4.4.3 (Interspersing of rationals) -/
theorem Rat.exists_between_rat {x y:ℚ} (h: x < y) : ∃ z:ℚ, x < z ∧ z < y := by
  -- This proof is written to follow the structure of the original text.
  -- The reader is encouraged to find shorter proofs, for instance
  -- using Mathlib's `linarith` tactic.
  use (x+y)/2
  have h' : x/2 < y/2 := by
    rw [show x/2 = x*(1/2) by ring, show y/2 = y*(1/2) by ring]
    apply mul_lt_mul_of_pos_right h; positivity
  constructor
  . convert add_lt_add_right h' (x/2) using 1 <;> ring
  convert add_lt_add_right h' (y/2) using 1 <;> ring

/-- Exercise 4.4.2 (a) -/
theorem Nat.no_infinite_descent : ¬ ∃ a:ℕ → ℕ, ∀ n, a (n+1) < a n := by
  by_contra h
  choose a ha using h
  have:∀n:ℕ,a n≤a 0-n:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      have:=ha n
      have:a (n+1)≤a n-1:=by grind
      grind
  have ha:=ha (a 0)
  have:=this (a 0)
  simp at this
  rw [this] at ha
  omega

/-- Exercise 4.4.2 (b) -/
def Int.infinite_descent : Decidable (∃ a:ℕ → ℤ, ∀ n, a (n+1) < a n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isTrue
  use fun n↦-n
  intro n
  simp

/-- Exercise 4.4.2 (b') -/
def Rat.pos_infinite_descent : Decidable (∃ a:ℕ → {x: ℚ // 0 < x}, ∀ n, a (n+1) < a n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isTrue
  classical
  use fun n↦
    if hn:n=0 then ⟨2,by simp⟩
    else ⟨1/n,by
      simp
      omega
    ⟩
  intro n
  by_cases hn:n=0
  . simp [hn]
  simp [hn]
  have:(n:ℚ)>0:=by simp; omega
  field_simp
  simp

#check even_iff_exists_two_mul
#check odd_iff_exists_bit1

theorem Nat.even_or_odd'' (n:ℕ) : Even n ∨ Odd n := by
  choose x hx huniq using Rat.between_int (n/2)
  field_simp at hx
  simp [mul_add] at hx
  by_cases hn:n=2*x
  . left
    have:x≥0:=by
      by_contra
      simp at this
      have:2*x<0:=by linarith
      rw [hn.symm] at this
      have:n<0:=by exact_mod_cast this
      simp at this
    rw [even_iff_exists_two_mul]
    use x.toNat
    have:=Int.toNat_of_nonneg this
    rw [this.symm] at hn
    exact by exact_mod_cast hn
  right
  have:=lt_trichotomy (n:ℤ) (2*x+1)
  rcases this with h|h|h
  . have:n≤2*x:=by grind
    rw [le_iff_eq_or_lt] at this
    simp [hn] at this
    have:(n:ℚ)<2*x:=by exact_mod_cast this
    grind
  . rw [odd_iff_exists_bit1]
    use x.toNat
    have:x≥0:=by
      by_contra
      simp at this
      have:2*x<0:=by linarith
      have:(n:ℤ)<1:=by linarith
      have:n<1:=by exact_mod_cast this
      simp at this
      rw [this] at h
      simp at h
      have h:=add_eq_zero_iff_eq_neg.mp h.symm
      by_cases hx:x≥0
      . have:2*x≥0:=by linarith
        rw [h] at this
        simp at this
      simp at hx
      have:x≤-1:=by grind
      have:2*x≤-2:=by linarith
      rw [h] at this
      simp at this
    have:=Int.toNat_of_nonneg this
    rw [this.symm] at h
    exact by exact_mod_cast h
  . have:2*x+2≤n:=by grind
    have:2*(x:ℚ)+2≤n:=by exact_mod_cast this
    grind

theorem Nat.not_even_and_odd (n:ℕ) : ¬ (Even n ∧ Odd n) := by
  by_contra h
  rw [even_iff_exists_two_mul,odd_iff_exists_bit1] at h
  choose x hx using h.1
  choose y hy using h.2
  have:=hx.symm.trans hy
  have:=lt_trichotomy x y
  rcases this with h|h|h
  . have hy:y=x+(y-x):=by grind
    rw [hy,mul_add] at this
    have:2*(y-x)+1=0:=by grind
    have:=add_eq_zero.mp this
    simp at this
  . rw [h] at this
    simp at this
  . have hx:x=y+(x-y):=by grind
    rw [hx,mul_add] at this
    have:2*(x-y)=1:=by grind
    have:=mul_eq_one.mp this
    simp at this

#check Nat.rec

/-- Proposition 4.4.4 / Exercise 4.4.3  -/
theorem Rat.not_exist_sqrt_two : ¬ ∃ x:ℚ, x^2 = 2 := by
  -- This proof is written to follow the structure of the original text.
  by_contra h; choose x hx using h
  have hnon : x ≠ 0 := by aesop
  wlog hpos : x > 0
  . apply this _ _ _ (show -x>0 by simp; order) <;> grind
  have hrep : ∃ p q:ℕ, p > 0 ∧ q > 0 ∧ p^2 = 2*q^2 := by
    use x.num.toNat, x.den
    observe hnum_pos : x.num > 0
    observe hden_pos : x.den > 0
    refine ⟨ by simp [hpos], hden_pos, ?_ ⟩
    rw [←num_div_den x] at hx; field_simp at hx
    have hnum_cast : x.num = x.num.toNat := Int.eq_natCast_toNat.mpr (by positivity)
    rw [hnum_cast] at hx; norm_cast at hx; grind
  set P : ℕ → Prop := fun p ↦ p > 0 ∧ ∃ q > 0, p^2 = 2*q^2
  have hP : ∃ p, P p := by aesop
  have hiter (p:ℕ) (hPp: P p) : ∃ q, q < p ∧ P q := by
    obtain hp | hp := p.even_or_odd''
    . rw [even_iff_exists_two_mul] at hp
      obtain ⟨ k, rfl ⟩ := hp
      choose q hpos hq using hPp.2
      have : q^2 = 2 * k^2 := by linarith
      use q; constructor
      . by_contra h
        simp at h
        have h:=pow_le_pow_left' h 2
        rw [hq,two_mul,add_le_iff_nonpos_right] at h
        have h':=pow_two_nonneg q
        have:=le_antisymm h h'
        have:=pow_pos hpos 2
        omega
      exact ⟨ hpos, k, by linarith [hPp.1], this ⟩
    have h1 : Odd (p^2) := by
      --(2x+1)
      rw [odd_iff_exists_bit1] at hp
      choose b hb using hp
      use 2*b^2+2*b
      rw [hb]
      ring
    have h2 : Even (p^2) := by
      choose q hpos hq using hPp.2
      rw [even_iff_exists_two_mul]
      use q^2
    observe : ¬(Even (p ^ 2) ∧ Odd (p ^ 2))
    tauto
  classical
  set f : ℕ → ℕ := fun p ↦ if hPp: P p then (hiter p hPp).choose else 0
  have hf (p:ℕ) (hPp: P p) : (f p < p) ∧ P (f p) := by
    simp [f, hPp]; exact (hiter p hPp).choose_spec
  choose p hP using hP
  set a : ℕ → ℕ := Nat.rec p (fun n p ↦ f p)
  have ha (n:ℕ) : P (a n) := by
    induction n with
    | zero => exact hP
    | succ n ih => exact (hf _ ih).2
  have hlt (n:ℕ) : a (n+1) < a n := by
    have : a (n+1) = f (a n) := n.rec_add_one p (fun n p ↦ f p)
    grind
  exact Nat.no_infinite_descent ⟨ a, hlt ⟩


/-- Proposition 4.4.5 -/
theorem Rat.exist_approx_sqrt_two {ε:ℚ} (hε:ε>0) : ∃ x ≥ (0:ℚ), x^2 < 2 ∧ 2 < (x+ε)^2 := by
  -- This proof is written to follow the structure of the original text.
  by_contra! h
  have (n:ℕ): (n*ε)^2 < 2 := by
    induction' n with n hn; simp
    simp [add_mul]
    apply lt_of_le_of_ne (h (n*ε) (by positivity) hn)
    have := not_exist_sqrt_two
    aesop
  choose n hn using Nat.exists_gt (2/ε)
  rw [gt_iff_lt, div_lt_iff₀', mul_comm, ←sq_lt_sq₀] at hn <;> try positivity
  grind

/-- Example 4.4.6 -/
example :
  let ε:ℚ := 1/1000
  let x:ℚ := 1414/1000
  x^2 < 2 ∧ 2 < (x+ε)^2 := by norm_num
