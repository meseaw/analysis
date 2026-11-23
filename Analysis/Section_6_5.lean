import Mathlib.Tactic
import Analysis.Section_6_4

/-!
# Analysis I, Section 6.5: Some standard limits

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Some standard limits, including limits of sequences of the form 1/n^α, x^n, and x^(1/n).

-/

namespace Chapter6

theorem Sequence.lim_of_const (c:ℝ) :  ((fun (_:ℕ) ↦ c):Sequence).TendsTo c := by
  intro ε hε
  use 0
  simp
  intro n hn
  simp at hn
  simp [hn,hε.le]

instance Sequence.inst_pow: Pow Sequence ℕ where
  pow a k := {
    m := a.m
    seq n := if n ≥ a.m then a n ^ k else 0
    vanish := by grind
  }

@[simp]
lemma Sequence.pow_eval {a:Sequence} {k: ℕ} {n: ℤ} (hn : n ≥ a.m): (a ^ k) n = a n ^ k := by
  rw [HPow.hPow, instHPow, Pow.pow, inst_pow]
  grind

@[simp]
lemma Sequence.pow_one (a:Sequence) : a^1 = a := by
  ext n; rfl; simp only [HPow.hPow, Pow.pow]; split_ifs with h; simp; simp [a.vanish n (by grind)]

lemma Sequence.pow_succ (a:Sequence) (k:ℕ): a^(k+1) = a^k * a := by
  ext x
  . symm; exact Int.min_self a.m
  . simp only [mul_eval]
    by_cases h: x ≥ a.m
    · simp [pow_eval h]
      rfl
    · rw [a.vanish x (by grind), mul_zero]
      exact vanish _ _ (by simp at h; exact h)

/-- Corollary 6.5.1 -/
theorem Sequence.lim_of_power_decay {k:ℕ} :
    ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)^(1/(k+1:ℝ))):Sequence).TendsTo 0 := by
  -- This proof is written to follow the structure of the original text.
  set a := ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)^(1/(k+1:ℝ))):Sequence)
  have ha : a.BddBelow := by use 0; intro n _; simp [a]; positivity
  have ha' : a.IsAntitone := by
    intro n hn; observe hn' : 0 ≤ n+1; simp [a,hn,hn']
    rw [inv_le_inv₀, Real.rpow_le_rpow_iff] <;> try positivity
    simp
  apply convergent_of_antitone ha at ha'
  have hpow (n:ℕ): (a^(n+1)).Convergent ∧ lim (a^(n+1)) = (lim a)^(n+1) := by
    induction' n with n ih
    . simp [ha', -dite_pow]
    rw [pow_succ]; convert lim_mul ih.1 ha' using 1; rw [ih.2]; grind
  have hlim : (lim a)^(k+1) = 0 := by
    rw [←(hpow k).2]; convert lim_harmonic.2; ext; rfl
    simp only [HPow.hPow, Pow.pow, a]; split_ifs with h
    · simp
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
      convert Real.rpow_one _; field_simp; push_cast; ring
    · simp
  simp [lim_eq, ha', eq_zero_of_pow_eq_zero hlim]

/-- Lemma 6.5.2 (ratio of absolute value less than one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric {x:ℝ} (hx: |x| < 1) : ((fun (n:ℕ) ↦ x^n):Sequence).TendsTo 0 := by
  intro ε hε
  by_cases h0:x=0
  . rw [h0]
    use 1
    simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    simp at hn
    simp [hn]
    rw [zero_pow (by omega)]
    exact hε.le
  set y:=1/x
  have hy:|y| >1:=by simp [y]; field_simp; exact hx
  have hy1:|y| -1>0:=by simp [hy]
  rw [show x=1/y by simp [y]]
  --1/y^n<ε y^n>n*(y-1)>1/ε
  have hyn:∀y>(1:ℝ),∀n:ℕ,y^n≥1+n*(y-1):=by
    intro y hy n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [_root_.pow_succ]
      simp
      rw [add_mul,one_mul,←add_assoc,show y^n*y=y^n+y^n*(y-1) by ring]
      gcongr
      have:1≤y^n:=by
        rw [show (1:ℝ)=1^n by simp]
        gcongr
      nlinarith
  choose n hn using exists_nat_gt (1/(ε*(|y| -1)))
  use n
  simp
  intro m hm
  simp at hm
  lift m to ℕ using by omega
  simp at hm
  simp [hm]
  field_simp at hn ⊢
  apply le_trans hn.le _
  rw [mul_assoc]
  gcongr
  have:=hyn |y| hy m
  apply le_trans _ this
  have:(n:ℝ)≤m:=mod_cast hm
  nlinarith

/-- Lemma 6.5.2 (ratio one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric' {x:ℝ} (hx: x = 1) : ((fun (n:ℕ) ↦ x^n):Sequence).TendsTo 1 := by
  rw [hx]
  simp
  exact lim_of_const 1

/-- Lemma 6.5.2 (ratio minus one or of absolute value greater than one) / Exercise 6.5.2 -/
theorem Sequence.lim_of_geometric'' {x:ℝ} (hx: x = -1 ∨ |x| > 1) :
    ((fun (n:ℕ) ↦ x^n):Sequence).Divergent := by
  rcases hx with hx|hx
  . rw [hx]
    exact example_6_1_13_divergent
  intro h
  choose X hX using h
  have:=hX 1 (by simp)
  choose N hN hX using this
  simp at hN
  lift N to ℕ using hN
  choose n hn using exists_nat_gt (|X|/(|x| -1))
  let m:=max n N
  have hm:N≤m:=by simp [m]
  have h:=hX m (by simp [hm])
  simp [hm,dist] at h
  have:=abs_sub_abs_le_abs_sub (x^m) X
  have:=le_trans this h
  rw [←pow_abs] at this
  have:|x|^m>|X|+1:=by
    have:=one_add_mul_sub_le_pow (a:=|x|) (by linarith) n
    have:=le_trans this (show |x|^n≤|x|^m by
      gcongr
      . exact hx.le
      simp [m]
    )
    apply lt_of_lt_of_le _ this
    have:|x| -1>0:=by simp [hx]
    field_simp at hn
    linarith
  linarith

/-- Lemma 6.5.3 / Exercise 6.5.3 -/
theorem Sequence.lim_of_roots {x:ℝ} (hx: x > 0) :
    ((fun (n:ℕ) ↦ x^(1/(n+1:ℝ))):Sequence).TendsTo 1 := by
  rcases lt_trichotomy x 1 with h|h|h
  . intro ε hε
    by_cases h1:ε≥1
    . use 0
      simp
      intro n hn
      simp at hn
      lift n to ℕ using hn
      simp [dist]
      have:x^(n+1:ℝ)⁻¹≥0:=Real.rpow_nonneg hx.le _
      have:x^(n+1:ℝ)⁻¹≤1^(n+1:ℝ)⁻¹:=by
        gcongr
      simp at this
      grind
    simp at h1
    have:1-ε>0:=by simp [h1]
    let y:=1/(1-ε)
    have hy:y>1:=by simp [y]; field_simp; simp [hε]
    have:y-1>0:=by simp [hy]
    choose n hn using exists_nat_gt (1/(x*(y-1)))
    use n
    simp
    intro m hm
    simp at hm
    lift m to ℕ using by omega
    simp at hm
    simp [hm,dist]
    have:x^(m+1:ℝ)⁻¹≤1^(m+1:ℝ)⁻¹:=by
      gcongr
    simp at this
    rw [abs_of_nonpos (by simp [this])]
    simp
    have hyn:y^n>1/x:=by
      have:=one_add_mul_sub_le_pow (a:=y) (by linarith) n
      apply lt_of_lt_of_le _ this
      field_simp at hn ⊢
      linarith
    have:y^(n+1)>1/x:=by rw [_root_.pow_succ]; field_simp at hyn ⊢; nlinarith
    have:=lt_of_lt_of_le this (show y^(n+1)≤y^(m+1) by
      gcongr
      exact hy.le
    )
    simp [y] at this
    field_simp at this
    have:((1-ε)^(m+1))^(m+1:ℝ)⁻¹<x^(m+1:ℝ)⁻¹:=by
      gcongr
    rw [←Real.rpow_natCast (1-ε) (m+1),←Real.rpow_mul (by linarith),Nat.cast_add,Nat.cast_one,
      show (m+1:ℝ)*(m+1:ℝ)⁻¹=1 by field_simp,Real.rpow_one] at this
    linarith
  . rw [h]
    simp
    exact lim_of_const _
  -- x^(n+1)⁻¹<1+ε x<(1+ε)^n>n*ε>x
  intro ε hε
  choose n hn using exists_nat_gt (x/ε)
  use n
  simp
  intro m hm
  simp at hm
  lift m to ℕ using by omega
  simp at hm
  simp [hm,dist]
  have:x^(m+1:ℝ)⁻¹≥1^(m+1:ℝ)⁻¹:=by
    gcongr
  simp at this
  rw [abs_of_nonneg (by simp [this])]
  have:(1+ε)^n>x:=by
    have:=one_add_mul_sub_le_pow (a:=1+ε) (by linarith) n
    apply lt_of_lt_of_le _ this
    simp
    field_simp at hn ⊢
    linarith
  have:(1+ε)^(n+1)>x:=by
    rw [_root_.pow_succ]
    nlinarith
  have:=lt_of_lt_of_le this (show (1+ε)^(n+1)≤(1+ε)^(m+1) by gcongr; simp [hε.le])
  have:x^(m+1:ℝ)⁻¹<((1+ε)^(m+1))^(m+1:ℝ)⁻¹:=by gcongr
  rw [←Real.rpow_natCast _ _,Nat.cast_add,Nat.cast_one,←Real.rpow_mul (by linarith),
    show (m+1:ℝ)*(m+1:ℝ)⁻¹=1 by field_simp,Real.rpow_one] at this
  linarith

/-- Exercise 6.5.1 (i) -/
theorem Sequence.lim_of_rat_power_decay {q:ℚ} (hq: q > 0) :
    (fun (n:ℕ) ↦ 1/((n+1:ℝ)^(q:ℝ)):Sequence).TendsTo 0 := by
  set a:=(fun (n:ℕ) ↦ 1/((n+1:ℝ)^(q:ℝ)):Sequence)
  have hb:=lim_harmonic
  set b:=(fun (n:ℕ) ↦ (n+1:ℝ)⁻¹:Sequence)
  have hlb:a.BddBelow:=by
    use 0
    intro n hn
    simp [a] at hn
    lift n to ℕ using hn
    simp [a]
    exact Real.rpow_nonneg (show 0≤(n+1:ℝ) by linarith) _
  have hanti:a.IsAntitone:=by
    intro n hn
    simp [a] at hn
    lift n to ℕ using hn
    simp [a,show 0≤(n+1:ℤ) by omega]
    field_simp
    gcongr
    simp
  have ha:=convergent_of_antitone hlb hanti
  have hpowa (n:ℕ): (a^(n+1)).Convergent ∧ lim (a^(n+1)) = (lim a)^(n+1) := by
    induction n with
    | zero=>
      simp
      exact ha
    | succ n ih=>
      rw [pow_succ]
      convert lim_mul ih.1 ha
      rw [ih.2]
      ring
  have hpowb (n:ℕ): (b^(n+1)).Convergent ∧ lim (b^(n+1)) = (lim b)^(n+1) := by
    induction n with
    | zero=>
      simp
      exact hb.1
    | succ n ih=>
      rw [pow_succ]
      convert lim_mul ih.1 hb.1
      rw [ih.2]
      ring
  have hqd:=q.den_pos
  have h:(lim a)^q.den=0:=by
    let p:=q.den-1
    have hp:p+1=q.den:=by simp [p]; omega
    have:=hpowa p
    rw [hp] at this
    rw [←this.2]
    have:a^q.den=b^q.num.toNat:=by
      simp [a,b]
      ext n
      . rfl
      by_cases hn:n≥0
      . lift n to ℕ using hn
        simp
        rw [←Real.rpow_natCast _ q.num.toNat]
        have:(q.num.toNat:ℤ)=q.num:=by
          simp [hq.le]
        have:(q.num.toNat:ℝ)=q.num:=mod_cast this
        rw [this]
        have:q.num=q*q.den:=by
          have:=Rat.num_div_den q
          field_simp at this ⊢
          exact this
        have:(q.num:ℝ)=q*q.den:=mod_cast this
        rw [this,←Real.rpow_natCast _ q.den,Real.rpow_mul (by linarith)]
      simp at hn
      rw [vanish,vanish]
      . change n<0
        exact hn
      change n<0
      exact hn
    rw [this]
    let p:=q.num.toNat-1
    have:q.num.toNat>0:=by simp [hq]
    have hp:p+1=q.num.toNat:=by simp [p]; omega
    have:=hpowb p
    rw [hp] at this
    rw [this.2,hb.2]
    simp [hq]
  have:=pow_eq_zero_iff (n:=q.den) (by omega) |>.mp h
  rw [lim_eq]
  exact ⟨ha,this⟩

/-- Exercise 6.5.1 (ii) -/
theorem Sequence.lim_of_rat_power_growth {q:ℚ} (hq: q > 0) :
    (fun (n:ℕ) ↦ ((n+1:ℝ)^(q:ℝ)):Sequence).Divergent := by
  intro ha
  set a:=(fun (n:ℕ) ↦ ((n+1:ℝ)^(q:ℝ)):Sequence)
  have hb (n:ℕ): (a^(n+1)).Convergent ∧ lim (a^(n+1)) = (lim a)^(n+1) := by
    induction n with
    | zero=>
      simp
      exact ha
    | succ n ih=>
      rw [pow_succ]
      convert lim_mul ih.1 ha
      rw [ih.2]
      ring
  have hqd:=q.den_pos
  let p:=q.den-1
  have hp:p+1=q.den:=by simp [p]; omega
  specialize hb p
  rw [hp] at hb
  set b:=(fun (n:ℕ) ↦ ((n+1:ℝ)^(q.num:ℝ)):Sequence)
  have:a^q.den=b:=by
    simp [a,b]
    ext n
    . rfl
    by_cases hn:n≥0
    . lift n to ℕ using hn
      simp
      have:q.num=q*q.den:=by
        have:=Rat.num_div_den q
        field_simp at this ⊢
        exact this
      have:(q.num:ℝ)=q*q.den:=mod_cast this
      rw [←Real.rpow_intCast,this,←Real.rpow_natCast _ q.den,Real.rpow_mul (by linarith)]
    simp at hn
    rw [vanish,vanish]
    . change n<0
      exact hn
    change n<0
    exact hn
  rw [this] at hb
  choose X hX using hb.1
  specialize hX 1 (by simp)
  choose N hN hX using hX
  simp [b] at hN
  lift N to ℕ using hN
  choose n hn using exists_nat_gt |X|
  let m:=max N n
  have hNm:N≤m:=by simp [m]
  specialize hX m (by simp [b,hNm])
  simp [b,hNm,dist] at hX
  have:=abs_sub_abs_le_abs_sub ((m+1:ℝ)^q.num) X
  have:=le_trans this hX
  rw [abs_zpow] at this
  simp at this
  rw [abs_of_nonneg (by linarith)] at this
  have:=le_trans (show (m+1:ℝ)^(1:ℤ)≤(m+1:ℝ)^q.num by
    gcongr
    . linarith
    have:q.num>0:=by simp [hq]
    omega
  ) this
  simp at this
  have:|X|<m:=by
    simp [m,hn]
  linarith

end Chapter6
