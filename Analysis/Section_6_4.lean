import Mathlib.Tactic
import Analysis.Section_6_3

/-!
# Analysis I, Section 6.4: Limsup, liminf, and limit points

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Lim sup and lim inf of sequences
- Limit points of sequences
- Comparison and squeeze tests
- Completeness of the reals

-/

abbrev Real.Adherent (ε:ℝ) (a:Chapter6.Sequence) (x:ℝ) := ∃ n ≥ a.m, ε.Close (a n) x

abbrev Real.ContinuallyAdherent (ε:ℝ) (a:Chapter6.Sequence) (x:ℝ) :=
  ∀ N ≥ a.m, ε.Adherent (a.from N) x

namespace Chapter6

open EReal

abbrev Sequence.LimitPoint (a:Sequence) (x:ℝ) : Prop :=
  ∀ ε > (0:ℝ), ε.ContinuallyAdherent a x

theorem Sequence.limit_point_def (a:Sequence) (x:ℝ) :
  a.LimitPoint x ↔ ∀ ε > 0, ∀ N ≥ a.m, ∃ n ≥ N, |a n - x| ≤ ε := by
    unfold LimitPoint Real.ContinuallyAdherent Real.Adherent
    constructor
    . intro h ε hε N hN
      have:=h ε hε N hN
      choose n hn using this
      simp at hn
      use n
      simp [hn]
      simp [hn.1] at hn
      exact hn
    intro h ε hε N hN
    have:=h ε hε N hN
    choose n hn using this
    use n
    have:a.m≤n:=by linarith
    simp [hn,this]
    exact hn.2

noncomputable abbrev Example_6_4_3 : Sequence := (fun (n:ℕ) ↦ 1 - (10:ℝ)^(-(n:ℤ)-1))

/-- Example 6.4.3 (a) -/
example : (0.1:ℝ).Adherent Example_6_4_3 0.8 := by
  use 0
  simp [dist]
  norm_num

/-- Example 6.4.3 (b) -/
example : ¬ (0.1:ℝ).ContinuallyAdherent Example_6_4_3 0.8 := by
  intro h
  have:=h 1 (by simp)
  choose n hn using this
  simp at hn
  have h1:=hn.1
  have:0≤n:=by linarith
  simp [h1,this,dist] at hn
  rw [abs_le] at hn
  have:(10:ℝ)^(-n-1)≥0.1:=by linarith
  rw [show (0.1:ℝ)=10^(-1:ℤ) by norm_num] at this
  have:=not_lt_of_ge this
  apply this
  gcongr <;> grind

/-- Example 6.4.3 (c) -/
example : (0.1:ℝ).ContinuallyAdherent Example_6_4_3 1 := by
  intro n hn
  simp at hn
  use n
  simp [hn]
  rw [show (0.1:ℝ)=10^(-1:ℤ) by norm_num]
  gcongr <;> grind

lemma pow_ge_exp (n:ℕ):(10:ℝ)^n≥n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    simp
    have:(n:ℝ)+1≤10^n+1:=by linarith
    have:(10:ℝ)^n+1≤10^n*10:=by
      have:10^n≥1:=by grind
      have:(10:ℝ)^n≥1:=mod_cast this
      linarith
    linarith

lemma pow_mul_eps {ε:Real} (hε:ε>0) {n:ℕ} (hn:n>(1/ε)):1≤10^(n:ℤ)*ε:=by
  simp
  have:=pow_ge_exp n
  have:=le_trans hn.le this
  have:1≤1/ε*ε:=by field_simp; simp
  nlinarith

/-- Example 6.4.3 (d) -/
example : Example_6_4_3.LimitPoint 1 := by
  intro ε hε N hN
  simp at hN
  choose n hn using exists_nat_gt (1/ε)
  use max n N
  simp [hN]
  rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
  field_simp
  have:=pow_mul_eps hε hn
  have:(10:ℝ)^(n:ℤ)≤10^((max (n:ℤ) N)+1):=by
    gcongr <;> grind
  nlinarith

noncomputable abbrev Example_6_4_4 : Sequence :=
  (fun (n:ℕ) ↦ (-1:ℝ)^n * (1 + (10:ℝ)^(-(n:ℤ)-1)))

/-- Example 6.4.4 (a) -/
example : (0.1:ℝ).Adherent Example_6_4_4 1 := by
  use 0
  simp
  norm_num

/-- Example 6.4.4 (b) -/
example : (0.1:ℝ).ContinuallyAdherent Example_6_4_4 1 := by
  intro N hN
  simp at hN
  lift N to ℕ using hN
  by_cases h:Even N
  . use N
    simp [h]
    rw [show (0.1:ℝ)=10^(-1:ℤ) by norm_num]
    gcongr <;> grind
  use N+1
  simp at h
  simp [show 0≤(N:ℤ)+1 by linarith,h]
  rw [show (0.1:ℝ)=10^(-1:ℤ) by norm_num]
  gcongr <;> grind

/-- Example 6.4.4 (c) -/
example : Example_6_4_4.LimitPoint 1 := by
  intro ε hε N hN
  simp at hN
  lift N to ℕ using hN
  choose n hn using exists_nat_gt (1/ε)
  let x:=max n N
  have:x≥N:=by simp [x]
  by_cases hx:Even x
  . use x
    simp [this,hx]
    rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
    field_simp
    have:=pow_mul_eps hε hn
    have:(10:ℝ)^(n:ℤ)≤10^(x+1:ℤ):=by
      gcongr <;> grind
    nlinarith
  simp at hx
  use (x+1)
  have:x+1≥(N:ℤ):=by linarith
  simp [this,show 0≤(x:ℤ)+1 by linarith,hx]
  ring_nf
  rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
  field_simp
  have:=pow_mul_eps hε hn
  have:(10:ℝ)^(n:ℤ)≤10^(2+x:ℤ):=by
    gcongr <;> grind
  nlinarith

/-- Example 6.4.4 (d) -/
example : Example_6_4_4.LimitPoint (-1) := by
  intro ε hε N hN
  simp at hN
  lift N to ℕ using hN
  choose n hn using exists_nat_gt (1/ε)
  let x:=max n N
  have:x≥N:=by simp [x]
  by_cases hx:Odd x
  . use x
    simp [this,hx]
    rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
    field_simp
    have:=pow_mul_eps hε hn
    have:(10:ℝ)^(n:ℤ)≤10^(x+1:ℤ):=by
      gcongr <;> grind
    nlinarith
  simp at hx
  use (x+1)
  have:x+1≥(N:ℤ):=by linarith
  simp [this,show 0≤(x:ℤ)+1 by linarith,hx]
  ring_nf
  rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
  field_simp
  have:=pow_mul_eps hε hn
  have:(10:ℝ)^(n:ℤ)≤10^(2+x:ℤ):=by
    gcongr <;> grind
  nlinarith

/-- Example 6.4.4 (e) -/
example : ¬ Example_6_4_4.LimitPoint 0 := by
  intro h
  have:=h 0.1 (by linarith) 0 (by simp)
  choose n hn using this
  simp at hn
  have h1:=hn.1
  simp [h1] at hn
  have:=zpow_pos (show (0:ℝ)<10 by linarith) (-(n:ℤ)-1)
  rw [abs_of_nonneg (by linarith)] at hn
  linarith

/-- Proposition 6.4.5 (a) / Exercise 6.4.1 -/
theorem Sequence.limit_point_of_limit {a:Sequence} {x:ℝ} (h: a.TendsTo x) : a.LimitPoint x := by
  intro ε hε N hN
  have h:=h ε hε
  choose M hM using h
  use max N M
  simp [hN]
  have:=hM.2 (max N M) (by simp [hM])
  simp [hM] at this
  exact this

/-- Proposition 6.4.5 (b) / Exercise 6.4.1 -/
theorem Sequence.limit_point_of_limit_unique {a:Sequence} {x y:ℝ} (hx: a.TendsTo x) (hy: a.LimitPoint y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  . let ε:=(y-x)/3
    have hε:0<ε:=by simp [ε,h]
    have hy:=hy ε hε
    have hx:=hx ε hε
    choose N hN using hx
    have hy:=hy N hN.1
    choose n hn using hy
    have hN:=hN.2 n hn.1
    simp [hn.1,dist] at hN
    simp [hn.1,dist] at hn
    have:a.seq n≤x+(y-x)/3:=by grind
    have:a.seq n≥y-(y-x)/3:=by grind
    linarith
  . exact h
  . let ε:=(x-y)/3
    have hε:0<ε:=by simp [ε,h]
    have hy:=hy ε hε
    have hx:=hx ε hε
    choose N hN using hx
    have hy:=hy N hN.1
    choose n hn using hy
    have hN:=hN.2 n hn.1
    simp [hn.1,dist] at hN
    simp [hn.1,dist] at hn
    have:a.seq n≤y+(y-x)/3:=by grind
    have:a.seq n≥x-(y-x)/3:=by grind
    linarith

/--
  A technical issue uncovered by the formalization: the upper and lower sequences of a real
  sequence take values in the extended reals rather than the reals, so the definitions need to be
  adjusted accordingly.
-/
noncomputable abbrev Sequence.upperseq (a:Sequence) : ℤ → EReal := fun N ↦ (a.from N).sup

noncomputable abbrev Sequence.limsup (a:Sequence) : EReal :=
  sInf { x | ∃ N ≥ a.m, x = a.upperseq N }

noncomputable abbrev Sequence.lowerseq (a:Sequence) : ℤ → EReal := fun N ↦ (a.from N).inf

noncomputable abbrev Sequence.liminf (a:Sequence) : EReal :=
  sSup { x | ∃ N ≥ a.m, x = a.lowerseq N }

noncomputable abbrev Example_6_4_7 : Sequence := (fun (n:ℕ) ↦ (-1:ℝ)^n * (1 + (10:ℝ)^(-(n:ℤ)-1)))

lemma example_6_4_7_upperseq (n:ℕ) :
    Example_6_4_7.upperseq n = if Even n then 1 + (10:ℝ)^(-(n:ℤ)-1) else 1 + (10:ℝ)^(-(n:ℤ)-2) := by
  by_cases hn:Even n
  . simp [hn,Sequence.upperseq]
    set a:=Example_6_4_7.from n
    simp [Sequence.sup]
    apply isLUB_iff_sSup_eq.mp
    constructor
    . intro x hx
      simp at hx
      choose m hm using hx
      rw [hm.2]
      have hm:=hm.1
      simp [a] at hm
      have:0≤m:=by linarith
      lift m to ℕ using this
      simp [a,hm]
      by_cases h:Even m
      . simp [h]
        have:1+((10:ℝ)^(-m-1:ℤ))≤1+(10^(-n-1:ℤ)):=by
          rw [add_le_add_iff_left]
          gcongr
          linarith
        exact_mod_cast this
      simp at h
      simp [h]
      have:-(1+((10:ℝ)^(-m-1:ℤ)))≤1+(10^(-n-1:ℤ)):=by
        have:=zpow_pos (show (0:ℝ)<10 by linarith) (-m-1)
        have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-1)
        linarith
      exact_mod_cast this
    intro x hx
    have:=hx (a:=1+(10^(-n-1:ℤ):ℝ)) (by
      simp
      use n
      simp [a,hn]
    )
    exact this
  simp [hn,Sequence.upperseq]
  simp at hn
  set a:=Example_6_4_7.from n
  simp [Sequence.sup]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro x hx
    simp at hx
    choose m hm using hx
    rw [hm.2]
    have hm:=hm.1
    simp [a] at hm
    have:0≤m:=by linarith
    lift m to ℕ using this
    simp [a,hm]
    by_cases h:Even m
    . simp [h]
      have:m≥n+1:=by grind
      have:(m:ℤ)≥n+1:=mod_cast this
      have:(m:ℤ)+1≥n+2:=by linarith
      have:1+((10:ℝ)^(-m-1:ℤ))≤1+(10^(-n-2:ℤ)):=by
        rw [add_le_add_iff_left,sub_eq_add_neg,←Int.neg_add,sub_eq_add_neg,←Int.neg_add,
          zpow_neg,zpow_neg]
        field_simp
        gcongr
        linarith
      exact_mod_cast this
    simp at h
    simp [h]
    have:-(1+((10:ℝ)^(-m-1:ℤ)))≤1+(10^(-n-2:ℤ)):=by
      have:=zpow_pos (show (0:ℝ)<10 by linarith) (-m-1)
      have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-2)
      linarith
    exact_mod_cast this
  intro x hx
  have:=hx (a:=1+(10^(-n-2:ℤ):ℝ)) (by
    simp
    use n+1
    simp [a,hn,show 0≤(n:ℤ)+1 by linarith]
    ring_nf
  )
  exact this

example : Example_6_4_7.limsup = 1 := by
  simp [Sequence.limsup]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro x hx
    simp at hx
    choose N hN using hx
    lift N to ℕ using hN.1
    simp [example_6_4_7_upperseq] at hN
    by_cases h:Even N
    . simp [h] at hN
      rw [hN]
      have:(1:ℝ)≤1+(10^(-N-1:ℤ)):=by
        have:=zpow_pos (show (0:ℝ)<10 by simp) (-N-1)
        linarith
      exact_mod_cast this
    simp [h] at hN
    rw [hN]
    have:(1:ℝ)≤1+(10^(-N-2:ℤ)):=by
      have:=zpow_pos (show (0:ℝ)<10 by simp) (-N-2)
      linarith
    exact_mod_cast this
  intro x hx
  by_contra h1
  simp at h1
  --10^(n)>1/(x-1)
  cases x with
  | bot=>
    simp at h1
  | coe x=>
    have hx1:x-1>0:=by simp; exact_mod_cast h1
    choose n hn using exists_nat_gt (1/(x-1))
    by_cases h:Even n
    . have hx:=hx (a:=(1+10^(-n-1:ℤ):ℝ)) (by
        simp
        use n
        simp [example_6_4_7_upperseq,h]
      )
      have:x≤1+10^(-n-1:ℤ):=mod_cast hx
      have:10^(-n-1:ℤ)≥x-1:=by linarith
      rw [sub_eq_add_neg,←Int.neg_add,zpow_neg] at this
      field_simp at this
      have:=pow_mul_eps (ε:=(x-1)) hx1 hn
      have:(10:ℝ)^(n+1:ℤ)>10^(n:ℤ):=by
        gcongr <;> grind
      nlinarith
    . have hx:=hx (a:=(1+10^(-n-2:ℤ):ℝ)) (by
        simp
        use n
        simp [example_6_4_7_upperseq,h]
      )
      have:x≤1+10^(-n-2:ℤ):=mod_cast hx
      have:10^(-n-2:ℤ)≥x-1:=by linarith
      rw [sub_eq_add_neg,←Int.neg_add,zpow_neg] at this
      field_simp at this
      have:=pow_mul_eps (ε:=(x-1)) hx1 hn
      have:(10:ℝ)^(n+2:ℤ)>10^(n:ℤ):=by
        gcongr <;> grind
      nlinarith
  | top=>
    have:=hx (a:=(1+10^(-1:ℤ):ℝ)) (by
      simp
      use (0:ℕ)
      simp only [example_6_4_7_upperseq]
      simp
    )
    have:=top_le_iff.mp this
    exact real_neq_infty _ this

lemma example_6_4_7_lowerseq (n:ℕ) :
    Example_6_4_7.lowerseq n
    = if Even n then -(1 + (10:ℝ)^(-(n:ℤ)-2)) else -(1 + (10:ℝ)^(-(n:ℤ)-1)) := by
  by_cases hn:Even n
  . simp [hn,Sequence.lowerseq]
    set a:=Example_6_4_7.from n
    simp [Sequence.inf]
    apply isGLB_iff_sInf_eq.mp
    constructor
    . intro x hx
      simp at hx
      choose m hm using hx
      rw [hm.2]
      have hm:=hm.1
      simp [a] at hm
      have:0≤m:=by linarith
      lift m to ℕ using this
      simp [a,hm]
      by_cases h:Even m
      . simp [h]
        have:1+((10:ℝ)^(-m-1:ℤ))≥-(10^(-n-2:ℤ))+(-1:ℝ):=by
          have:=zpow_pos (show (0:ℝ)<10 by linarith) (-m-1)
          have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-2)
          linarith
        change _≥_
        rw [show (-1:EReal)=(-1:ℝ) by simp]
        exact_mod_cast this
      simp at h
      simp [h]
      have:-(1+((10:ℝ)^(-m-1:ℤ)))≥-(10^(-n-2:ℤ))+(-1):=by
        simp
        grind
      change _≥_
      rw [show (-1:EReal)=(-1:ℝ) by simp]
      exact_mod_cast this
    intro x hx
    have:=hx (a:=-(10^(-n-2:ℤ):ℝ)+(-1)) (by
      simp
      use n+1
      simp [a,hn,show 0≤(n+1:ℤ) by linarith]
      ring_nf
    )
    exact this
  simp [hn,Sequence.lowerseq]
  simp at hn
  set a:=Example_6_4_7.from n
  simp [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro x hx
    simp at hx
    choose m hm using hx
    rw [hm.2]
    have hm:=hm.1
    simp [a] at hm
    have:0≤m:=by linarith
    lift m to ℕ using this
    simp [a,hm]
    by_cases h:Even m
    . simp [h]
      have:m≥n+1:=by grind
      have:(m:ℤ)≥n+1:=mod_cast this
      have:(m:ℤ)+1≥n+2:=by linarith
      have:1+((10:ℝ)^(-m-1:ℤ))≥-(10^(-n-1:ℤ))+(-1):=by
        simp
        have:=zpow_pos (show (0:ℝ)<10 by linarith) (-m-1)
        have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-1)
        linarith
      change _≥_
      rw [show (-1:EReal)=(-1:ℝ) by simp]
      exact_mod_cast this
    simp at h
    simp [h]
    have:-(1+((10:ℝ)^(-m-1:ℤ)))≥-(10^(-n-1:ℤ))+(-1):=by
      simp [hm]
    change _≥_
    rw [show (-1:EReal)=(-1:ℝ) by simp]
    exact_mod_cast this
  intro x hx
  have:=hx (a:=-(10^(-n-1:ℤ):ℝ)+(-1)) (by
    simp
    use n
    simp [a,hn]
  )
  exact this

example : Example_6_4_7.liminf = -1 := by
  simp [Sequence.liminf]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro x hx
    simp at hx
    choose N hN using hx
    lift N to ℕ using hN.1
    simp [example_6_4_7_lowerseq] at hN
    by_cases h:Even N
    . simp [h] at hN
      rw [hN]
      have:-(10^(-N-2:ℤ))+(-1:ℝ)≤-1:=by
        have:=zpow_pos (show (0:ℝ)<10 by simp) (-N-2)
        linarith
      rw [show (-1:EReal)=(-1:ℝ) by simp]
      exact_mod_cast this
    simp [h] at hN
    rw [hN]
    have:-(10^(-N-1:ℤ))+(-1:ℝ)≤-1:=by
      have:=zpow_pos (show (0:ℝ)<10 by simp) (-N-1)
      linarith
    rw [show (-1:EReal)=(-1:ℝ) by simp]
    exact_mod_cast this
  intro x hx
  by_contra h1
  simp at h1
  --10^(n)>1/(x-1)
  cases x with
  | bot=>
    have:=hx (a:=-(10^(-2:ℤ):ℝ)+(-1)) (by
      simp
      use (0:ℕ)
      simp only [example_6_4_7_lowerseq]
      simp
    )
    have:=le_bot_iff.mp this
    exact real_neq_neg_infty _ this
  | coe x=>
    rw [show (-1:EReal)=(-1:ℝ) by simp] at h1
    have hx1:-1-x>0:=by simp; exact_mod_cast h1
    choose n hn using exists_nat_gt (1/(-1-x))
    by_cases h:Even n
    . have hx:=hx (a:=-(10^(-n-2:ℤ):ℝ)+((-1:ℝ):EReal)) (by
        simp
        use n
        simp [example_6_4_7_lowerseq,h]
      )
      have:-(10^(-n-2:ℤ))+(-1)≤x:=mod_cast hx
      have:10^(-n-2:ℤ)≥-1-x:=by linarith
      rw [sub_eq_add_neg,←Int.neg_add,zpow_neg] at this
      field_simp at this
      have:=pow_mul_eps (ε:=(-1-x)) hx1 hn
      have:(10:ℝ)^(n+2:ℤ)>10^(n:ℤ):=by
        gcongr <;> grind
      nlinarith
    . have hx:=hx (a:=-(10^(-n-1:ℤ):ℝ)+((-1:ℝ):EReal)) (by
        simp
        use n
        simp [example_6_4_7_lowerseq,h]
      )
      have:-10^(-n-1:ℤ)+(-1)≤x:=mod_cast hx
      have:10^(-n-1:ℤ)≥-1-x:=by linarith
      rw [sub_eq_add_neg,←Int.neg_add,zpow_neg] at this
      field_simp at this
      have:=pow_mul_eps (ε:=(-1-x)) hx1 hn
      have:(10:ℝ)^(n+1:ℤ)>10^(n:ℤ):=by
        gcongr <;> grind
      nlinarith
  | top=>
    exact not_top_lt h1

example : Example_6_4_7.sup = (1.1:ℝ) := by
  simp only [Sequence.sup]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    lift n to ℕ using hn.1
    simp at hn
    by_cases h:Even n
    . simp [h] at hn
      rw [hn]
      have:1+(10^(-n-1:ℤ))≤(1.1:ℝ):=by
        rw [show (1.1:ℝ)=1+10^(-1:ℤ) by norm_num]
        rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
        simp
        field_simp
        rw [show (n+1:ℤ)=(n+1:ℕ) by simp,zpow_natCast]
        have:(10:ℝ)^1≤10^(n+1):=by
          gcongr <;> grind
        simp at this
        exact this
      exact_mod_cast this
    simp at h
    simp [h] at hn
    rw [hn]
    have:-(1+(10^(-n-1:ℤ)))≤(1.1:ℝ):=by
      simp
      have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-1)
      linarith
    exact_mod_cast this
  intro a ha
  have:=ha (a:=(1.1:ℝ)) (by
    simp
    use 0
    simp
    norm_num
  )
  exact this

example : Example_6_4_7.inf = (-1.01:ℝ) := by
  simp only [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose n hn using ha
    lift n to ℕ using hn.1
    simp at hn
    by_cases h:Even n
    . simp [h] at hn
      rw [hn]
      have:(-1.01:ℝ)≤1+(10^(-n-1:ℤ)):=by
        have:=zpow_pos (show (0:ℝ)<10 by linarith) (-n-1)
        linarith
      exact_mod_cast this
    simp at h
    simp [h] at hn
    rw [hn]
    have:(-1.01:ℝ)≤-(1+(10^(-n-1:ℤ))):=by
      rw [show (1.01:ℝ)=1+10^(-2:ℤ) by norm_num]
      simp
      rw [sub_eq_add_neg,←Int.neg_add,zpow_neg]
      field_simp
      rw [show (n+1:ℤ)=(n+1:ℕ) by simp,zpow_natCast]
      gcongr <;> grind
    exact_mod_cast this
  intro a ha
  have:=ha (a:=(-1.01:ℝ)) (by
    simp
    use 1
    simp
    rw [show (-1:EReal)=(-1:ℝ) by simp]
    have:-1.01=-((10:ℝ)^2)⁻¹+(-1):=by norm_num
    exact_mod_cast this
  )
  exact this

noncomputable abbrev Example_6_4_8 : Sequence := (fun (n:ℕ) ↦ if Even n then (n+1:ℝ) else -(n:ℝ)-1)

lemma example_6_4_8_upperseq (n:ℕ) : Example_6_4_8.upperseq n = ⊤ := by
  simp [Sequence.upperseq,Sequence.sup]
  erw [sSup_eq_top]
  intro b hb
  cases b with
  | bot=>
    by_cases hn:Even n
    . use n+1
      constructor
      . simp
        use n
        simp [hn]
      rw [bot_lt_iff_ne_bot]
      exact real_neq_neg_infty _
    use -n-1
    constructor
    . simp
      use n
      simp [hn]
    rw [bot_lt_iff_ne_bot]
    exact real_neq_neg_infty _
  | coe b=>
    choose m hm using exists_nat_gt b
    let x:=max n m
    have hnx:n≤x:=by simp [x]
    have:(m:ℝ)≤x:=by simp [x]
    by_cases hx:Even x
    . use x+1
      constructor
      . simp
        use x
        simp [hnx,hx]
      have:b<m+1:=by linarith
      have:b<x+1:=by nlinarith
      exact_mod_cast this
    simp at hx
    use x+2
    constructor
    . simp
      use x+1
      simp [show (n:ℤ)≤x+1 by linarith,show 0≤(x+1:ℤ) by linarith,hx]
      have:x+2=x+1+1:=by simp
      exact_mod_cast this
    have:b<x+2:=by linarith
    have:(b:EReal)<(x+2:ℝ):=mod_cast this
    exact this
  | top=>
    exfalso
    exact not_top_lt hb

example : Example_6_4_8.limsup = ⊤ := by
  simp [Sequence.limsup]
  erw [sInf_eq_top]
  intro a ha
  simp at ha
  choose N hN using ha
  lift N to ℕ using hN.1
  simp at hN
  rw [example_6_4_8_upperseq N] at hN
  exact hN

lemma example_6_4_8_lowerseq (n:ℕ) : Example_6_4_8.lowerseq n = ⊥ := by
  simp [Sequence.lowerseq,Sequence.inf]
  erw [sInf_eq_bot]
  intro b hb
  cases b with
  | bot=>
    simp at hb
  | coe b=>
    choose m hm using exists_nat_gt (-b)
    let x:=max n m
    have hnx:n≤x:=by simp [x]
    have:(m:ℝ)≤x:=by simp [x]
    by_cases hx:Even x
    . use -1-x-1
      constructor
      . simp
        use x+1
        simp [show (n:ℤ)≤x+1 by linarith,show 0≤(x+1:ℤ) by linarith,show ¬Even (x+1) by simp; grind]
        rfl
      have:-1-m-1<b:=by linarith
      have:-1-x-1<b:=by linarith
      rw [show (-1:EReal)=(-1:ℝ) by simp]
      exact_mod_cast this
    use -x-1
    constructor
    . simp
      use x
      simp [hnx,hx]
    have:-m-1<b:=by linarith
    have:-x-1<b:=by linarith
    have:(-x-1:ℝ)<(b:EReal):=mod_cast this
    exact this
  | top=>
    by_cases hn:Even n
    . use n+1
      constructor
      . simp
        use n
        simp [hn]
      apply lt_top_iff_ne_top.mpr
      exact real_neq_infty _
    use -n-1
    constructor
    . simp
      use n
      simp [hn]
    apply lt_top_iff_ne_top.mpr
    exact real_neq_infty _

example : Example_6_4_8.liminf = ⊥ := by
  simp [Sequence.liminf]
  intro x a ha hx
  lift a to ℕ using ha
  rw [example_6_4_8_lowerseq a] at hx
  exact hx

noncomputable abbrev Example_6_4_9 : Sequence :=
  (fun (n:ℕ) ↦ if Even n then (n+1:ℝ)⁻¹ else -(n+1:ℝ)⁻¹)

lemma example_6_4_9_upperseq (n:ℕ) : Example_6_4_9.upperseq n = if Even n then (n+1:ℝ)⁻¹ else (n+2:ℝ)⁻¹ := by
  simp [Sequence.upperseq]
  set a:=(Example_6_4_9.from ↑n)
  have ha:a.m=n:=by simp [a]
  simp [Sequence.sup]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro y hy
    simp at hy
    choose m hm using hy
    rw [ha] at hm
    have h0:0≤m:=by linarith
    lift m to ℕ using h0
    simp at hm
    have hnm:=hm.1
    simp [a,hnm] at hm
    rw [hm]
    by_cases h:Even m
    . simp [h]
      by_cases h:Even n
      . simp [h]
        field_simp
        simp [hnm]
      simp [h]
      field_simp
      simp at h
      have:m≥n+1:=by grind
      have:m+1≥n+2:=by linarith
      exact_mod_cast this
    simp only [h,↓reduceIte,ge_iff_le]
    by_cases h:Even n
    . simp only [h,↓reduceIte,EReal.coe_le_coe_iff]
      field_simp
      linarith
    simp only [h,↓reduceIte,EReal.coe_le_coe_iff]
    field_simp
    linarith
  intro y hy
  by_cases h:Even n
  . simp [h]
    exact hy (by
      simp
      use n
      simp [a,h]
    )
  simp [h]
  exact hy (by
    simp
    use n+1
    simp [a,show 0≤(n+1:ℤ) by linarith,show Even (n+1) by grind]
    linarith
  )

example : Example_6_4_9.limsup = 0 := by
  simp [Sequence.limsup]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro y hy
    simp at hy
    choose N hN using hy
    lift N to ℕ using hN.1
    rw [hN.2,example_6_4_9_upperseq]
    by_cases h:Even N
    . simp [h]
      linarith
    simp [h]
    linarith
  intro y hy
  by_contra h
  simp at h
  cases y with
  | bot=>
    simp at h
  | coe y=>
    simp at h
    choose n hn using exists_nat_gt (1/y)
    by_cases h:Even n
    . have hy:=hy (a:=((n+1)⁻¹:ℝ)) (by
        simp
        use n
        simp [example_6_4_9_upperseq,h]
      )
      simp at hy
      field_simp at hy hn
      linarith
    have hy:=hy (a:=((n+2)⁻¹:ℝ)) (by
      simp
      use n
      simp [example_6_4_9_upperseq,h]
    )
    simp at hy
    field_simp at hy hn
    linarith
  | top=>
    have hy:=hy (a:=1) (by
      simp
      use (0:ℕ)
      rw [example_6_4_9_upperseq]
      simp
    )
    have:=top_le_iff.mp hy
    exact real_neq_infty _ this

lemma example_6_4_9_lowerseq (n:ℕ) : Example_6_4_9.lowerseq n = if Even n then -(n+2:ℝ)⁻¹ else -(n+1:ℝ)⁻¹ := by
  simp [Sequence.lowerseq]
  set a:=(Example_6_4_9.from ↑n)
  have ha:a.m=n:=by simp [a]
  simp [Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro y hy
    simp at hy
    choose m hm using hy
    rw [ha] at hm
    have h0:0≤m:=by linarith
    lift m to ℕ using h0
    simp at hm
    have hnm:=hm.1
    simp [a,hnm] at hm
    rw [hm]
    by_cases h:Even m
    . simp [h]
      by_cases h:Even n
      . simp [h]
        field_simp
        linarith
      simp [h]
      field_simp
      simp at h
      linarith
    simp only [h,↓reduceIte,ge_iff_le]
    by_cases h:Even n
    . simp only [h,↓reduceIte,EReal.coe_le_coe_iff]
      field_simp
      rw [neg_le,neg_neg]
      have:m≥n+1:=by grind
      have:(m:ℝ)≥n+1:=mod_cast this
      linarith
    simp only [h,↓reduceIte,EReal.coe_le_coe_iff]
    field_simp
    rw [neg_le,neg_neg]
    simp [hnm]
  intro y hy
  by_cases h:Even n
  . simp [h]
    exact hy (by
      simp
      use n+1
      simp [a,show (0:ℤ)≤n+1 by omega,show ¬Even (n+1) by grind]
      ring
    )
  simp [h]
  exact hy (by
    simp
    use n
    simp [a,h]
  )

example : Example_6_4_9.liminf = 0 := by
  simp [Sequence.liminf]
  apply isLUB_iff_sSup_eq.mp
  constructor
  . intro y hy
    simp at hy
    choose N hN using hy
    lift N to ℕ using hN.1
    rw [hN.2,example_6_4_9_lowerseq]
    by_cases h:Even N
    . simp [h]
      linarith
    simp [h]
    linarith
  intro y hy
  by_contra h
  simp at h
  cases y with
  | top=>
    exact not_top_lt h
  | coe y=>
    simp at h
    set z:=-y
    have hz:z>0:=by simp [z,h]
    choose n hn using exists_nat_gt (1/z)
    by_cases h:Even n
    . have hy:=hy (a:=(-(n+2:ℝ)⁻¹:ℝ)) (by
        simp
        use n
        simp [example_6_4_9_lowerseq,h]
      )
      rw [EReal.coe_le_coe_iff] at hy
      field_simp at hy hn
      linarith
    have hy:=hy (a:=(-(n+1:ℝ)⁻¹:ℝ)) (by
      simp
      use n
      simp [example_6_4_9_lowerseq,h]
    )
    rw [EReal.coe_le_coe_iff] at hy
    field_simp at hy hn
    linarith
  | bot=>
    have hy:=hy (a:=(-2⁻¹:ℝ)) (by
      simp
      use (0:ℕ)
      rw [example_6_4_9_lowerseq]
      simp
    )
    have:=le_bot_iff.mp hy
    exact real_neq_neg_infty _ this

noncomputable abbrev Example_6_4_10 : Sequence := (fun (n:ℕ) ↦ (n+1:ℝ))

lemma example_6_4_10_upperseq (n:ℕ) : Example_6_4_10.upperseq n = ⊤ := by
  simp [Sequence.upperseq,Sequence.sup]
  erw [sSup_eq_top]
  intro b hb
  cases b with
  | top=>
    exact not_top_lt hb |>.elim
  | bot=>
    use n+1
    constructor
    . simp
      use n
      simp
    apply bot_lt_iff_ne_bot.mpr
    exact real_neq_neg_infty _
  | coe b=>
    choose m hm using exists_nat_gt b
    set x:=max n m
    use x+1
    constructor
    . simp
      use x
      simp [show n≤x by simp [x]]
    rw [show (x+1:EReal)=(x+1:ℝ) by simp,EReal.coe_lt_coe_iff]
    have:(x:ℝ)≥m:=by simp [x]
    linarith

example : Example_6_4_10.limsup = ⊤ := by
  simp [Sequence.limsup]
  erw [sInf_eq_top]
  intro a ha
  choose N hN using ha
  lift N to ℕ using hN.1
  simp [example_6_4_10_upperseq] at hN
  exact hN

lemma example_6_4_10_lowerseq (n:ℕ) : Example_6_4_10.lowerseq n = n+1 := by
  simp [Sequence.lowerseq,Sequence.inf]
  apply isGLB_iff_sInf_eq.mp
  constructor
  . intro a ha
    simp at ha
    choose m hm using ha
    have hnm:=hm.1
    have:0≤m:=by omega
    lift m to ℕ using this
    simp at hnm
    simp [hnm] at hm
    rw [hm,show (n+1:EReal)=(n+1:ℝ) by simp,show (m+1:EReal)=(m+1:ℝ) by simp,EReal.coe_le_coe_iff]
    simp [hnm]
  intro a ha
  exact ha (by
    simp
    use n
    simp
  )

example : Example_6_4_10.liminf = ⊤ := by
  simp [Sequence.liminf]
  erw [sSup_eq_top]
  intro b hb
  cases b with
  | top=>
    exact not_top_lt hb |>.elim
  | bot=>
    use 1
    constructor
    . simp
      use (0:ℕ)
      simp only [example_6_4_10_lowerseq]
      simp
    apply bot_lt_iff_ne_bot.mpr
    exact real_neq_neg_infty _
  | coe b=>
    choose n hn using exists_nat_gt b
    use n+1
    constructor
    . simp
      use n
      simp [example_6_4_10_lowerseq]
    rw [show (n+1:EReal)=(n+1:ℝ) by simp,EReal.coe_lt_coe_iff]
    linarith

/-- Proposition 6.4.12(a) -/
theorem Sequence.gt_limsup_bounds {a:Sequence} {x:EReal} (h: x > a.limsup) :
    ∃ N ≥ a.m, ∀ n ≥ N, a n < x := by
  -- This proof is written to follow the structure of the original text.
  simp only [limsup, sInf_lt_iff] at h
  obtain ⟨y, hy, ha⟩ := h
  obtain ⟨N, hN, hNy⟩ := hy
  rw [hNy] at ha; use N
  simp [hN, upperseq] at ha ⊢; intro n _
  have hn' : n ≥ (a.from N).m := by grind
  convert lt_of_le_of_lt ((a.from N).le_sup hn') ha using 1
  grind

/-- Proposition 6.4.12(a') -/
theorem Sequence.lt_liminf_bounds {a:Sequence} {y:EReal} (h: y < a.liminf) :
    ∃ N ≥ a.m, ∀ n ≥ N, a n > y := by
  simp [liminf,lt_sSup_iff] at h
  choose N hN ha using h
  use N
  simp [hN]
  intro n hn
  simp [lowerseq] at ha
  set b:=a.from N
  have:=ge_inf (a:=b) (n:=n) (by
    simp [b,hn]
    omega
  )
  simp [b,hn,show a.m≤n by omega] at this
  exact lt_of_lt_of_le ha this

/-- Proposition 6.4.12(b) -/
theorem Sequence.lt_limsup_bounds {a:Sequence} {x:EReal} (h: x < a.limsup) {N:ℤ} (hN: N ≥ a.m) :
    ∃ n ≥ N, a n > x := by
  -- This proof is written to follow the structure of the original text.
  have hx : x < a.upperseq N := by apply lt_of_lt_of_le h (sInf_le _); simp; use N
  choose n hn hxn _ using exists_between_lt_sup hx
  grind

/-- Proposition 6.4.12(b') -/
theorem Sequence.gt_liminf_bounds {a:Sequence} {x:EReal} (h: x > a.liminf) {N:ℤ} (hN: N ≥ a.m) :
    ∃ n ≥ N, a n < x := by
  have hx:x>a.lowerseq N:=by apply lt_of_le_of_lt (le_sSup _) h; simp; use N
  choose n hn hxn using exists_between_gt_inf hx
  grind

/-- Proposition 6.4.12(c) / Exercise 6.4.3 -/
theorem Sequence.inf_le_liminf (a:Sequence) : a.inf ≤ a.liminf := by
  rw [le_sSup_iff]
  intro b hb
  simp [lowerseq] at hb
  exact hb (by
    simp
    use a.m
    simp
    congr
    ext n
    . simp
    simp
    intro h
    exact a.vanish _ h
  )

/-- Proposition 6.4.12(c') / Exercise 6.4.3 -/
theorem Sequence.liminf_le_limsup (a:Sequence) : a.liminf ≤ a.limsup := by
  rw [le_sInf_iff]
  intro b hb
  simp [upperseq] at hb
  choose N hN using hb
  rw [hN.2,sSup_le_iff]
  intro c hc
  simp [lowerseq] at hc
  choose M hM using hc
  rw [hM.2]
  by_cases h:M≤N
  . have:=le_trans (ge_inf (a:=a.from N) (n:=N) (by simp [hN])) (le_sup (a:=a.from N) (n:=N) (by simp [hN]))
    apply le_trans _ this
    simp only [inf]
    rw [le_sInf_iff]
    intro d hd
    simp at hd
    choose n hn hd using hd
    simp [hn] at hd
    rw [hd]
    rw [sInf_le_iff]
    intro e he
    exact he (by
      simp
      use n
      simp [hn,(le_trans h hn.2)]
    )
  simp at h
  have:=le_trans (ge_inf (a:=a.from M) (n:=M) (by simp [hM])) (le_sup (a:=a.from M) (n:=M) (by simp [hM]))
  apply le_trans this _
  simp only [sup]
  rw [sSup_le_iff]
  intro d hd
  simp at hd
  choose n hn hd using hd
  simp [hn] at hd
  rw [hd]
  rw [le_sSup_iff]
  intro e he
  exact he (by
    simp
    use n
    simp [hn,(le_trans h.le hn.2)]
  )

/-- Proposition 6.4.12(c'') / Exercise 6.4.3 -/
theorem Sequence.limsup_le_sup (a:Sequence) : a.limsup ≤ a.sup := by
  rw [sInf_le_iff]
  intro b hb
  simp [upperseq] at hb
  exact hb (by
    simp
    use a.m
    simp
    congr
    ext n
    . simp
    simp
    intro h
    exact a.vanish _ h
  )

/-- Proposition 6.4.12(d) / Exercise 6.4.3 -/
theorem Sequence.limit_point_between_liminf_limsup {a:Sequence} {c:ℝ} (hc: a.LimitPoint c) :
  a.liminf ≤ c ∧ c ≤ a.limsup := by
  constructor
  . rw [sSup_le_iff]
    intro α hα
    simp at hα
    choose N hN hα using hα
    rw [hα]
    simp [lowerseq,inf]
    rw [sInf_le_iff]
    intro β hβ
    cases β with
    | top=>
      have:=hβ (a:=a N) (by
        simp
        use N
        simp [hN]
      )
      have:=top_le_iff.mp this
      exact real_neq_infty _ this |>.elim
    | bot=>
      simp
    | coe β=>
      by_contra h
      simp at h
      have hc:=hc ((β-c)/2) (by simp [h]) N hN
      choose n hn hc using hc
      simp at hn
      simp [hn,dist] at hc
      have:a.seq n<β:=by grind
      rw [lt_iff_not_ge] at this
      apply this
      have:=hβ (by
        simp
        use n
      )
      simp [hn] at this
      exact this
  rw [le_sInf_iff]
  intro α hα
  simp at hα
  choose N hN hα using hα
  rw [hα]
  simp [upperseq,sup]
  rw [le_sSup_iff]
  intro β hβ
  cases β with
  | top=>
    exact le_top
  | bot=>
    have:=hβ (by
      simp
      use N
    )
    simp at this
  | coe β=>
    by_contra h
    simp at h
    have hc:=hc ((c-β)/2) (by simp [h]) N hN
    choose n hn hc using hc
    simp at hn
    simp [hn,dist] at hc
    have:a n>β:=by grind
    rw [gt_iff_lt,lt_iff_not_ge] at this
    apply this
    have:=hβ (by simp; use n)
    simp [hn] at this
    exact this

/-- Proposition 6.4.12(e) / Exercise 6.4.3 -/
theorem Sequence.limit_point_of_limsup {a:Sequence} {L:ℝ} (ha: a.limsup = L) :
    a.LimitPoint L := by
  intro ε hε N hN
  have:∃n≥N,a n>L-ε∧a n<L+ε:=by
    by_contra h
    simp at h
    by_cases h':∃n≥N,∀m≥n,a m≤L-ε
    . have:a.limsup≤(L-ε:ℝ):=by
        rw [sInf_le_iff]
        intro α hα
        simp at hα
        choose n hn h' using h'
        have:=hα (a:=a.upperseq n) (by
          simp
          use n
          simp [le_trans hN hn]
        )
        apply le_trans this _
        simp [upperseq]
        intro β m hm hnm hβ
        simp [hm,hnm] at hβ
        rw [hβ,←coe_sub,EReal.coe_le_coe_iff]
        exact h' m hnm
      rw [ha,EReal.coe_le_coe_iff] at this
      linarith
    simp at h'
    have:(L+ε:ℝ)≤a.limsup:=by
      rw [le_sInf_iff]
      intro α hα
      simp at hα
      choose M hM hα using hα
      rw [hα]
      simp [upperseq,sup]
      rw [le_sSup_iff]
      intro β hβ
      specialize h' (max N M)
      simp at h'
      choose N' hN' h' using h'
      specialize h N'
      simp [hN',h'] at h
      have:=hβ (by
        simp
        use N'
        simp [hN',show a.m≤N' by omega]
        rfl
      )
      apply le_trans _ this
      exact_mod_cast h
    rw [ha,EReal.coe_le_coe_iff] at this
    linarith
  choose n hn hl hu using this
  use n
  simp [hn,(le_trans hN hn),dist]
  grind

/-- Proposition 6.4.12(e') / Exercise 6.4.3 -/
theorem Sequence.limit_point_of_liminf {a:Sequence} {L:ℝ} (ha: a.liminf = L) :
    a.LimitPoint L := by
  intro ε hε N hN
  have:∃n≥N,a n<L+ε∧L-ε<a n:=by
    by_contra h
    simp at h
    by_cases h':∃n≥N,∀m≥n,a m≥L+ε
    . have:(L+ε:ℝ)≤a.liminf:=by
        rw [le_sSup_iff]
        intro α hα
        simp at hα
        choose n hn h' using h'
        have:=hα (a:=a.lowerseq n) (by
          simp
          use n
          simp [le_trans hN hn]
        )
        apply le_trans _ this
        simp [lowerseq]
        intro β m hm hnm hβ
        simp [hm,hnm] at hβ
        rw [hβ,←coe_add,EReal.coe_le_coe_iff]
        exact h' m hnm
      rw [ha,EReal.coe_le_coe_iff] at this
      linarith
    simp at h'
    have:a.liminf≤(L-ε:ℝ):=by
      rw [sSup_le_iff]
      intro α hα
      simp at hα
      choose M hM hα using hα
      rw [hα]
      simp [lowerseq,inf]
      rw [sInf_le_iff]
      intro β hβ
      specialize h' (max N M)
      simp at h'
      choose N' hN' h' using h'
      specialize h N'
      simp [hN',h'] at h
      have:=hβ (by
        simp
        use N'
        simp [hN',show a.m≤N' by omega]
        rfl
      )
      apply le_trans this _
      exact_mod_cast h
    rw [ha,EReal.coe_le_coe_iff] at this
    linarith
  choose n hn hl hu using this
  use n
  simp [hn,(le_trans hN hn),dist]
  grind

lemma Sequence.lowerseq_mono {a:Sequence} {n m:ℤ} (hnm:n≤m):
    a.lowerseq n≤a.lowerseq m:=by
  simp
  intro α m' hm' hmm' hα
  simp [hm',hmm'] at hα
  rw [hα]
  simp [lowerseq,inf]
  rw [sInf_le_iff]
  intro β hβ
  exact hβ (by
    simp
    use m'
    simp [hm',le_trans hnm hmm']
  )

lemma Sequence.liminf_of_tendsTo {a:Sequence} {c:ℝ} (h:a.TendsTo c):a.liminf=c:=by
  rcases EReal.def a.liminf with ha|ha|ha
  . choose x hx using ha
    rw [hx.symm]
    simp
    have:=limit_point_of_liminf hx.symm
    exact limit_point_of_limit_unique h this |>.symm
  . simp [liminf] at ha
    erw [sSup_eq_top] at ha
    have h:=h 1 (by linarith)
    choose N hN haN using h
    have:=ha (c+1) (by apply lt_top_iff_ne_top.mpr; exact real_neq_infty _)
    choose α hα hcα using this
    simp at hα
    choose M hM hα using hα
    rw [hα] at hcα
    rw [lt_iff_not_ge] at hcα
    exfalso
    apply hcα
    apply le_trans (lowerseq_mono (a:=a) (show M≤max N M by simp)) _
    simp [lowerseq,inf]
    rw [sInf_le_iff]
    intro β hβ
    have:a (max N M)≤c+1:=by
      have:=haN (max N M) (by simp [hN])
      simp [hN,dist,abs_le] at this
      linarith
    rw [←EReal.coe_le_coe_iff,coe_add,coe_one] at this
    apply le_trans _ this
    exact hβ (by
      simp
      use max N M
      simp [hN]
    )
  . simp at ha
    have h:=h 1 (by linarith)
    choose N hN haN using h
    have:=ha (a.lowerseq N) N (hN) (rfl)
    simp [lowerseq,inf] at this
    rw [sInf_eq_bot] at this
    have:=this (c-1) (by apply bot_lt_iff_ne_bot.mpr; exact real_neq_neg_infty _)
    choose α hα hαc using this
    simp at hα
    choose n hn hα using hα
    simp [hn] at hα
    rw [hα,lt_iff_not_ge] at hαc
    exfalso
    apply hαc
    rw [←coe_one,←coe_sub,EReal.coe_le_coe_iff]
    have:=haN n (by simp [hn])
    simp [hn,dist,abs_le] at this
    linarith

lemma Sequence.upperseq_anti {a:Sequence} {n m:ℤ} (hnm:n≤m):
    a.upperseq n≥a.upperseq m:=by
  simp
  intro α m' hm' hmm' hα
  simp [hm',hmm'] at hα
  rw [hα]
  simp [upperseq,sup]
  rw [le_sSup_iff]
  intro β hβ
  exact hβ (by
    simp
    use m'
    simp [hm',le_trans hnm hmm']
  )

lemma Sequence.limsup_of_tendsTo {a:Sequence} {c:ℝ} (h:a.TendsTo c):a.limsup=c:=by
  rcases EReal.def a.limsup with ha|ha|ha
  . choose x hx using ha
    rw [hx.symm]
    simp
    have:=limit_point_of_limsup hx.symm
    exact limit_point_of_limit_unique h this |>.symm
  . simp [limsup] at ha
    erw [sInf_eq_top] at ha
    have h:=h 1 (by linarith)
    choose N hN haN using h
    have:=ha (a.upperseq N) (by
      simp
      use N
    )
    simp [upperseq,sup] at this
    rw [sSup_eq_top] at this
    have:=this (c+1) (by apply lt_top_iff_ne_top.mpr; exact real_neq_infty _)
    choose α hα hαc using this
    simp at hα
    choose n hn hα using hα
    simp [hn] at hα
    rw [hα,lt_iff_not_ge] at hαc
    exfalso
    apply hαc
    rw [←coe_one,←coe_add,EReal.coe_le_coe_iff]
    have:=haN n (by simp [hn])
    simp [hn,dist,abs_le] at this
    linarith
  . simp [limsup] at ha
    erw [sInf_eq_bot] at ha
    have h:=h 1 (by linarith)
    choose N hN haN using h
    have:=ha (c-1) (by apply bot_lt_iff_ne_bot.mpr; exact real_neq_neg_infty _)
    choose α hα hcα using this
    simp at hα
    choose M hM hα using hα
    rw [hα] at hcα
    rw [lt_iff_not_ge] at hcα
    exfalso
    apply hcα
    apply le_trans _ (upperseq_anti (a:=a) (show M≤max N M by simp))
    simp [upperseq,sup]
    rw [le_sSup_iff]
    intro β hβ
    have:c-1≤a (max N M):=by
      have:=haN (max N M) (by simp [hN])
      simp [hN,dist,abs_le] at this
      linarith
    rw [←EReal.coe_le_coe_iff,coe_sub,coe_one] at this
    apply le_trans this _
    exact hβ (by
      simp
      use max N M
      simp [hN]
    )

/-- Proposition 6.4.12(f) / Exercise 6.4.3 -/
theorem Sequence.tendsTo_iff_eq_limsup_liminf {a:Sequence} (c:ℝ) :
  a.TendsTo c ↔ a.liminf = c ∧ a.limsup = c := by
  constructor
  . intro h
    constructor
    . exact liminf_of_tendsTo h
    exact limsup_of_tendsTo h
  intro h ε hε
  have:∃N≥a.m,a.lowerseq N≥c-ε:=by
    by_contra
    rw [not_exists] at this
    have:a.liminf≤c-ε:=by
      simp
      intro α N hN hα
      rw [hα]
      have:=this N
      simp only [not_and] at this
      have:=this hN
      rw [←lt_iff_not_ge] at this
      exact this.le
    rw [h.1,←coe_sub,EReal.coe_le_coe_iff] at this
    linarith
  choose N hN haN using this
  have:∃M≥a.m,a.upperseq M≤c+ε:=by
    by_contra
    rw [not_exists] at this
    have:c+ε≤a.limsup:=by
      simp
      intro α N hN hα
      rw [hα]
      have:=this N
      simp only [not_and] at this
      have:=this hN
      rw [←lt_iff_not_ge] at this
      exact this.le
    rw [h.2,←coe_add,EReal.coe_le_coe_iff] at this
    linarith
  choose M hM haM using this
  use max N M
  simp [hN]
  intro n hn
  simp at hn
  simp [hn,dist,abs_le]
  constructor
  . simp [lowerseq] at haN
    have:=haN (a n) n hn.1 hn.2.1 (by simp [hn])
    rw [←coe_sub,EReal.coe_le_coe_iff] at this
    linarith
  simp [upperseq] at haM
  have:=haM (a n) n hn.1 hn.2.2 (by simp [hn])
  rw [←coe_add,EReal.coe_le_coe_iff] at this
  linarith

/-- Lemma 6.4.13 (Comparison principle, sup) / Exercise 6.4.4 -/
theorem Sequence.sup_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.sup ≤ b.sup := by
  simp
  intro α n hn hα
  rw [hα]
  simp [sup,le_sSup_iff]
  intro β hβ
  have:=hab n hn
  rw [←EReal.coe_le_coe_iff] at this
  apply le_trans this _
  exact hβ (by
    simp
    use n
    simp [hm.symm,hn]
  )

/-- Lemma 6.4.13 (Comparison principle, inf) / Exercise 6.4.4 -/
theorem Sequence.inf_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.inf ≤ b.inf := by
  simp
  intro α n hn hα
  rw [hα]
  simp [inf,sInf_le_iff]
  intro β hβ
  have:=hab n (by rw [hm]; exact hn)
  rw [←EReal.coe_le_coe_iff] at this
  apply le_trans _ this
  exact hβ (by
    simp
    use n
    simp [hm,hn]
  )

/-- Lemma 6.4.13 (Comparison principle, limsup) / Exercise 6.4.4 -/
theorem Sequence.limsup_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.limsup ≤ b.limsup := by
  simp [limsup]
  intro α n hn hα
  rw [hα]
  simp [sInf_le_iff]
  intro β hβ
  have:a.upperseq n≤b.upperseq n:=by
    simp only [upperseq]
    set a':=a.from n
    set b':=b.from n
    exact sup_mono (a:=a') (b:=b') (by simp [a',b',hm]) (by
      intro m hm'
      simp [a'] at hm'
      simp [a',b',hm',hm.symm]
      exact hab m hm'.1
    )
  apply le_trans _ this
  exact hβ (by
    simp
    use n
    simp [hm,hn]
  )

/-- Lemma 6.4.13 (Comparison principle, liminf) / Exercise 6.4.4 -/
theorem Sequence.liminf_mono {a b:Sequence} (hm: a.m = b.m) (hab: ∀ n ≥ a.m, a n ≤ b n) :
    a.liminf ≤ b.liminf := by
  simp [liminf]
  intro α n hn hα
  rw [hα]
  simp [le_sSup_iff]
  intro β hβ
  have:a.lowerseq n≤b.lowerseq n:=by
    simp only [lowerseq]
    set a':=a.from n
    set b':=b.from n
    exact inf_mono (a:=a') (b:=b') (by simp [a',b',hm]) (by
      intro m hm'
      simp [a'] at hm'
      simp [a',b',hm',hm.symm]
      exact hab m hm'.1
    )
  apply le_trans this _
  exact hβ (by
    simp
    use n
    simp [hm.symm,hn]
  )

/-- Corollary 6.4.14 (Squeeze test) / Exercise 6.4.5 -/
theorem Sequence.lim_of_between {a b c:Sequence} {L:ℝ} (hm: b.m = a.m ∧ c.m = a.m)
  (hab: ∀ n ≥ a.m, a n ≤ b n ∧ b n ≤ c n) (ha: a.TendsTo L) (hb: c.TendsTo L) :
    b.TendsTo L := by
  rw [tendsTo_iff_eq_limsup_liminf] at ha hb ⊢
  constructor
  . have:=liminf_mono hm.1.symm (by
      intro n hn
      have:=hab n hn
      exact this.1
    )
    rw [ha.1] at this
    have:=liminf_mono (show b.m=c.m by simp [hm]) (by
      intro n hn
      have:=hab n (by simp [hm.1.symm,hn])
      exact this.2
    )
    rw [hb.1] at this
    grind
  have:=limsup_mono hm.1.symm (by
    intro n hn
    have:=hab n hn
    exact this.1
  )
  rw [ha.2] at this
  have:=limsup_mono (show b.m=c.m by simp [hm]) (by
    intro n hn
    have:=hab n (by simp [hm.1.symm,hn])
    exact this.2
  )
  rw [hb.2] at this
  grind

/-- Example 6.4.15 (a) -/
lemma example_6_4_15_a : ((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence).TendsTo 0 := by
  intro ε hε
  --2/(n+1)<ε n>2/ε
  choose n hn using exists_nat_gt (2/ε)
  use n
  simp
  intro m hm
  simp at hm
  have:0≤m:=by linarith
  lift m to ℕ using this
  simp at hm
  simp [hm]
  rw [abs_of_nonneg (by linarith)]
  field_simp at hn ⊢
  have:(n:ℝ)≤m:=by simp [hm]
  nlinarith

/-- Example 6.4.15 (b) -/
lemma example_6_4_15_b : ((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence).TendsTo 0 := by
  have:((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence)=((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence).neg:=by
    simp [Sequence.neg]
    ext x
    rfl
    simp
    by_cases hx:0≤x
    . simp [hx]
      ring
    simp [hx]
  rw [this]
  have:=Sequence.neg_tendsTo example_6_4_15_a
  simp at this
  exact this

/-- Example 6.4.15 (c) -/
example : ((fun (n:ℕ) ↦ (-1)^n/(n+1:ℝ) + 1 / (n+1)^2):Sequence).TendsTo 0 := by
  set a:=((fun (n:ℕ) ↦ -2/(n+1:ℝ)):Sequence)
  set b:=((fun (n:ℕ) ↦ (-1)^n/(n+1:ℝ) + 1 / (n+1)^2):Sequence)
  set c:=((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence)
  exact Sequence.lim_of_between (show b.m=a.m∧c.m=a.m by simp [a,b,c]) (by
    intro n hn
    simp [a] at hn
    lift n to ℕ using hn
    constructor
    . simp [a,b]
      have:-2 / (↑n + 1) ≤ (-1:ℝ) ^ n / (↑n + 1):=by
        by_cases h:Even n
        . simp [h]
          field_simp
          linarith
        simp at h
        simp [h]
        field_simp
        linarith
      have:((↑n + 1:ℝ) ^ 2)⁻¹≥0:=by
        field_simp
        simp
      nlinarith
    simp [b,c]
    rw [show 2/(n+1:ℝ)=1/(n+1)+1/(n+1) by ring]
    have:(-1:ℝ) ^ n / (↑n + 1)≤1/(n+1):=by
      by_cases h:Even n
      . simp [h]
      simp at h
      simp [h]
      field_simp
      linarith
    have:((↑n + 1:ℝ) ^ 2)⁻¹≤1/(n+1):=by
      field_simp
      linarith
    nlinarith
  ) example_6_4_15_b example_6_4_15_a

/-- Example 6.4.15 (d) -/
example : ((fun (n:ℕ) ↦ (2:ℝ)^(-(n:ℤ))):Sequence).TendsTo 0 := by
  set a:=((fun (n:ℕ)↦(0:ℝ)):Sequence)
  set b:=((fun (n:ℕ) ↦ (2:ℝ)^(-(n:ℤ))):Sequence)
  set c:=((fun (n:ℕ) ↦ 2/(n+1:ℝ)):Sequence)
  exact Sequence.lim_of_between (show b.m=a.m∧c.m=a.m by simp [a,b,c]) (by
    intro n hn
    simp [a] at hn
    lift n to ℕ using hn
    constructor
    . simp [a,b]
    simp [b,c]
    field_simp
    have:∀n:ℕ,n+1≤2^n*2:=by
      intro n
      induction n with
      | zero=>simp
      | succ n ih=>
        rw [pow_succ,show 2^n*2*2=2^n*2+2^n*2 by ring]
        have:1≤2^n*2:=by grind
        nlinarith
    exact_mod_cast this n
  ) (by
    intro ε hε
    use 0
    simp [a]
    intro n hn
    simp
    exact hε.le
  ) example_6_4_15_a

abbrev Sequence.abs (a:Sequence) : Sequence where
  m := a.m
  seq n := |a n|
  vanish n hn := by simp [a.vanish n hn]


/-- Corollary 6.4.17 (Zero test for sequences) / Exercise 6.4.7 -/
theorem Sequence.tendsTo_zero_iff (a:Sequence) :
  a.TendsTo (0:ℝ) ↔ a.abs.TendsTo (0:ℝ) := by
  constructor
  . intro h ε hε
    choose N hN using h ε hε
    use N
    simp [hN]
    intro n hn
    simp at hn
    have:=hN.2 n (by simp [hn])
    simp [hn] at this ⊢
    exact this
  intro h ε hε
  choose N hN using h ε hε
  simp at hN
  use N
  simp [hN]
  intro n hn
  simp at hn
  have:=hN.2 n (by simp [hn])
  simp [hn] at this ⊢
  exact this

/--
  This helper lemma, implicit in the textbook proofs of Theorem 6.4.18 and Theorem 6.6.8, is made
  explicit here.
-/
theorem Sequence.finite_limsup_liminf_of_bounded {a:Sequence} (hbound: a.IsBounded) :
    (∃ L_plus:ℝ, a.limsup = L_plus) ∧ (∃ L_minus:ℝ, a.liminf = L_minus) := by
  choose M hMpos hbound using hbound
  have hlimsup_bound : a.limsup ≤ M := by
    apply a.limsup_le_sup.trans (sup_le_upper _)
    intro n hN; simp
    exact (le_abs_self _).trans (hbound n)
  have hliminf_bound : -M ≤ a.liminf := by
    apply (inf_ge_lower _).trans a.inf_le_liminf
    intro n hN; simp [←coe_neg]; rw [neg_le]
    exact (neg_le_abs _).trans (hbound n)
  split_ands
  . use a.limsup.toReal
    symm; apply coe_toReal
    . contrapose! hlimsup_bound; simp [hlimsup_bound]
    replace hliminf_bound := hliminf_bound.trans a.liminf_le_limsup
    contrapose! hliminf_bound; simp [hliminf_bound, ←coe_neg]
  use a.liminf.toReal; symm; apply coe_toReal
  . apply a.liminf_le_limsup.trans at hlimsup_bound
    contrapose! hlimsup_bound; simp [hlimsup_bound]
  contrapose! hliminf_bound; simp [hliminf_bound, ←coe_neg]

/-- Theorem 6.4.18 (Completeness of the reals) -/
theorem Sequence.Cauchy_iff_convergent (a:Sequence) :
  a.IsCauchy ↔ a.Convergent := by
  -- This proof is written to follow the structure of the original text.
  refine ⟨ ?_, IsCauchy.convergent ⟩; intro h
  have ⟨ ⟨ L_plus, hL_plus ⟩, ⟨ L_minus, hL_minus ⟩ ⟩ :=
    finite_limsup_liminf_of_bounded (bounded_of_cauchy h)
  use L_minus; simp [tendsTo_iff_eq_limsup_liminf, hL_minus, hL_plus]
  have hlow : 0 ≤ L_plus - L_minus := by
    have := a.liminf_le_limsup; simp [hL_minus, hL_plus] at this; grind
  have hup (ε:ℝ) (hε: ε>0) : L_plus - L_minus ≤ 2*ε := by
    specialize h ε hε; choose N hN hsteady using h
    have hN0 : N ≥ (a.from N).m := by grind
    have hN1 : (a.from N).seq N = a.seq N := by grind
    have h1 : (a N - ε:ℝ) ≤ (a.from N).inf := by
      apply inf_ge_lower; grind [Real.dist_eq, abs_le',EReal.coe_le_coe_iff]
    have h2 : (a.from N).inf ≤ L_minus := by
      simp_rw [←hL_minus, liminf, lowerseq]; apply le_sSup; simp; use N
    have h3 : (a.from N).sup ≤ (a N + ε:ℝ) := by
      apply sup_le_upper; grind [EReal.coe_le_coe_iff, Real.dist_eq, abs_le']
    have h4 : L_plus ≤ (a.from N).sup := by
      simp_rw [←hL_plus, limsup, upperseq]; apply sInf_le; simp; use N
    replace h1 := h1.trans h2
    replace h4 := h4.trans h3
    grind [EReal.coe_le_coe_iff]
  obtain hlow | hlow := le_iff_lt_or_eq.mp hlow
  . specialize hup ((L_plus - L_minus)/3) ?_ <;> linarith
  grind

/-- Exercise 6.4.6 -/
theorem Sequence.sup_not_strict_mono : ∃ (a b:ℕ → ℝ), (∀ n, a n < b n) ∧ ¬ (a:Sequence).sup < (b:Sequence).sup := by
  set a:ℕ→ℝ:=fun n ↦ -2 / (↑n + 1)
  set b:ℕ→ℝ:=fun n ↦ -1 / (↑n + 1)
  refine ⟨a,b,?_⟩
  constructor
  . intro n
    simp [a,b]
    field_simp
    simp
  have ha:(a:Sequence).sup=0:=by
    simp [sup]
    apply isLUB_iff_sSup_eq.mp
    constructor
    . intro α hα
      simp at hα
      choose n hn hα using hα
      lift n to ℕ using hn
      simp [a] at hα
      rw [hα,←coe_zero,EReal.coe_le_coe_iff]
      field_simp
      simp
    intro α hα
    cases α with
    | top=>
      exact le_top
    | bot=>
      have:=hα (by
        simp
        use 0
      )
      rw [le_bot_iff] at this
      exact real_neq_neg_infty _ this |>.elim
    | coe x=>
      by_contra hx
      simp at hx
      set y:=-x
      have hy:0<y:=by linarith
      -- -2/(n+1)>x (n+1)>2/y
      choose n hn using exists_nat_gt (2/y)
      have:=hα (by
        simp
        use n
        simp
        rfl
      )
      simp [a] at this
      field_simp at hn this
      linarith
  have hb:(b:Sequence).sup=0:=by
    simp [sup]
    apply isLUB_iff_sSup_eq.mp
    constructor
    . intro α hα
      simp at hα
      choose n hn hα using hα
      lift n to ℕ using hn
      simp [b] at hα
      rw [hα,←coe_zero,EReal.coe_le_coe_iff]
      field_simp
      simp
    intro α hα
    cases α with
    | top=>
      exact le_top
    | bot=>
      have:=hα (by
        simp
        use 0
      )
      rw [le_bot_iff] at this
      exact real_neq_neg_infty _ this |>.elim
    | coe x=>
      by_contra hx
      simp at hx
      set y:=-x
      have hy:0<y:=by linarith
      -- -2/(n+1)>x (n+1)>2/y
      choose n hn using exists_nat_gt (2/y)
      have:=hα (by
        simp
        use n
        simp
        rfl
      )
      simp [b] at this
      field_simp at hn this
      linarith
  rw [ha,hb]
  simp

/-- Exercise 6.4.7 -/
def Sequence.tendsTo_real_iff :
  Decidable (∀ (a:Sequence) (x:ℝ), a.TendsTo x ↔ a.abs.TendsTo x) := by
  -- The first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  set a:ℕ→ℝ:=fun n↦(-1)^n
  simp
  refine ⟨a,1,?_⟩
  intro h
  have:=h.mpr (by
    intro ε hε
    use 0
    simp
    intro n hn
    simp at hn
    lift n to ℕ using hn
    simp [dist,a,hε.le]
  )
  have:=this 1 (by simp)
  choose N hN h using this
  simp at hN
  lift N to ℕ using hN
  by_cases hN:Even N
  . have:=h (N+1) (by simp)
    simp [show 0≤(N+1:ℤ) by omega,dist,a,hN] at this
    norm_num at this
  simp at hN
  have:=h (N) (by simp)
  simp [dist,a,hN] at this
  norm_num at this

/-- This definition is needed for Exercises 6.4.8 and 6.4.9. -/
abbrev Sequence.ExtendedLimitPoint (a:Sequence) (x:EReal) : Prop := if x = ⊤ then ¬ a.BddAbove else if x = ⊥ then ¬ a.BddBelow else a.LimitPoint x.toReal

/-- Exercise 6.4.8 (i) -/
theorem Sequence.extended_limit_point_of_limsup (a:Sequence) : a.ExtendedLimitPoint a.limsup := by
  rcases EReal.def a.limsup with h|h|h
  . choose y hy using h
    have:=limit_point_of_limsup hy.symm
    rw [hy.symm]
    simp [ExtendedLimitPoint]
    exact this
  . rw [h]
    simp [ExtendedLimitPoint]
    intro x
    simp [limsup] at h
    erw [sInf_eq_top] at h
    have h:=h (a.upperseq a.m) (by simp; use a.m)
    simp [upperseq,sup] at h
    erw [sSup_eq_top] at h
    have:=h x (by rw [lt_top_iff_ne_top]; exact real_neq_infty _)
    choose y hy hxy using this
    simp at hy
    choose n hn hy using hy
    simp [hn] at hy
    simp [hy] at hxy
    use n
  rw [h]
  simp [ExtendedLimitPoint,show (⊥:EReal)≠⊤ by exact bot_ne_top]
  intro x
  simp [limsup] at h
  erw [sInf_eq_bot] at h
  have:=h x (by rw [bot_lt_iff_ne_bot]; exact real_neq_neg_infty _)
  choose y hy hyx using this
  simp at hy
  choose N hN hy using hy
  rw [hy] at hyx
  use N
  simp [hN]
  have:a N≤a.upperseq N:=by
    simp [upperseq]
    set b:=a.from N
    have:=le_sup (a:=b) (n:=N) (by simp [b,hN])
    simp [b,hN] at this ⊢
    exact this
  have:=lt_of_le_of_lt this hyx
  exact_mod_cast this

/-- Exercise 6.4.8 (ii) -/
theorem Sequence.extended_limit_point_of_liminf (a:Sequence) : a.ExtendedLimitPoint a.liminf := by
  rcases EReal.def a.liminf with h|h|h
  . choose y hy using h
    have:=limit_point_of_liminf hy.symm
    rw [hy.symm]
    simp [ExtendedLimitPoint]
    exact this
  . rw [h]
    simp [ExtendedLimitPoint]
    intro x
    simp [liminf] at h
    erw [sSup_eq_top] at h
    have:=h x (by rw [lt_top_iff_ne_top]; exact real_neq_infty _)
    choose y hy hyx using this
    simp at hy
    choose N hN hy using hy
    rw [hy] at hyx
    use N
    simp [hN]
    have:a.lowerseq N≤a N:=by
      simp [lowerseq]
      set b:=a.from N
      have:=ge_inf (a:=b) (n:=N) (by simp [b,hN])
      simp [b,hN] at this ⊢
      exact this
    have:=lt_of_lt_of_le hyx this
    exact_mod_cast this
  rw [h]
  simp [ExtendedLimitPoint,show (⊥:EReal)≠⊤ by exact bot_ne_top]
  intro x
  simp at h
  have h:=h (a.lowerseq a.m) a.m (by simp) rfl
  simp [lowerseq,inf] at h
  erw [sInf_eq_bot] at h
  have:=h x (by rw [bot_lt_iff_ne_bot]; exact real_neq_neg_infty _)
  choose y hy hyx using this
  simp at hy
  choose n hn hy using hy
  simp [hn] at hy
  rw [hy] at hyx
  simp at hyx
  use n

theorem Sequence.extended_limit_point_le_limsup {a:Sequence} {L:EReal} (h:a.ExtendedLimitPoint L): L ≤ a.limsup := by
  cases L with
  | top=>
    simp [ExtendedLimitPoint] at h
    apply top_le_iff.mpr
    simp [limsup]
    intro α n hn hα
    rw [hα]
    simp [upperseq,sup]
    erw [sSup_eq_top]
    intro β hβ
    cases β with
    | top=>exact not_top_lt hβ |>.elim
    | bot=>
      use a n
      simp
      use n
      simp [hn]
    | coe x=>
      let y:=prefix_max a (n-a.m).toNat
      choose m hm hy using h (max x y)
      use a.seq m
      constructor
      . simp
        use m
        have:n≤m:=by
          by_contra h
          simp at h
          have:=prefix_max_ge a (n-a.m).toNat (m-a.m).toNat (by simp [h.le])
          simp [hm] at this
          have:=le_trans this (show y≤max x y by simp)
          have:=lt_of_le_of_lt this hy
          grind
        simp [hm,this]
      simp at hy
      simp [hy]
  | bot=>simp
  | coe L=>
    simp [ExtendedLimitPoint] at h
    have:=limit_point_between_liminf_limsup h
    exact this.2

theorem Sequence.extended_limit_point_ge_liminf {a:Sequence} {L:EReal} (h:a.ExtendedLimitPoint L): L ≥ a.liminf := by
  cases L with
  | bot=>
    simp [ExtendedLimitPoint] at h
    apply le_bot_iff.mpr
    simp
    intro α n hn hα
    rw [hα]
    simp [lowerseq,inf]
    erw [sInf_eq_bot]
    intro β hβ
    cases β with
    | bot=>simp at hβ
    | top=>
      use a n
      simp
      use n
      simp [hn]
    | coe x=>
      let y:=prefix_max a (n-a.m).toNat
      choose m hm hy using h (min x (-y))
      use a.seq m
      constructor
      . simp
        use m
        have:n≤m:=by
          by_contra h
          simp at h
          have:=prefix_max_ge a (n-a.m).toNat (m-a.m).toNat (by simp [h.le])
          simp [hm] at this
          have:-y≤a.seq m:=by grind
          have:=le_trans (show min x (-y)≤-y by simp) this
          have:=lt_of_lt_of_le hy this
          simp at this
        simp [hm,this]
      simp at hy
      simp [hy]
  | top=>exact le_top
  | coe L=>
    simp [ExtendedLimitPoint] at h
    have:=limit_point_between_liminf_limsup h
    exact this.1

/-- Exercise 6.4.9 -/
theorem Sequence.exists_three_limit_points : ∃ a:Sequence, ∀ L:EReal, a.ExtendedLimitPoint L ↔ L = ⊥ ∨ L = 0 ∨ L = ⊤ := by
  let a:ℕ→ℝ:=fun n↦
    if n%3=0 then 0
    else
      if n%3=1 then n
      else -n
  have hbot:(a:Sequence).ExtendedLimitPoint ⊥:=by
    simp [ExtendedLimitPoint,show (⊥:EReal)≠⊤ by exact bot_ne_top]
    intro x
    choose n hn using exists_nat_gt |x|
    by_cases h0:n%3=0
    . use n+2
      have:0≤(n+2:ℤ):=by omega
      simp [
        this,
        a,
        show (n+2:ℤ).toNat=n+2 by omega,
        show (n+2)%3≠0 by omega,
        show (n+2)%3≠1 by omega,
      ]
      grind
    by_cases h1:n%3=1
    . use n+1
      have:0≤(n+1:ℤ):=by omega
      simp [
        this,
        a,
        show (n+1)%3≠0 by omega,
        show (n+1)%3≠1 by omega,
      ]
      grind
    use n
    simp [a,h0,h1]
    grind
  have htop:(a:Sequence).ExtendedLimitPoint ⊤:=by
    simp [ExtendedLimitPoint]
    intro x
    choose n hn using exists_nat_gt |x|
    by_cases h0:n%3=0
    . use n+1
      have:0≤(n+1:ℤ):=by omega
      simp [
        this,
        a,
        show (n+1)%3=1 by omega,
      ]
      grind
    by_cases h1:n%3=1
    . use n
      simp [
        a,
        h1
      ]
      grind
    use n+2
    have:0≤(n+2:ℤ):=by omega
    simp [
      this,
      a,
      show (n+2:ℤ).toNat=n+2 by omega,
      show (n+2)%3=1 by omega,
    ]
    grind
  have h0:(a:Sequence).ExtendedLimitPoint 0:=by
    simp [ExtendedLimitPoint]
    intro ε hε n hn
    simp at hn
    lift n to ℕ using hn
    by_cases h0:n%3=0
    . use n
      simp [a,h0,hε.le]
    by_cases h1:n%3=1
    . use n+2
      have:0≤(n+2:ℤ):=by omega
      simp [
        this,
        a,
        show (n+2:ℤ).toNat=n+2 by omega,
        show (n+2)%3=0 by omega,
        hε.le
      ]
    use n+1
    have:0≤(n+1:ℤ):=by omega
    simp [
      this,
      a,
      show (n+1)%3=0 by omega,
      hε.le
    ]
  use a
  intro L
  constructor
  . intro h
    by_contra hL
    simp at hL
    cases L with
    | bot=>simp at hL
    | top=>simp at hL
    | coe L=>
      simp [ExtendedLimitPoint] at h
      simp at hL
      have:=h (|L|/2) (by simp [hL])
      choose n hn using exists_nat_gt (2*|L|)
      have:=this n (by simp)
      choose m hm ham using this
      simp at hm
      lift m to ℕ using by omega
      simp at hm
      simp [hm,a,dist] at ham
      have hm:(n:ℝ)≤m:=mod_cast hm
      by_cases h0:m%3=0
      . simp [h0] at ham
        have:|L| >0:=by simp [hL]
        linarith
      by_cases h1:m%3=1
      . simp [h1,abs_le] at ham
        have:=lt_of_lt_of_le hn hm
        have:=lt_of_lt_of_le this ham.2
        by_cases hL:L>0
        . rw [abs_of_nonneg hL.le] at this
          linarith
        simp at hL
        rw [abs_of_nonpos hL] at this
        linarith
      simp [h0,h1,abs_le] at ham
      grind
  intro h
  rcases h with h|h|h
  . rw [h]
    exact hbot
  . rw [h]
    exact h0
  rw [h]
  exact htop

/-- Exercise 6.4.10 -/
theorem Sequence.limit_points_of_limit_points {a b:Sequence} {c:ℝ} (hab: ∀ n ≥ b.m, a.LimitPoint (b n)) (hbc: b.LimitPoint c) : a.LimitPoint c := by
  intro ε hε N hN
  have:=hbc (ε/2) (by simp [hε]) b.m (by simp)
  choose n hn hbn using this
  simp at hn
  simp [hn,dist] at hbn
  have:=hab n hn (ε/2) (by simp [hε]) N hN
  choose m hm ham using this
  simp at hm
  simp [hm,dist] at ham
  use m
  simp [hm,dist]
  have:=abs_add_le (a m-b n) (b n-c)
  simp at this
  apply le_trans this _
  linarith

end Chapter6
