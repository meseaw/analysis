import Mathlib.Tactic
import Analysis.Section_5_epilogue
import Analysis.Section_6_6

/-!
# Analysis I, Section 6.7: Real exponentiation, part II

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Real exponentiation.

Because the Chapter 5 reals have been deprecated in favor of the Mathlib reals, and Mathlib real
exponentiation is defined without first going through rational exponentiation, we will adopt a
somewhat awkward compromise, in that we will initially accept the Mathlib exponentiation operation
(with all its API) when the exponent is a rational, and use this to define a notion of real
exponentiation which in the epilogue to this chapter we will show is identical to the Mathlib operation.
-/

namespace Chapter6

open Sequence Real

/-- Lemma 6.7.1 (Continuity of exponentiation) -/
lemma Real.rpow_eq_rpow_lt_one{x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) (h:x<1):
 ((fun n ↦ x^(q n:ℝ)):Sequence).TendsTo (x^α):=by
  intro ε hε
  have hx1:1-x>0:=by simp [h]
  --(1/x)^ε'<(ε+x^α)/x^α x^ε'>x^α/(ε+x^α) 1-x^ε'<ε/(ε+x^α)
  --1-ε/x^α<x^ε' 1-x^ε'<ε/x^α
  choose K hK hclose using lim_of_roots hx (ε/(ε+x^α)) (by positivity)
  simp at hK
  lift K to ℕ using hK
  specialize hclose K (by simp)
  simp [dist] at hclose
  have:x^(K+1:ℝ)⁻¹≤1^(K+1:ℝ)⁻¹:=by gcongr
  simp at this
  rw [abs_sub_comm,abs_of_nonneg (by simp [this])] at hclose
  specialize hq ((K+1:ℝ)⁻¹) (by positivity)
  choose N hN hq using hq
  simp at hN
  lift N to ℕ using hN
  use N
  simp
  intro n hn
  simp at hn
  lift n to ℕ using by omega
  simp at hn
  simp [hn,dist]
  specialize hq n (by simp [hn])
  simp [hn,dist] at hq
  set qn:=(q n:ℝ)
  rw [show qn=α+(qn-α) by ring,rpow_add hx,abs_sub_comm,
    show x^α-x^α*x^(qn-α)=x^α*(1-x^(qn-α)) by ring,
    abs_mul,abs_of_nonneg (by positivity)]
  set β:=qn-α
  by_cases hβ:β≥0
  . rw [abs_of_nonneg hβ] at hq
    have:x^β≤1^β:=by gcongr
    simp at this
    rw [abs_of_nonneg (by simp [this])]
    let y:=1/x; have hy:y>1:=by simp [y]; field_simp; exact h
    have:y^β≤y^(K+1:ℝ)⁻¹:=by gcongr; exact hy.le
    simp only [y] at this
    rw [div_rpow (by simp) hx.le,div_rpow (by simp) hx.le,one_rpow,one_rpow] at this
    field_simp at this
    simp at this
    have:=le_trans (show 1-x^β≤1-x^(K+1:ℝ)⁻¹ by linarith) hclose
    field_simp at this
    nlinarith
  simp at hβ
  rw [abs_of_nonpos hβ.le] at hq
  set γ:=-β
  have hγ:γ>0:=by simp [γ,hβ]
  rw [show β=-γ by simp [γ],rpow_neg hx.le _,abs_sub_comm]
  have:(1^γ)⁻¹≤(x^γ)⁻¹:=by
    field_simp
    gcongr
  simp at this
  rw [abs_of_nonneg (by simp [this])]
  have hclose:x^(K+1:ℝ)⁻¹≥x^α/(ε+x^α):=by
    field_simp at hclose ⊢
    linarith
  let y:=1/x; have hy:y>1:=by simp [y]; field_simp; exact h
  have:y^γ≤y^(K+1:ℝ)⁻¹:=by gcongr; exact hy.le
  simp only [y] at this
  rw [div_rpow (by simp) hx.le,div_rpow (by simp) hx.le,one_rpow,one_rpow] at this
  simp at this
  have:=le_trans this (show (x^(K+1:ℝ)⁻¹)⁻¹≤(ε+x^α)/x^α by field_simp at hclose ⊢; exact hclose)
  have:(x^γ)⁻¹-1≤ε/x^α:=by field_simp at this ⊢; linarith
  field_simp at this ⊢
  exact this

lemma ratPow_continuous {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 ((fun n ↦ x^(q n:ℝ)):Sequence).Convergent := by
  -- This proof is rearranged slightly from the original text.
  choose M hM hbound using bounded_of_convergent ⟨ α, hq ⟩
  obtain h | rfl | h := lt_trichotomy x 1
  . use x^α
    exact Real.rpow_eq_rpow_lt_one hx hq h
  . simp; exact ⟨ 1, lim_of_const 1 ⟩
  have h': 1 ≤ x := by linarith
  rw [←Cauchy_iff_convergent]
  intro ε hε
  choose K hK hclose using lim_of_roots hx (ε*x^(-M)) (by positivity)
  choose N hN hq using IsCauchy.convergent ⟨ α, hq ⟩ (1/(K+1:ℝ)) (by positivity)
  simp [CloseSeq, dist_eq] at hclose hK hN
  lift N to ℕ using hN
  lift K to ℕ using hK
  specialize hclose K (by simp) (by simp); simp at hclose
  use N, by simp
  intro n hn m hm; simp at hn hm
  specialize hq n (by simp [hn]) m (by simp [hm])
  simp [Close, hn, hm, dist_eq] at hq ⊢
  have : 0 ≤ (N:ℤ) := by simp
  lift n to ℕ using by linarith
  lift m to ℕ using by linarith
  simp at hn hm hq ⊢
  obtain hqq | hqq := le_or_gt (q m) (q n)
  . replace : x^(q m:ℝ) ≤ x^(q n:ℝ) := by rw [rpow_le_rpow_left_iff h]; norm_cast
    rw [abs_of_nonneg (by linarith)]
    calc
      _ = x^(q m:ℝ) * (x^(q n - q m:ℝ) - 1) := by ring_nf; rw [←rpow_add (by linarith)]; ring_nf
      _ ≤ x^M * (x^(1/(K+1:ℝ)) - 1) := by
        gcongr <;> try exact h'
        . rw [sub_nonneg]; apply one_le_rpow h'; norm_cast; linarith
        . specialize hbound m; simp_all [abs_le']
        grind [abs_le']
      _ ≤ x^M * (ε * x^(-M)) := by gcongr; grind [abs_le']
      _ = ε := by rw [mul_comm, mul_assoc, ←rpow_add]; simp; linarith
  replace : x^(q n:ℝ) ≤ x^(q m:ℝ) := by rw [rpow_le_rpow_left_iff h]; norm_cast; linarith
  rw [abs_of_nonpos (by linarith)]
  calc
    _ = x^(q n:ℝ) * (x^(q m - q n:ℝ) - 1) := by ring_nf; rw [←rpow_add]; ring_nf; positivity
    _ ≤ x^M * (x^(1/(K+1:ℝ)) - 1) := by
      gcongr <;> try exact h'
      . rw [sub_nonneg]; apply one_le_rpow h'; norm_cast; linarith
      . specialize hbound n; simp_all [abs_le']
      grind [abs_le']
    _ ≤ x^M * (ε * x^(-M)) := by gcongr; simp_all [abs_le']
    _ = ε := by rw [mul_comm, mul_assoc, ←rpow_add]; simp; positivity


lemma ratPow_lim_uniq {x α:ℝ} (hx: x > 0) {q q': ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α)
 (hq': ((fun n ↦ (q' n:ℝ)):Sequence).TendsTo α) :
 lim ((fun n ↦ x^(q n:ℝ)):Sequence) = lim ((fun n ↦ x^(q' n:ℝ)):Sequence) := by
 -- This proof is written to follow the structure of the original text.
  set r := q - q'
  suffices : (fun n ↦ x^(r n:ℝ):Sequence).TendsTo 1
  . rw [←mul_one (lim ((fun n ↦ x^(q' n:ℝ)):Sequence))]
    rw [lim_eq] at this
    convert (lim_mul (b := (fun n ↦ x^(r n:ℝ):Sequence)) (ratPow_continuous hx hq') this.1).2
    . rw [mul_coe]
      rcongr _ n
      rw [←rpow_add (by linarith)]
      simp [r]
    exact this.2.symm
  intro ε hε
  have h1 := lim_of_roots hx
  have h2 := tendsTo_inv h1 (by norm_num)
  choose K1 hK1 h3 using h1 ε hε
  choose K2 hK2 h4 using h2 ε hε
  simp [Inv.inv] at hK1 hK2
  lift K1 to ℕ using hK1; lift K2 to ℕ using hK2
  simp [inv_coe] at h4
  set K := max K1 K2
  have hr := tendsTo_sub hq hq'
  rw [sub_coe] at hr
  choose N hN hr using hr (1 / (K + 1:ℝ)) (by positivity)
  refine ⟨ N, by simp_all, ?_ ⟩
  intro n hn; simp at hn
  specialize h3 K (by simp [K]); specialize h4 K (by simp [K])
  simp [hn, dist_eq, abs_le', K, -Nat.cast_max] at h3 h4 ⊢
  specialize hr n (by simp [hn])
  simp [Close, hn, abs_le'] at hr
  obtain h | rfl | h := lt_trichotomy x 1
  . constructor
    . simp [r]
      set qn:=(q n.toNat:ℝ)
      set q'n:=(q' n.toNat:ℝ)
      let y:=1/x
      have hy:y>1:=by simp [y]; field_simp; exact h
      have:y^(qn-q'n)≥y^(-(K+1:ℝ)⁻¹):=by gcongr; exact hy.le; linarith
      simp only [y] at this
      rw [div_rpow (by simp) hx.le,div_rpow (by simp) hx.le] at this
      simp at this
      field_simp at this
      simp at this
      apply le_trans this _
      rw [rpow_neg hx.le]
      exact h4.1
    simp [r]
    set qn:=(q n.toNat:ℝ)
    set q'n:=(q' n.toNat:ℝ)
    let y:=1/x
    have hy:y>1:=by simp [y]; field_simp; exact h
    have:y^(qn-q'n)≤y^(K+1:ℝ)⁻¹:=by gcongr; exact hy.le; linarith
    simp only [y] at this
    rw [div_rpow (by simp) hx.le,div_rpow (by simp) hx.le] at this
    simp at this
    field_simp at this
    simp at this
    linarith
  . simp; linarith
  have h5 : x ^ (r n.toNat:ℝ) ≤ x^(K + 1:ℝ)⁻¹ := by gcongr; linarith; simp_all [r]
  have h6 : (x^(K + 1:ℝ)⁻¹)⁻¹ ≤ x ^ (r n.toNat:ℝ) := by
    rw [←rpow_neg (by linarith)]
    gcongr; linarith
    simp [r]; linarith
  split_ands <;> linarith

theorem Real.eq_lim_of_rat (α:ℝ) : ∃ q: ℕ → ℚ, ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α := by
  choose q hcauchy hLIM using (Chapter5.Real.equivR.symm α).eq_lim; use q
  apply lim_eq_LIM at hcauchy
  simp only [←hLIM, Equiv.apply_symm_apply] at hcauchy
  convert hcauchy; aesop

/-- Definition 6.7.2 (Exponentiation to a real exponent) -/
noncomputable abbrev Real.rpow (x:ℝ) (α:ℝ) :ℝ := lim ((fun n ↦ x^((eq_lim_of_rat α).choose n:ℝ)):Sequence)

lemma Real.rpow_eq_lim_ratPow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 rpow x α = lim ((fun n ↦ x^(q n:ℝ)):Sequence) :=
   ratPow_lim_uniq hx (eq_lim_of_rat α).choose_spec hq

lemma Real.ratPow_tendsto_rpow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 ((fun n ↦ x^(q n:ℝ)):Sequence).TendsTo (rpow x α) := by
  rw [lim_eq]
  exact ⟨ ratPow_continuous hx hq, (rpow_eq_lim_ratPow hx hq).symm ⟩

lemma Real.rpow_of_rat_eq_ratPow {x:ℝ} (hx: x > 0) {q: ℚ} :
  rpow x (q:ℝ) = x^(q:ℝ) := by
  convert rpow_eq_lim_ratPow hx (α := q) (lim_of_const _)
  exact (lim_eq.mp (lim_of_const _)).2.symm

/-- Proposition 6.7.3(a) / Exercise 6.7.1 -/
theorem Real.ratPow_nonneg {x:ℝ} (hx: x > 0) (q:ℝ) : rpow x q ≥ 0 := by
  choose q' hq' using eq_lim_of_rat q
  have h:=ratPow_continuous hx hq'
  have hclose:=lim_eq.mpr ⟨h,rfl⟩
  rw [rpow_eq_lim_ratPow hx hq']
  set X:=(lim (fun (n:ℕ) ↦ x ^ (q' n:ℝ):Sequence))
  by_contra h
  simp at h
  specialize hclose (|X|/2) (by simp; linarith)
  choose N hN hclose using hclose
  simp at hN
  lift N to ℕ using hN
  specialize hclose N (by simp)
  simp [dist] at hclose
  set qn:=(q' N:ℝ)
  have:x^qn<0:=by grind
  rw [lt_iff_not_ge] at this
  apply this
  exact rpow_nonneg hx.le _

lemma Real.ratPow_pos {x:ℝ} (hx:x>0) (q:ℝ):rpow x q>0:=by
  rw [gt_iff_lt,lt_iff_le_and_ne]
  constructor
  . exact ratPow_nonneg hx _
  intro h0
  choose q' hq' using eq_lim_of_rat q
  choose M hM hbound using bounded_of_convergent (Sequence.lim_eq.mp hq').1
  have hclose:=ratPow_tendsto_rpow hx hq'
  rw [h0.symm] at hclose
  rcases lt_trichotomy x 1 with h|h|h
  . specialize hclose (x^(|M|+1)) (by positivity)
    choose N hN hclose using hclose
    simp at hN
    lift N to ℕ using hN
    specialize hclose N (by simp)
    simp [abs_of_nonneg (rpow_nonneg hx.le _)] at hclose
    specialize hbound N
    simp at hbound
    set qn:=(q' N:ℝ)
    let y:=1/x
    have hy:y>1:=by simp [y]; field_simp; exact h
    have:y^qn≤y^|M|:=by
      gcongr
      . exact hy.le
      grind
    simp only [y] at this
    rw [div_rpow (by simp) hx.le,div_rpow (by simp) hx.le,one_rpow,one_rpow] at this
    field_simp at this
    have:=le_trans this hclose
    rw [rpow_add hx,rpow_one] at this
    field_simp at this
    linarith
  . rw [h] at hclose
    simp at hclose
    have:=lim_of_const 1
    exact Sequence.tendsTo_unique _ (by simp) ⟨hclose,this⟩
  specialize hclose (x^(-(|M|+1))) (by positivity)
  choose N hN hclose using hclose
  simp at hN
  lift N to ℕ using hN
  specialize hclose N (by simp)
  simp [abs_of_nonneg (rpow_nonneg hx.le _)] at hclose
  specialize hbound N
  simp at hbound
  set qn:=(q' N:ℝ)
  have:x^(- |M|)≤x^qn:=by
    gcongr
    . exact h.le
    grind
  have:=le_trans this hclose
  rw [rpow_neg hx.le _,←neg_add,rpow_neg hx.le _] at this
  field_simp at this
  rw [rpow_add hx,rpow_one] at this
  field_simp at this
  linarith

/-- Proposition 6.7.3(b) -/
theorem Real.ratPow_add {x:ℝ} (hx: x > 0) (q r:ℝ) : rpow x (q+r) = rpow x q * rpow x r := by
  choose q' hq' using eq_lim_of_rat q
  choose r' hr' using eq_lim_of_rat r
  have hq'r' := tendsTo_add hq' hr'
  rw [add_coe] at hq'r'
  convert_to ((fun n ↦ ((q' n + r' n:ℚ):ℝ)):Sequence).TendsTo (q + r) at hq'r'
  . aesop
  have h1 := ratPow_continuous hx hq'
  have h2 := ratPow_continuous hx hr'
  rw [rpow_eq_lim_ratPow hx hq', rpow_eq_lim_ratPow hx hr', rpow_eq_lim_ratPow hx hq'r', ←(lim_mul h1 h2).2, mul_coe]
  rcongr n; rw [←rpow_add]; simp; linarith


/-- Proposition 6.7.3(b) / Exercise 6.7.1 -/
theorem Real.ratPow_ratPow {x:ℝ} (hx: x > 0) (q r:ℝ) : rpow (rpow x q) r = rpow x (q*r) := by
  choose q' hq' using eq_lim_of_rat q
  choose r' hr' using eq_lim_of_rat r
  have hq'r':=tendsTo_mul hq' hr'
  rw [
    mul_coe,
    show (fun n↦(q' n:ℝ)*(r' n):Sequence)=fun n↦((q' n*r' n:ℚ):ℝ) by
      ext n
      . rfl
      simp
  ] at hq'r'
  have:rpow x (q*r)/rpow (rpow x q) r=1:=by
    have hl:=ratPow_tendsto_rpow (ratPow_pos hx q) hr'
    have hr:=ratPow_tendsto_rpow hx hq'r'
    have hclose:=tendsTo_div hr hl (by have:=ratPow_pos (ratPow_pos hx q) r; linarith)
    rw [
      div_coe,
      show ((fun (n:ℕ)↦(x^((q' n*r' n:ℚ):ℝ))/(rpow x q^(r' n:ℝ))):Sequence)=fun n↦((x^(q' n:ℝ))/(rpow x q))^(r' n:ℝ) by
        congr
        ext n
        rw [Rat.cast_mul,rpow_mul hx.le,div_rpow (rpow_nonneg hx.le _) (ratPow_nonneg hx _)]
    ] at hclose
    by_contra
    apply tendsTo_unique _ this ⟨hclose,_⟩
    intro ε hε
    choose M hM hbound using bounded_of_convergent (Sequence.lim_eq.mp hr' |>.1)
    choose M' hM' using exists_nat_gt M
    have:M'>0:=by
      have:(M':ℝ)>0:=by linarith
      exact_mod_cast this
    set a:=((fun (n:ℕ)↦((x^(q' n:ℝ))/(rpow x q))):Sequence)
    have hrxq:=ratPow_pos hx q
    have ha:a.TendsTo 1:=by
      have:=ratPow_tendsto_rpow hx hq'
      have:=tendsTo_div this (lim_of_const (rpow x q)) (by linarith)
      rw [div_coe] at this
      field_simp at this
      exact this
    have hpow (n:ℕ): (a^(n+1)).TendsTo 1 := by
      induction n with
      | zero=>simp; exact ha
      | succ n ih=>
        rw [pow_succ]
        have:=tendsTo_mul ih ha
        simp at this
        exact this
    let μ:=M'-1
    have hμ:μ+1=M':=by simp [μ]; omega
    have hub:=hpow μ
    rw [hμ] at hub
    have hlb:=tendsTo_inv hub (by simp)
    simp at hlb
    specialize hub ε hε
    choose A hA hub using hub
    specialize hlb ε hε
    choose B hB hlb using hlb
    simp at hA hB
    lift A to ℕ using hA
    lift B to ℕ using hB
    let C:=max A B
    have hAC:A≤C:=by simp [C]
    have hBC:B≤C:=by simp [C]
    use C
    simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    simp at hn
    simp [hn,dist]
    have hubn:(a^M').m≤n:=by change 0≤_; simp
    have hAn:=le_trans hAC hn
    have hlbn:(a^M')⁻¹.m≤n:=by change 0≤_; simp
    have hBn:=le_trans hBC hn
    specialize hub n (by simp [hubn,hAn])
    specialize hlb n (by simp [hlbn,hBn])
    simp [hubn,hAn,hlbn,hBn,dist,a] at hub hlb
    set X:=x^(q' n:ℝ)/(rpow x q)
    have hX:X>0:=by
      simp [X]
      field_simp
      simp
      exact rpow_pos_of_pos hx _
    rw [show X^M'=X^(M':ℝ) by simp] at hub
    rw [
      show (X^M')⁻¹=X^(-M':ℝ) by
        rw [rpow_neg hX.le]
        simp
    ] at hlb
    specialize hbound n
    have hbound:=le_trans hbound hM'.le
    simp only [ge_iff_le, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, abs_le] at hbound
    set rn:=(r' n:ℝ)
    rw [abs_le] at hub hlb ⊢
    by_cases h1:X≥1
    . have:=rpow_le_rpow_of_exponent_le h1 hbound.1
      have:=rpow_le_rpow_of_exponent_le h1 hbound.2
      constructor
      . linarith
      linarith
    simp at h1
    have:=rpow_le_rpow_of_exponent_ge hX h1.le hbound.1
    have:=rpow_le_rpow_of_exponent_ge hX h1.le hbound.2
    constructor
    . linarith
    linarith
  have h:=ratPow_pos (ratPow_pos hx q) r
  field_simp at this
  exact this.symm

/-- Proposition 6.7.3(c) / Exercise 6.7.1 -/
theorem Real.ratPow_neg {x:ℝ} (hx: x > 0) (q:ℝ) : rpow x (-q) = 1 / rpow x q := by
  have:=ratPow_pos hx q
  field_simp
  rw [←ratPow_add hx]
  simp
  have:=lim_of_const (0:ℚ)
  have:=ratPow_tendsto_rpow hx this
  simp at this
  by_contra h
  exact tendsTo_unique _ h ⟨this,lim_of_const 1⟩

lemma Real.ratPow_gt_of_gt{x y:ℝ} (hx: x > 0) (hy: y > 0) {q:ℝ} (h: q > 0) : x > y → rpow x q > rpow y q := by
  intro hxy
  choose q' hq' using eq_lim_of_rat q
  have hxq:=ratPow_tendsto_rpow hx hq'
  have hyq:=ratPow_tendsto_rpow hy hq'
  have hclose:=tendsTo_div hxq hyq (by have:=ratPow_pos hy q; linarith)
  rw [
    div_coe,
    show (fun (n:ℕ)↦x^(q' n:ℝ)/(y^(q' n:ℝ)):Sequence)=fun n↦(x/y)^(q' n:ℝ) by
      congr
      ext n
      field_simp
      rw [←mul_rpow hy.le (by field_simp; simp; exact hx.le)]
      field_simp
  ] at hclose
  set z:=x/y
  have hz:z>1:=by simp [z]; field_simp; exact hxy
  set Z:=rpow x q/rpow y q
  have hZ:Z>1:=by
    specialize hq' (q/3) (by simp [h])
    choose n hn hq' using hq'
    simp at hn
    lift n to ℕ using hn
    have:z^(q/3:ℝ)>1^(q/3:ℝ):=by gcongr
    rw [one_rpow] at this
    specialize hclose (z^(q/3:ℝ)-1) (by linarith)
    choose N hN hclose using hclose
    simp at hN
    lift N to ℕ using hN
    set m:=max n N
    have hnm:n≤m:=by simp [m]
    have hNm:N≤m:=by simp [m]
    specialize hclose m (by simp [hNm])
    simp [hNm,dist] at hclose
    specialize hq' m (by simp [hnm])
    simp [hnm,dist] at hq'
    set qm:=(q' m:ℝ)
    rw [abs_le] at hq'
    have hqm:qm>q/3:=by linarith
    have hzqm:z^qm>1^qm:=by gcongr; linarith
    simp at hzqm
    by_contra hZ
    simp at hZ
    rw [abs_of_nonneg (by simp; linarith)] at hclose
    have:=rpow_lt_rpow_left_iff hz |>.mpr hqm
    linarith
  simp [Z] at hZ
  have:=ratPow_pos hy q
  field_simp at hZ
  exact hZ

/-- Proposition 6.7.3(d) / Exercise 6.7.1 -/
theorem Real.ratPow_mono {x y:ℝ} (hx: x > 0) (hy: y > 0) {q:ℝ} (h: q > 0) : x > y ↔ rpow x q > rpow y q := by
  constructor
  . exact ratPow_gt_of_gt hx hy h
  intro hxy
  choose q' hq' using eq_lim_of_rat q
  have hxq:=ratPow_tendsto_rpow hx hq'
  have hyq:=ratPow_tendsto_rpow hy hq'
  have hclose:=tendsTo_div hxq hyq (by have:=ratPow_pos hy q; linarith)
  rw [
    div_coe,
    show (fun (n:ℕ)↦x^(q' n:ℝ)/(y^(q' n:ℝ)):Sequence)=fun n↦(x/y)^(q' n:ℝ) by
      congr
      ext n
      field_simp
      rw [←mul_rpow hy.le (by field_simp; simp; exact hx.le)]
      field_simp
  ] at hclose
  set z:=x/y
  set Z:=rpow x q/rpow y q
  have hZ:Z>1:=by
    simp [Z]
    have:=ratPow_pos hy q
    field_simp
    exact hxy
  by_contra hxy
  simp at hxy
  have hz:z≤1:=by simp [z]; field_simp; exact hxy
  specialize hq' (q/2) (by linarith)
  choose n hn hq' using hq'
  specialize hclose ((Z-1)/2) (by linarith)
  choose N hN hclose using hclose
  simp at hn hN
  lift n to ℕ using hn
  lift N to ℕ using hN
  set m:=max n N
  have hnm:n≤m:=by simp [m]
  have hNm:N≤m:=by simp [m]
  specialize hq' m (by simp [hnm])
  simp [hnm,dist] at hq'
  specialize hclose m (by simp [hNm])
  simp [hNm,dist] at hclose
  set qm:=(q' m:ℝ)
  rw [abs_le] at hq'
  have hqm:qm>0:=by linarith
  have:z^qm≤1^qm:=by gcongr
  simp at this
  rw [abs_sub_comm,abs_of_nonneg (by linarith)] at hclose
  linarith

lemma Real.one_ratPow{x:ℝ}:rpow 1 x=1:=by
  choose x hx using eq_lim_of_rat x
  have:=ratPow_tendsto_rpow (show 1>0 by simp) hx
  simp at this
  by_contra h
  exact tendsTo_unique _ h ⟨this,lim_of_const 1⟩

lemma Real.ratPow_zero{x:ℝ} (hx0:x>0):rpow x 0=1:=by
  by_contra hne
  have:=ratPow_tendsto_rpow hx0 (lim_of_const (0:ℚ))
  simp at this
  exact tendsTo_unique _ hne ⟨this,lim_of_const 1⟩

/-- Proposition 6.7.3(e) (base greater than one) / Exercise 6.7.1 -/
theorem Real.ratPow_mono_of_gt_one {x:ℝ} (hx: x > 1) {q r:ℝ} : rpow x q > rpow x r ↔ q > r := by
  have hx0:x>0:=by linarith
  constructor
  . intro h
    have:rpow x q*(1/rpow x r)>1:=by
      have:=ratPow_pos hx0 r
      field_simp
      exact h
    rw [
      ←ratPow_neg hx0 r,←ratPow_add hx0,←sub_eq_add_neg
    ] at this
    by_contra hrq
    simp [le_iff_eq_or_lt] at hrq
    rcases hrq with heq|hlt
    . rw [heq] at this
      simp at this
      have:=ratPow_zero hx0
      linarith
    have hlt:r-q>0:=by simp [hlt]
    have:=ratPow_mono hx0 (show 1>0 by simp) hlt |>.mp hx
    rw [
      one_ratPow,
      show r-q=-(q-r) by ring,
      ratPow_neg hx0,
    ] at this
    field_simp at this
    linarith
  intro h
  have h:q-r>0:=by simp [h]
  have:=ratPow_mono hx0 (show 1>0 by simp) h |>.mp hx
  rw [
    one_ratPow,
    sub_eq_add_neg,
    ratPow_add hx0,
    ratPow_neg hx0 r,
    mul_div,
    mul_one
  ] at this
  have hxr:=ratPow_pos hx0 r
  field_simp at this
  exact this

/-- Proposition 6.7.3(e) (base less than one) / Exercise 6.7.1 -/
theorem Real.ratPow_mono_of_lt_one {x:ℝ} (hx0: 0 < x) (hx: x < 1) {q r:ℝ} : rpow x q > rpow x r ↔ q < r := by
  constructor
  . intro h
    have:rpow x q*(1/rpow x r)>1:=by
      have:=ratPow_pos hx0 r
      field_simp
      exact h
    rw [
      ←ratPow_neg hx0 r,←ratPow_add hx0,←sub_eq_add_neg
    ] at this
    by_contra hrq
    simp [le_iff_eq_or_lt] at hrq
    rcases hrq with heq|hlt
    . rw [heq] at this
      simp at this
      have:=ratPow_zero hx0
      linarith
    have hlt:q-r>0:=by simp [hlt]
    have:=ratPow_mono (show 1>0 by simp) hx0 hlt |>.mp hx
    rw [
      one_ratPow
    ] at this
    linarith
  intro h
  have h:r-q>0:=by simp [h]
  have:=ratPow_mono (show 1>0 by simp) hx0 h |>.mp hx
  rw [
    one_ratPow,
    sub_eq_add_neg,
    ratPow_add hx0,
    ratPow_neg hx0 q,
    mul_div,
    mul_one
  ] at this
  have hxq:=ratPow_pos hx0 q
  field_simp at this
  exact this

/-- Proposition 6.7.3(f) / Exercise 6.7.1 -/
theorem Real.ratPow_mul {x y:ℝ} (hx: x > 0) (hy: y > 0) (q:ℝ) : rpow (x*y) q = rpow x q * rpow y q := by
  choose q' hq' using eq_lim_of_rat q
  rw [rpow_eq_lim_ratPow (by nlinarith) hq',rpow_eq_lim_ratPow hx hq',rpow_eq_lim_ratPow hy hq',
    ←lim_mul (ratPow_continuous hx hq') (ratPow_continuous hy hq') |>.2,
    mul_coe
  ]
  congr
  ext n
  exact mul_rpow hx.le hy.le

end Chapter6
