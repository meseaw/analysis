import Mathlib.Tactic
import Analysis.Section_7_3
/-!
# Analysis I, Section 7.4: Rearrangement of series

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Rearrangement of non-negative or absolutely convergent series.
-/

namespace Chapter7

theorem Series.sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0) : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind

/-- Proposition 7.4.1 -/
theorem Series.converges_of_permute_nonneg {a:ℕ → ℝ} (ha: (a:Series).nonneg) (hconv: (a:Series).converges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n) : Series).converges ∧ (a:Series).sum = (fun n ↦ a (f n) : Series).sum := by
  -- This proof is written to follow the structure of the original text.
  set af : ℕ → ℝ := fun n ↦ a (f n)
  have haf : (af:Series).nonneg := by
    intro n; by_cases h : n ≥ 0 <;> simp [h, af]
    specialize ha (f n.toNat); grind
  set S := (a:Series).partial
  set T := (af:Series).partial
  have hSmono : Monotone S := Series.partial_of_nonneg ha
  have hTmono : Monotone T := Series.partial_of_nonneg haf
  set L := iSup S
  set L' := iSup T
  have hSBound : ∃ Q, ∀ N, S N ≤ Q := (converges_of_nonneg_iff ha).mp hconv
  suffices : (∃ Q, ∀ M, T M ≤ Q) ∧ L = L'
  . have Ssum : L = (a:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L]
      apply tendsto_atTop_isLUB hSmono (isLUB_csSup _ _)
      . use (S 0); aesop
      choose Q hQ using hSBound; use Q; simp [upperBounds, hQ]
    have Tsum : L' = (af:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L']
      apply tendsto_atTop_isLUB hTmono (isLUB_csSup _ _)
      . use (T 0); aesop
      choose Q hQ using this.1; use Q; simp [upperBounds, hQ]
    simp [←Ssum, ←Tsum, this.2, converges_of_nonneg_iff haf]
    convert this.1
  have hTL (M:ℤ) : T M ≤ L := by
    by_cases hM : M ≥ 0
    swap
    . have hM' : M < 0 := by linarith
      simp [T, Series.partial, hM']
      convert le_ciSup (f := S) ?_ (-1)
      simp [BddAbove, Set.Nonempty, upperBounds, hSBound]
    set Y := Finset.Iic M.toNat
    have hN : ∃ N, ∀ m ∈ Y, f m ≤ N := by
      use (Y.image f).sup id; intro m hm
      apply Finset.le_sup (f := id); grind
    choose N hN using hN
    calc
      _ = ∑ m ∈ Y, af m := by simp [T, Series.partial, af]; exact sum_eq_sum af hM
      _ = ∑ n ∈ f '' Y, a n := by symm; convert Finset.sum_image (by solve_by_elim [hf.injective]); simp
      _ ≤ ∑ n ∈ .Iic N, a n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro _ _; aesop
        intro i _ _; specialize ha i; aesop
      _ = S N := by simp [S, Series.partial]; symm; apply sum_eq_sum (N:=N) a; positivity
      _ ≤ L := by apply le_ciSup _ (N:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hSBound]
  have hTbound : ∃ Q, ∀ M, T M ≤ Q := by use L
  simp [hTbound]
  have hSL' (N:ℤ) : S N ≤ L' := by
    by_cases hN : N ≥ 0
    swap
    . have hN' : N < 0 := by linarith
      simp [S, Series.partial, hN']
      convert le_ciSup (f := T) ?_ (-1)
      simp [BddAbove, Set.Nonempty, upperBounds, hTbound]
    set X := Finset.Iic N.toNat
    have hM : ∃ M, ∀ n ∈ X, ∃ m, f m = n ∧ m ≤ M := by
      use (X.preimage f (Set.injOn_of_injective hf.1)).sup id
      intro n hn; choose m hm using hf.2 n
      refine ⟨ _, hm, ?_ ⟩
      apply Finset.le_sup (f := id)
      simp [Finset.mem_preimage, hm, hn]
    choose M hM using hM
    have sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0)
      : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind
    calc
      _ = ∑ n ∈ X, a n := by simp [S, sum_eq_sum, hN, X]
      _ = ∑ n ∈ ((Finset.Iic M).filter (f · ∈ X)).image f, a n := by
        congr; ext; simp; constructor
        . intro h; obtain ⟨ m, rfl, hm' ⟩ := hM _ h; use m
        rintro ⟨ _, ⟨ _, _⟩, rfl ⟩; simp_all
      _ ≤ ∑ m ∈ .Iic M, af m := by
        rw [Finset.sum_image (by solve_by_elim [hf.injective])]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        . aesop
        intro i _ _; specialize haf i; aesop
      _ = T M := by simp [T, Series.partial, af]; symm; apply sum_eq_sum af; positivity
      _ ≤ L' := by apply le_ciSup _ (M:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hTbound]
  linarith [ciSup_le hSL', ciSup_le hTL]

/-- Example 7.4.2 -/
theorem Series.zeta_2_converges : (fun n:ℕ ↦ 1/(n+1:ℝ)^2 : Series).converges := by
  set a:=fun n:ℕ ↦ 1/(n+1:ℝ)^2
  have:=converges_qseries 2 (by simp) |>.mpr (by simp)
  choose L hL using this
  have:=shift hL (-1)
  simp at this
  rw [
    show (mk' fun n ↦ if (0:ℤ) ≤ ↑n then ((↑↑n + 1) ^ 2)⁻¹ else 0)=a by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [a]
      simp [hn],
  ] at this
  use L

theorem Series.permuted_zeta_2_converges :
  (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).converges := by
  set b:=fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2
  have ha:=zeta_2_converges
  set a:=fun n:ℕ ↦ 1/(n+1:ℝ)^2
  let f:=fun n↦if Even n then (n+1) else (n-1)
  have:=converges_of_permute_nonneg (a:=a) (by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [a]
      exact pow_nonneg (by linarith) _
    simp [hn]
  ) ha (f:=f) (by
    constructor
    . intro i j hij
      simp [f] at hij
      grind
    intro j
    by_cases hj:Even j
    . use j+1
      simp [f]
      grind
    simp at hj
    use j-1
    simp [f]
    grind
  )
  rw [
    show (fun n↦a (f n):Series)=b by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [a,f,b]
        by_cases h:Even n
        . simp [h]
          ring
        simp [h]
        simp at h
        have:n≥1:=by grind
        simp [this]
      simp [hn],
  ] at this
  exact this.1

theorem Series.permuted_zeta_2_eq_zeta_2 :
  (fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2 : Series).sum = (fun n:ℕ ↦ 1/(n+1:ℝ)^2 : Series).sum := by
  set b:=fun n:ℕ ↦ if Even n then 1/(n+2:ℝ)^2 else 1/(n:ℝ)^2
  have ha:=zeta_2_converges
  set a:=fun n:ℕ ↦ 1/(n+1:ℝ)^2
  let f:=fun n↦if Even n then (n+1) else (n-1)
  have:=converges_of_permute_nonneg (a:=a) (by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [a]
      exact pow_nonneg (by linarith) _
    simp [hn]
  ) ha (f:=f) (by
    constructor
    . intro i j hij
      simp [f] at hij
      grind
    intro j
    by_cases hj:Even j
    . use j+1
      simp [f]
      grind
    simp at hj
    use j-1
    simp [f]
    grind
  )
  rw [
    show (fun n↦a (f n):Series)=b by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [a,f,b]
        by_cases h:Even n
        . simp [h]
          ring
        simp [h]
        simp at h
        have:n≥1:=by grind
        simp [this]
      simp [hn],
  ] at this
  exact this.2.symm

/-- Proposition 7.4.3 (Rearrangement of series) -/
theorem Series.absConverges_of_permute {a:ℕ → ℝ} (ha : (a:Series).absConverges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n):Series).absConverges  ∧ (a:Series).sum = (fun n ↦ a (f n) : Series).sum := by
  -- This proof is written to follow the structure of the original text.
  set L := (a:Series).abs.sum
  have hconv := converges_of_absConverges ha
  unfold absConverges at ha
  have habs : (fun n ↦ |a (f n)| : Series).converges ∧ L = (fun n ↦ |a (f n)| : Series).sum := by
    convert converges_of_permute_nonneg (a := fun n ↦ |a n|) _ _ hf using 3
    . simp; ext n; by_cases n ≥ 0 <;> grind
    . intro n; by_cases h: n ≥ 0 <;> simp [h]
    convert ha with n; by_cases n ≥ 0 <;> grind
  set L' := (a:Series).sum
  set af : ℕ → ℝ := fun n ↦ a (f n)
  suffices : (af:Series).convergesTo L'
  . simp [sum_of_converges this, absConverges]
    convert habs.1 with n; by_cases n ≥ 0 <;> grind
  simp [convergesTo, LinearOrderedAddCommGroup.tendsto_nhds]
  intro ε hε
  rw [converges_iff_tail_decay] at ha
  choose N₁ hN₁ ha using ha _ (half_pos hε); simp at hN₁
  have : ∃ N ≥ N₁, |(a:Series).partial N - L'| < ε/2 := by
    apply convergesTo_sum at hconv
    simp [convergesTo, LinearOrderedAddCommGroup.tendsto_nhds] at hconv
    choose N hN using hconv _ (half_pos hε)
    use max N N₁, (by grind); apply hN; grind
  choose N hN hN2 using this
  have hNpos : N ≥ 0 := by linarith
  let finv : ℕ → ℕ := Function.invFun f
  have : ∃ M, ∀ n ≤ N.toNat, finv n ≤ M := by
    use ((Finset.Iic (N.toNat)).image finv).sup id
    intro n hn
    apply Finset.le_sup (f := id); simp [Finset.mem_image]; use n, hn; rfl
  choose M hM using this; use M; intro M' hM'
  have hM'_pos : M' ≥ 0 := by linarith
  have why : (Finset.Iic M'.toNat).image f ⊇ .Iic N.toNat := by
    intro i hi
    simp at hi
    rw [Finset.mem_image]
    simp
    specialize hM i hi
    use finv i
    constructor
    . omega
    simp [finv]
    exact Function.invFun_eq (hf.surjective _)
  set X : Finset ℕ := (Finset.Iic M'.toNat).image f \ .Iic N.toNat
  have claim : ∑ m ∈ .Iic M'.toNat, a (f m) = ∑ n ∈ .Iic N.toNat, a n + ∑ n ∈ X, a n := calc
    _ = ∑ n ∈ (Finset.Iic M'.toNat).image f , a n := by
      symm; apply Finset.sum_image; solve_by_elim [hf.1]
    _ = _ := by
      convert Finset.sum_union _ using 2
      . simp [X, why]
      . infer_instance
      rw [Finset.disjoint_right]; intro n hn; simp only [X, Finset.mem_sdiff] at hn; tauto
  choose q' hq using X.bddAbove
  set q := max q' N.toNat
  have why2 : X ⊆ Finset.Icc (N.toNat+1) q := by
    intro i hi
    simp
    constructor
    . simp [X] at hi
      exact hi.2
    apply le_trans _ (show q'≤q by simp [q])
    exact hq (by
      simp [hi]
    )
  have claim2 : |∑ n ∈ X, a n| ≤ ε/2 := calc
    _ ≤ ∑ n ∈ X, |a n| := X.abs_sum_le_sum_abs a
    _ ≤ ∑ n ∈ .Icc (N.toNat+1) q, |a n| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg why2; simp
    _ ≤ ε/2 := by
      convert ha (N.toNat+1) _ q _ <;> try omega
      simp [hNpos]; rw [abs_of_nonneg (by positivity)]; symm
      convert Finset.sum_image (g := fun (n:ℕ) ↦ (n:ℤ)) (by simp) using 2
      ext x; simp; constructor
      . intro ⟨ _, _ ⟩; use x.toNat; omega
      grind
  calc
    _ ≤ |(af:Series).partial M' - (a:Series).partial N| + |(a:Series).partial N - L'| := abs_sub_le _ _ _
    _ < |(af:Series).partial M' - (a:Series).partial N| + ε/2 := by gcongr
    _ ≤ ε/2 + ε/2 := by
      gcongr; convert claim2
      simp [Series.partial, sum_eq_sum _ hM'_pos, sum_eq_sum _ hNpos]; grind
    _ = ε := by ring


/-- Example 7.4.4 -/
noncomputable abbrev Series.a_7_4_4 : ℕ → ℝ := fun n ↦ (-1:ℝ)^n / (n+2)

theorem Series.ex_7_4_4_conv : (a_7_4_4 : Series).converges := by
  let a:{n//n≥(0:ℤ)}→ℝ:=fun n↦1/(n+2)
  have:=converges_of_alternating (a:=a) (by
    intro n
    simp [a]
    have:0≤(n:ℤ)+2:=by omega
    exact_mod_cast this
  ) (by
    intro i j hij
    simp [a]
    have:0<(j:ℤ)+2:=by omega
    have:(0:ℝ)<(j:ℤ)+2:=mod_cast this
    field_simp
    have:0<(i:ℤ)+2:=by omega
    have:(0:ℝ)<(i:ℤ)+2:=mod_cast this
    field_simp
    simp [hij]
  ) |>.mpr (by
    haveI:Nonempty {n//n≥(0:ℤ)}:=by use 0
    rw [Metric.tendsto_atTop]
    intro ε hε
    choose N hN using exists_nat_gt (1/ε)
    use ⟨N,by omega⟩
    intro n hn
    simp at hn
    simp [a]
    have:0<(n:ℤ)+2:=by omega
    have:(0:ℝ)<(n:ℤ)+2:=mod_cast this
    rw [abs_of_nonneg this.le]
    field_simp at hN ⊢
    have:(N:ℝ)≤(n:ℤ):=mod_cast hn
    nlinarith
  )
  rw [
    show (mk' fun n↦(-1)^(n:ℤ)*a n)=a_7_4_4 by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [a_7_4_4,a]
        field_simp
      simp [hn],
  ] at this
  exact this

theorem Series.ex_7_4_4_sum : (a_7_4_4 : Series).sum > 0 := by
  have ha:=ex_7_4_4_conv
  set a:=(a_7_4_4:Series)
  have ham:a.m=0:=by rfl
  have hpair:∀n:ℕ,Even n→a.seq n+a.seq (n+1)>0:=by
    intro n hn
    simp [a,show (0:ℤ)≤n+1 by omega]
    simp [a_7_4_4,hn]
    field_simp
    simp
  have hIcc(n:ℕ):∑ i∈Finset.Icc (n:ℤ) (n+1),a.seq i=a.seq n+a.seq (n+1):=by
    rw [
      show Finset.Icc (n:ℤ) (n+1)=Finset.Icc (n:ℤ) n∪Finset.Icc (n+1) (n+1) by
        ext i
        simp
        omega,
    ]
    simp
  have hsuba:∀n:ℕ,∑ i∈Finset.Icc (2:ℤ) (2+2*n+1),a.seq i>0:=by
    intro n
    induction n with
    | zero=>
      simp
      have:=hIcc 2
      simp at this
      rw [this]
      simp
      specialize hpair 2 (by simp)
      simp at hpair
      exact hpair
    | succ n ih=>
      simp
      rw [
        show Finset.Icc (2:ℤ) (2+2*(n+1)+1)=Finset.Icc (2:ℤ) (2+2*n+1)∪Finset.Icc (2+2*(n+1)) (2+2*(n+1)+1) by
          ext i
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
      ]
      have:=hIcc (2+2*(n+1))
      simp at this
      rw [this]
      apply lt_trans ih _
      simp
      specialize hpair (2+2*(n+1)) (by use n+2; ring)
      simp at hpair
      exact hpair
  have hp:∀n:ℕ,a.partial (2+n)>a.partial 1:=by
    intro n
    by_cases hn:Odd n
    . choose i hi using hn
      rw [hi]
      simp [←add_assoc,Series.partial,ham]
      rw [
        show Finset.Icc (0:ℤ) (2+2*i+1)=Finset.Icc (0:ℤ) 1∪Finset.Icc (2:ℤ) (2+2*i+1) by
          ext i
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
      ]
      simp
      exact hsuba _
    simp at hn
    simp [Series.partial,ham]
    rw [
      show Finset.Icc (0:ℤ) (2+n)=Finset.Icc (0:ℤ) (n+1)∪Finset.Icc (n+2) (n+2) by
        ext i
        simp
        omega,
    ]
    simp
    have:=hn.add_one
    choose i hi using this
    rw [
      show (n+1:ℤ)=(n+1:ℕ) by simp,
      hi
    ]
    simp
    rw [
      show Finset.Icc (0:ℤ) (2*i+1)=Finset.Icc (0:ℤ) 1∪Finset.Icc (2:ℤ) (2*i+1) by
        ext i
        simp
        omega,
      Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro i hil hir
        simp at hil hir
        omega
      ),
      add_comm,
      add_assoc
    ]
    simp
    have hn2:a.seq (n+2)>0:=by
      simp [a,show (0:ℤ)≤n+2 by omega,show (n+2:ℤ).toNat=n+2 by omega]
      have:Even (n+2):=by
        choose i hi using hn
        rw [hi]
        use i+1
        ring
      simp [a_7_4_4,this]
      linarith
    by_cases h0:i=0
    . simp [h0,hn2]
    specialize hsuba (i-1)
    rw [
      Nat.cast_sub (by omega),
      Nat.cast_one,
      show 2+2*(i-1:ℤ)+1=2*i+1 by ring
    ] at hsuba
    nlinarith
  have:a.sum≥a.partial 1:=by
    choose L hL using ha
    rw [sum_of_converges hL]
    by_contra h
    simp at h
    simp [convergesTo] at hL
    rw [Metric.tendsto_atTop] at hL
    specialize hL (a.partial 1-L) (by simp [h])
    choose N hN using hL
    specialize hN (max 2 N) (by simp)
    simp [dist,abs_lt] at hN
    specialize hp ((max 2 N)-2).toNat
    simp at hp
    linarith
  apply lt_of_lt_of_le _ this
  simp [Series.partial,ham]
  specialize hIcc 0
  simp at hIcc
  rw [hIcc]
  specialize hpair 0 (by simp)
  simp at hpair
  exact hpair

abbrev Series.f_7_4_4 : ℕ → ℕ := fun n ↦ if n % 3 = 0 then 2 * (n/3) else 4 * (n/3) + 2 * (n % 3) - 1

theorem Series.f_7_4_4_bij : Function.Bijective f_7_4_4 := by
  constructor
  . intro i j hij
    simp [f_7_4_4] at hij
    grind
  intro j
  simp [f_7_4_4]
  by_cases h:Even j
  . choose i hji using h
    use i*3
    simp [hji]
    ring
  simp at h
  choose i hji using h
  --2*(a/3)+(a%3)=i+1
  by_cases hi:Even i
  . choose k hik using hi
    use (3*k+1)
    simp
    omega
  simp at hi
  choose k hik using hi
  use (3*k+2)
  simp
  omega

noncomputable abbrev Series.af:ℕ→ℝ:=fun n↦a_7_4_4 (f_7_4_4 n)
noncomputable abbrev Series.tri:ℕ→ℝ:=fun n↦-2/((4*n+3)*(4*n+4)*(4*n+5))

lemma Series.af_triple{n:ℕ} (hx:n%3=0):
  (af:Series).partial (n+2)-(af:Series).partial (n-1)
  =tri (n/3):=by
  simp [Series.partial]
  rw [
    show Finset.Icc (0:ℤ) (n+2)=Finset.Icc (0:ℤ) (n-1)∪Finset.Icc n (n+2) by
      ext i
      simp
      omega,
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro i hil hir
      simp at hil hir
      omega
    ),
    show Finset.Icc (n:ℤ) (n+2)=Finset.Icc (n:ℤ) (n)∪Finset.Icc (n+1) (n+2) by
      ext i
      simp
      omega,
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro i hil hir
      simp at hil hir
      omega
    ),
    show Finset.Icc (n+1:ℤ) (n+2)=Finset.Icc (n+1:ℤ) (n+1)∪Finset.Icc (n+2) (n+2) by
      ext i
      simp
      omega,
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro i hil hir
      simp at hil hir
      omega
    ),
  ]
  simp [
    show (0:ℤ)≤n+1 by omega,
    show (0:ℤ)≤n+2 by omega,
    show (n+2:ℤ).toNat=n+2 by omega,
  ]
  simp [af,f_7_4_4,hx,
    show (n+1)%3=1 by omega,
    show (n+2)%3=2 by omega,
    show (n+1)/3=n/3 by omega,
    show (n+2)/3=n/3 by omega,
  ]
  set n':=n/3
  simp [a_7_4_4,
    show Odd (4*n'+1) by use 2*n'; ring,
    show Odd (4*n'+3) by use 2*n'+1; ring,
  ]
  field_simp
  ring

lemma Series.af_partial_triple(n:ℕ):(tri:Series).partial n=(af:Series).partial (3*n+2):=by
  induction n with
  | zero=>
    simp
    rw [
      show (tri:Series).partial 0=tri 0 by simp [Series.partial],
    ]
    have:=Series.af_triple (n:=0) (by omega)
    simp at this
    rw [
      this.symm
    ]
    simp [Series.partial]
  | succ n ih=>
    simp
    rw [
      partial_succ _ (by simp),
      ih,
    ]
    simp [show 0≤(n+1:ℤ) by omega]
    have:=Series.af_triple (n:=3*(n+1)) (by omega)
    simp at this
    rw [
      this.symm,
      show 3*(n+1:ℤ)-1=3*n+2 by ring,
    ]
    simp

lemma Series.af_partial_0(n:ℕ):(af:Series).partial (3*n+3)=(tri:Series).partial n+1/(2*n+4):=by
  rw [
    show (3*n+3:ℤ)=3*n+2+1 by ring,
    show (af:Series).partial (3*n+2+1)=(af:Series).partial (3*n+2)+af (3*n+3) by
      rw [partial_succ _ (by simp; omega)]
      simp [show (0:ℤ)≤3*n+2+1 by omega,show (3*n+2+1:ℤ).toNat=3*n+2+1 by omega],
    Series.af_partial_triple,
  ]
  simp [af,f_7_4_4,a_7_4_4]
  field_simp
  ring_nf

lemma Series.af_partial_1(n:ℕ):(af:Series).partial (3*n+1)=(tri:Series).partial n+1/(4*n+5):=by
  rw [
    Series.af_partial_triple,
    show (3*n+2:ℤ)=3*n+1+1 by ring,
    show (af:Series).partial (3*n+1+1)=(af:Series).partial (3*n+1)+af (3*n+2) by
      rw [partial_succ _ (by simp; omega)]
      simp [show (0:ℤ)≤3*n+1+1 by omega,show (3*n+1+1:ℤ).toNat=3*n+1+1 by omega],
    add_assoc,
  ]
  simp
  simp [af,f_7_4_4,
    show 4*((3*n+2)/3)+3=4*n+3 by omega,
  ]
  simp [a_7_4_4,show Odd (4*n+3) by use 2*n+1; ring,]
  field_simp
  ring

lemma Series.tri_conv:(tri:Series).converges:=by
  have ht:=zeta_2_converges
  set t:=fun n:ℕ ↦ 1/(n+1:ℝ)^2
  have:=converges_of_le (s:=tri) (t:=t) rfl (by
    intro n hn
    simp at hn
    lift n to ℕ using hn
    simp [t,tri]
    rw [abs_of_nonpos (by field_simp; linarith),neg_div,neg_neg]
    field_simp
    ring_nf
    nlinarith
  ) ht
  exact converges_of_absConverges this.1

lemma Series.af_conv_tri:(af:Series).convergesTo (tri:Series).sum:=by
  choose L hL using tri_conv
  rw [sum_of_converges hL]
  simp [convergesTo] at hL ⊢
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL (ε/2) (by simp [hε])
  choose N hN using hL
  choose n hn using exists_nat_gt (2/ε)
  let n':=max n N.toNat
  use 3*n'+2
  intro i hi
  lift i to ℕ using by omega
  by_cases h2:i%3=2
  . let j:=(i-2)/3
    have hij:(i:ℤ)=3*j+2:=by omega
    rw [hij]
    rw [←af_partial_triple]
    specialize hN j (by omega)
    linarith
  by_cases h0:i%3=0
  . let j:=(i-3)/3
    have:j≥n:=by omega
    have:(j:ℝ)≥n:=mod_cast this
    have hij:(i:ℤ)=3*j+3:=by omega
    rw [hij,af_partial_0]
    specialize hN j (by omega)
    simp [dist,abs_lt] at hN ⊢
    rw [show ε=ε/2+ε/2 by ring]
    constructor
    . apply lt_of_lt_of_le hN.1
      rw [add_assoc]
      simp
      rw [add_comm,add_assoc]
      simp
      field_simp at hn ⊢
      simp
      nlinarith
    rw [←sub_lt_iff_lt_add]
    apply lt_of_le_of_lt _ hN.2
    rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-L),←add_assoc]
    simp
    field_simp at hn ⊢
    apply le_trans hn.le
    nlinarith
  let j:=(i-1)/3
  have:j≥n:=by omega
  have:(j:ℝ)≥n:=mod_cast this
  rw [
    show (i:ℤ)=3*j+1 by omega,
    af_partial_1,
  ]
  specialize hN j (by omega)
  simp [dist,abs_lt] at hN ⊢
  rw [show ε=ε/2+ε/2 by ring]
  constructor
  . apply lt_of_lt_of_le hN.1
    rw [add_assoc]
    simp
    rw [add_comm,add_assoc]
    simp
    field_simp
    simp
    nlinarith
  rw [←sub_lt_iff_lt_add]
  apply lt_of_le_of_lt _ hN.2
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-L),←add_assoc]
  simp
  field_simp at hn ⊢
  apply le_trans hn.le
  nlinarith

theorem Series.ex_7_4_4'_conv : (fun n ↦ a_7_4_4 (f_7_4_4 n) :Series).converges := by
  change (af:Series).converges
  use (tri:Series).sum
  exact af_conv_tri

theorem Series.ex_7_4_4'_sum : (fun n ↦ a_7_4_4 (f_7_4_4 n) :Series).sum < 0 := by
  rw [sum_of_converges af_conv_tri]
  choose L hL using tri_conv
  rw [sum_of_converges hL]
  simp [convergesTo] at hL
  rw [Metric.tendsto_atTop] at hL
  by_contra h
  simp at h
  have h0:tri 0<0:=by
    simp [tri]
    field_simp
    simp
  specialize hL (L-tri 0) (by linarith)
  choose N hN using hL
  let n:=max 0 N
  specialize hN n (by simp [n])
  simp [dist,abs_lt] at hN
  have:(tri:Series).partial n≤tri 0:=by
    simp [Series.partial]
    rw [
      show Finset.Icc (0:ℤ) n=Finset.Icc (0:ℤ) 0∪Finset.Icc 1 n by
        ext i
        simp
        omega,
      Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro i hil hir
        simp at hil hir
        omega
      ),
    ]
    simp
    apply Finset.sum_nonpos
    intro i hi
    simp at hi
    lift i to ℕ using by omega
    simp [tri]
    field_simp
    simp
  linarith

/-- Exercise 7.4.1 -/
theorem Series.absConverges_of_subseries {a:ℕ → ℝ} (ha: (a:Series).absConverges) {f: ℕ → ℕ} (hf: StrictMono f) :
  (fun n ↦ a (f n):Series).absConverges := by
  simp [absConverges] at ha ⊢
  set b:=(a:Series).abs
  set c:=(fun n↦a (f n):Series).abs
  have hbm:b.m=0:=rfl
  have hcm:c.m=0:=rfl
  have hb:b.nonneg:=by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [b]
    simp [b,hn]
  have hc:c.nonneg:=by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [c]
    simp [c,hn]
  apply converges_of_nonneg_iff hc |>.mpr
  use b.sum
  intro N
  by_cases hN:0≤N
  . lift N to ℕ using hN
    apply le_trans _ (partial_le_sum_of_nonneg hb ha (f N))
    induction N with
    | zero=>
      simp
      rw [
        show c.partial 0= |a (f 0)| by
          simp [Series.partial,c],
      ]
      simp [Series.partial,hbm]
      rw [
        show Finset.Icc (0:ℤ) (f 0)=Finset.Icc (0:ℤ) ((f 0)-1)∪Finset.Icc (f 0) (f 0) by
          ext i
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
      ]
      simp
      rw [
        show b.seq (f 0)= |a (f 0)| by simp [b],
      ]
      simp
      apply Finset.sum_nonneg
      intro i hi
      exact hb _
    | succ n ih=>
      simp
      rw [
        partial_succ _ (by omega),
        ←le_sub_iff_add_le,
      ]
      apply ih.trans
      simp [Series.partial]
      specialize hf (show n<n+1 by omega)
      rw [
        hbm,
        show Finset.Icc (0:ℤ) (f (n+1))=Finset.Icc (0:ℤ) (f n)∪Finset.Icc ((f n)+1) (f (n+1)) by
          ext i
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
        sub_eq_add_neg,
        add_assoc
      ]
      simp
      rw [
        show Finset.Icc (((f n)+1):ℤ) (f (n+1))=Finset.Icc (((f n)+1):ℤ) ((f (n+1))-1)∪Finset.Icc (f (n+1)) (f (n+1)) by
          ext i
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
      ]
      simp
      rw [
        show c.seq (n+1)=b.seq (f (n+1)) by
          simp [c,b,show 0≤(n+1:ℤ) by omega],
      ]
      simp
      apply Finset.sum_nonneg
      intro i hi
      exact hb _
  simp at hN
  simp [Series.partial,hcm,hN]
  apply le_trans _ (partial_le_sum_of_nonneg hb ha 0)
  simp [Series.partial,hbm]
  exact hb _

/--
{given -show}`n : ℕ`
Exercise 7.4.2 : reprove Proposition 7.4.3 using Proposition 7.4.1, Proposition 7.2.14,
and expressing {lean}`a n` as the difference of {lean}`a n + |a n|` and {lean}`|a n|`.
-/
theorem Series.absConverges_of_permute' {a:ℕ → ℝ} (ha : (a:Series).absConverges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n):Series).absConverges  ∧ (a:Series).sum = (fun n ↦ a (f n):Series).sum := by
  have hb:=ha
  simp [absConverges] at hb ⊢
  let b:ℕ→ℝ:=fun n↦|a n|
  rw [
    show (a:Series).abs=b by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [b]
      simp [hn],
  ] at hb
  rw [
    show (fun n↦a (f n):Series).abs=fun n↦b (f n) by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [b]
      simp [hn],
  ]
  have hbf:=converges_of_permute_nonneg (by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [b]
    simp [hn]
  ) hb hf
  refine ⟨hbf.1,?_⟩
  choose A hA using converges_of_absConverges ha
  rw [sum_of_converges hA]
  choose B hB using hb
  rw [sum_of_converges hB] at hbf
  choose B' hB' using hbf.1
  rw [sum_of_converges hB'] at hbf
  rw [hbf.2.symm] at hB'
  have hAB:=hA.add hB
  rw [add_coe] at hAB
  set ab:ℕ→ℝ:=fun n↦a n+b n
  have habf:=converges_of_permute_nonneg (a:=ab) (by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp [ab,b]
      grind
    simp [hn]
  ) (by use A+B) hf
  rw [sum_of_converges hAB] at habf
  choose C hC using habf.1
  rw [sum_of_converges hC] at habf
  rw [habf.2.symm] at hC
  have:=hC.sub hB'
  set abf:ℕ→ℝ:=fun n↦ab (f n)
  set bf:ℕ→ℝ:=fun n↦b (f n)
  rw [
    sub_coe,
    show (fun n↦abf n-bf n:Series)=fun n↦a (f n) by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [abf,ab,bf]
      simp [hn],
  ] at this
  simp at this
  rw [sum_of_converges this]

end Chapter7
