import Mathlib.Tactic
import Analysis.Section_7_2
import Analysis.Section_7_3
import Analysis.Section_7_4
import Analysis.Section_8_1

/-!
# Analysis I, Section 8.2: Summation on infinite sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Absolute convergence and summation on countably infinite or general sets.
- Connections with Mathlib's {name}`Summable` and {name}`tsum`.
- The Riemann rearrangement theorem.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

After this section, the summation notation developed here will be deprecated in favor of Mathlib's API for {name}`Summable` and {name}`tsum`.

-/

namespace Chapter8
open Chapter7 Chapter7.Series Finset Function Filter

/-- Definition 8.2.1 (Series on countable sets).  Note that with this definition, functions defined
on finite sets will not be absolutely convergent; one should use {lit}`AbsConvergent'` instead for such
cases. -/
abbrev AbsConvergent {X:Type} (f: X → ℝ) : Prop := ∃ g: ℕ → X, Bijective g ∧ (f ∘ g: Series).absConverges

theorem AbsConvergent.mk {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hfg: (f ∘ g:Series).absConverges) : AbsConvergent f := by use g

open Classical in
/-- The definition has been chosen to give a sensible value when {name}`X` is finite, even though
{name}`AbsConvergent` is by definition false in this context. -/
noncomputable abbrev Sum {X:Type} (f: X → ℝ) : ℝ := if h: AbsConvergent f then (f ∘ h.choose:Series).sum else
  if _hX: Finite X then (∑ x ∈ @univ X (Fintype.ofFinite X), f x) else 0

theorem Sum.of_finite {X:Type} [hX:Finite X] (f:X → ℝ) : Sum f = ∑ x ∈ @Finset.univ X (Fintype.ofFinite X), f x := by
  have : ¬ AbsConvergent f := by
    by_contra!; choose g hg _ using this
    rw [←hg.finite_iff, ←not_infinite_iff_finite] at hX; apply hX; infer_instance
  simp [Sum, this, hX]

theorem AbsConvergent.comp {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hf: AbsConvergent f) : (f ∘ g:Series).absConverges := by
  choose g' hbij hconv using hf
  choose g'_inv hleft hright using bijective_iff_has_inverse.mp hbij
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  convert (absConverges_of_permute hconv hG).1 using 4 with n
  simp [hright (g n.toNat)]

theorem Sum.eq {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hfg: (f ∘ g:Series).absConverges) : (f ∘ g:Series).convergesTo (Sum f) := by
  have : AbsConvergent f := .mk h hfg
  simp [Sum, this]
  choose hbij hconv using this.choose_spec
  set g' := this.choose
  choose g'_inv hleft hright using bijective_iff_has_inverse.mp hbij
  convert convergesTo_sum (converges_of_absConverges hfg) using 1
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  convert (absConverges_of_permute hconv hG).2 using 4 with _ n
  by_cases hn : n ≥ 0 <;> simp [hn, hright (g n.toNat)]

theorem Sum.of_comp {X Y:Type} {f:X → ℝ} (h: AbsConvergent f) {g: Y → X} (hbij: Bijective g) : AbsConvergent (f ∘ g) ∧ Sum f = Sum (f ∘ g) := by
  choose g' hbij' hconv' using h
  choose g_inv hleft hright using bijective_iff_has_inverse.mp hbij
  have hbij_g_inv_g' : Bijective (g_inv ∘ g') := .comp ⟨hright.injective, hleft.surjective⟩ hbij'
  have hident : (f ∘ g) ∘ g_inv ∘ g' = f ∘ g' := by ext n; simp [hright (g' n)]
  refine ⟨ ⟨ g_inv ∘ g', ⟨ hbij_g_inv_g', by convert hconv' ⟩ ⟩, ?_ ⟩
  have h := eq (f := f ∘ g) hbij_g_inv_g' (by convert hconv')
  rw [hident] at h
  solve_by_elim [convergesTo_uniq, eq]

@[simp]
theorem Finset.Icc_eq_cast (N:ℕ) : Icc 0 (N:ℤ) = map Nat.castEmbedding (.Icc 0 N) := by
  ext n; simp; constructor
  . intro ⟨ hn, _ ⟩; lift n to ℕ using hn; use n; simp_all
  rintro ⟨ _, ⟨ _, rfl ⟩ ⟩; simp_all

theorem Finset.Icc_empty {N:ℤ} (h: ¬ N ≥ 0) : Icc 0 N = ∅ := by
  ext; simp; intros; contrapose! h; linarith

/-- Theorem 8.2.2, preliminary version.  The arguments here are rearranged slightly from the text. -/
theorem sum_of_sum_of_AbsConvergent_nonneg {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) (hpos: ∀ n m, 0 ≤ f (n, m)) :
  (∀ n, ((fun m ↦ f (n, m)):Series).converges) ∧
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set L := Sum f
  set a : ℕ → Series := fun n ↦ ((fun m ↦ f (n, m)):Series)
  have hLpos : 0 ≤ L := by
    simp [L, Sum, hf]; apply sum_of_nonneg; intro n; by_cases h: n ≥ 0 <;> simp [h]; grind
  have hfinsum (X: Finset (ℕ × ℕ)) : ∑ p ∈ X, f p ≤ L := by
    choose g hg using CountablyInfinite.prod_nat
    have g:=Equiv.ofBijective _ hg
    have hf':=Sum.eq g.symm.bijective (AbsConvergent.comp g.symm.bijective hf)
    set f':=(fun n↦(f∘g.symm) n:Series)
    have:=Finset.sum_image (s:=X) (g:=g) (f:=(f∘g.symm)) (by
      intro p hp q hq hpq
      apply g.injective at hpq
      exact hpq
    )
    rw [
      show (fun p↦(f∘g.symm) (g p))=fun p↦f p by
        ext p
        simp,
    ] at this
    rw [←this]
    by_cases h:IsEmpty <|image g X
    . have:=Finset.isEmpty_coe_sort.mp h
      rw [this]
      simp [hLpos]
    let M:=(image g X).max' (by
      rw [nonempty_def]
      simp at h ⊢
      exact h
    )
    have hf'pos:f'.nonneg:=by
      intro n
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [f']
        exact hpos (g.symm n).1 (g.symm n).2
      simp [f',hn]
    have:=partial_le_sum_of_nonneg (s:=f') hf'pos (by
      use Sum f
    ) M
    rw [sum_of_converges hf'] at this
    apply le_trans _ this
    change ∑ i∈image g X,f'.seq i≤_
    simp only [Series.partial,show f'.m=0 by rfl]
    rw [
      show ∑ x∈Icc (0:ℤ) M,f'.seq x=∑ i∈range (M+1),f'.seq i by
        rw [Int.Icc_eq_finset_map]
        simp,
    ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ↦f'.seq i) (s:=image g X) (t:=range (M+1)) (by
      intro i hi
      simp at hi ⊢
      exact Finset.le_max' (image g X) i (by
        simp [hi]
      )
    ) (by
      intro i _ _
      simp [f']
      exact hpos (g.symm i).1 (g.symm i).2
    )
  have hfinsum' (n M:ℕ) : (a n).partial M ≤ L := by
    simp [a, Series.partial, Finset.Icc_eq_cast]
    convert_to ∑ x ∈ .map (Embedding.sectR n ℕ) (.Icc 0 M), f x ≤ L
    . simp
    solve_by_elim
  have hnon (n:ℕ) : (a n).nonneg := by
    simp [a, nonneg]; intro m; split_ifs <;> simp [hpos]
  have hconv (n:ℕ) : (a n).converges := by
    rw [converges_of_nonneg_iff (hnon n)]
    use L; intro N; by_cases h: N ≥ 0
    . lift N to ℕ using h; solve_by_elim
    rw [partial_of_lt (by simp [a]; linarith)]; simp [hLpos]
  have (N M:ℤ) : ∑ n ∈ Icc 0 N, (a n.toNat).partial M ≤ L := by
    by_cases hN : N ≥ 0; swap
    . simp [Finset.Icc_empty hN, hLpos]
    lift N to ℕ using hN
    by_cases hM : M ≥ 0; swap
    . convert hLpos; unfold Series.partial
      apply sum_eq_zero; intro n _
      simp [a, Finset.Icc_empty hM]
    lift M to ℕ using hM
    convert_to ∑ x ∈ (Icc 0 N) ×ˢ (.Icc 0 M), f x ≤ L
    . simp [a, sum_product, Series.partial]
    solve_by_elim
  replace (N:ℤ) : ∑ n ∈ Icc 0 N, (a n.toNat).sum ≤ L := by
    apply le_of_tendsto' (x := .atTop) (tendsto_finset_sum _ _) (this N)
    solve_by_elim [convergesTo_sum]
  replace (N:ℤ) : (fun n ↦ (a n).sum:Series).partial N ≤ L := by
    convert this N with n hn; simp_all
  have hnon' : (fun n ↦ (a n).sum:Series).nonneg := by
    intro n; simp; split_ifs
    . exact sum_of_nonneg (hnon n.toNat)
    simp
  have hconv' : (fun n ↦ (a n).sum:Series).converges := by
    rw [converges_of_nonneg_iff hnon']; use L
  replace : (fun n ↦ (a n).sum:Series).sum ≤ L := le_of_tendsto' (convergesTo_sum hconv') this
  replace : (fun n ↦ (a n).sum:Series).sum = L := by
    apply le_antisymm this (le_of_forall_sub_le _); intro ε hε
    replace : ∃ X, ∑ p ∈ X, f p ≥ L - ε := by
      by_contra h
      simp only [ge_iff_le,not_exists,not_le] at h
      have:Sum f≤L-ε:=by
        choose g hg using CountablyInfinite.prod_nat
        have g:=Equiv.ofBijective _ hg
        have hf':=Sum.eq g.symm.bijective (AbsConvergent.comp g.symm.bijective hf)
        set f':=(fun n↦(f∘g.symm) n:Series)
        rw [←sum_of_converges hf']
        have hf'pos:f'.nonneg:=by
          intro n
          by_cases hn:0≤n
          . lift n to ℕ using hn
            simp [f']
            exact hpos (g.symm n).1 (g.symm n).2
          simp [f',hn]
        by_cases L-ε<0
        . specialize h {(0,0)}
          simp at h
          specialize hpos 0 0
          linarith
        exact sum_of_nonneg_lt hf'pos (by
          intro n
          by_cases hn:0≤n
          . lift n to ℕ using hn
            simp [Series.partial,show f'.m=0 by rfl,]
            let X:=Finset.image g.symm (Icc 0 n)
            specialize h X
            apply le_of_eq_of_le _ h.le
            simp [X]
            rfl
          simp at hn
          simp [Series.partial,show f'.m=0 by rfl,hn]
          linarith
        )
      linarith
    choose X hX using this
    have : ∃ N, ∃ M, X ⊆ (Icc 0 N) ×ˢ (Icc 0 M) := by
      by_cases h:IsEmpty X
      . have:=Finset.isEmpty_coe_sort.mp h
        rw [this]
        simp
      simp at h
      let X':=Finset.image (fun p↦p.1) X
      let Y':=Finset.image (fun p↦p.2) X
      let N:=X'.max' (by
        simp [X',nonempty_of_ne_empty h]
      )
      let M:=Y'.max' (by
        simp [Y',nonempty_of_ne_empty h]
      )
      refine ⟨N,M,?_⟩
      intro p hp
      simp
      constructor
      . exact le_max' X' _ (by
          simp [X']
          use p.2
        )
      exact le_max' Y' _ (by
        simp [Y']
        use p.1
      )
    choose N M hX' using this
    calc
      _ ≤ ∑ p ∈ X, f p := hX
      _ ≤ ∑ p ∈ (Icc 0 N) ×ˢ (Icc 0 M), f p := sum_le_sum_of_subset_of_nonneg hX' (by solve_by_elim)
      _ = ∑ n ∈ Icc 0 N, ∑ m ∈ Icc 0 M, f (n, m) := sum_product _ _ _
      _ ≤ ∑ n ∈ Icc 0 N, (a n).sum := by
        apply sum_le_sum; intro n _
        convert partial_le_sum_of_nonneg (hnon n) (hconv n) M
        simp [a, Series.partial]
      _ = (fun n ↦ (a n).sum:Series).partial N := by simp [Series.partial]
      _ ≤ _ := partial_le_sum_of_nonneg hnon' hconv' _
  simp [a, hconv, ← this, Series.convergesTo_sum hconv']

/-- Theorem 8.2.2, second version -/
theorem sum_of_sum_of_AbsConvergent {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (∀ n, ((fun m ↦ f (n, m)):Series).absConverges) ∧
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set fplus := max f 0
  set fminus := max (-f) 0
  have hfplus_nonneg : ∀ n m, 0 ≤ fplus (n, m) := by intro n m; simp [fplus]
  have hfminus_nonneg : ∀ n m, 0 ≤ fminus (n, m) := by intro n m; simp [fminus]
  have hdiff : f = fplus - fminus := by
    ext p
    simp [fplus,fminus]
  have hfplus_conv : AbsConvergent fplus := by
    choose g hg hf using hf
    refine ⟨g,hg,?_⟩
    simp [absConverges] at hf
    exact converges_of_le (s:=fplus∘g) (t:=(f∘g:Series).abs) rfl (by
      intro n hn
      simp at hn
      lift n to ℕ using hn
      simp [fplus]
      grind
    ) hf |>.1
  have hfminus_conv : AbsConvergent fminus := by
    choose g hg hf using hf
    refine ⟨g,hg,?_⟩
    simp [absConverges] at hf
    exact converges_of_le (s:=fminus∘g) (t:=(f∘g:Series).abs) rfl (by
      intro n hn
      simp at hn
      lift n to ℕ using hn
      simp [fminus]
      grind
    ) hf |>.1
  choose hfplus_conv' hfplus_sum using sum_of_sum_of_AbsConvergent_nonneg hfplus_conv hfplus_nonneg
  choose hfminus_conv' hfminus_sum using sum_of_sum_of_AbsConvergent_nonneg hfminus_conv hfminus_nonneg
  split_ands
  . intro n
    specialize hfplus_conv' n
    choose A hA using hfplus_conv'
    specialize hfminus_conv' n
    choose B hB using hfminus_conv'
    have:=hA.add hB
    rw [add_coe (a:=fun m↦fplus (n,m)) (b:=fun m↦fminus (n,m))] at this
    apply converges_of_le _ _ (by use A+B) |>.1
    . rfl
    intro m hm
    simp at hm
    lift m to ℕ using hm
    simp [fplus,fminus]
  convert convergesTo.sub hfplus_sum hfminus_sum using 1
  . -- encountered surprising difficulty with definitional equivalence here
    simp [hdiff]
    change (fun n ↦ ((fun m ↦ (fplus - fminus) (n, m)):Series).sum:Series) =
      (fun n ↦ ((fun m ↦ fplus (n, m)):Series).sum:Series)
      - (fun n ↦ ((fun m ↦ (fminus) (n, m)):Series).sum:Series)
    convert_to (fun n ↦ ((fun m ↦ (fplus - fminus) (n, m)):Series).sum:Series) =
      (((fun n ↦ ((fun m ↦ fplus (n, m)):Series).sum) - (fun n ↦ ((fun m ↦ (fminus) (n, m)):Series).sum):ℕ → ℝ):Series)
    . convert sub_coe _ _
    rcongr _ n; simp
    convert (sub _ _).2 with m; rfl
    split_ifs with h <;> simp [h, HSub.hSub, Sub.sub]
    . solve_by_elim
    convert hfminus_conv' n.toNat
  have ⟨ g, hg, _ ⟩ := hf
  have h1 := Sum.eq hg (hf.comp hg)
  have hplus := Sum.eq hg (hfplus_conv.comp hg)
  have hminus := Sum.eq hg (hfminus_conv.comp hg)
  apply convergesTo_uniq h1 _
  convert (convergesTo.sub hplus hminus) using 3 with n
  split_ifs with h <;> simp [h, hdiff, HSub.hSub, Sub.sub]

/-- Theorem 8.2.2, third version -/
theorem sum_of_sum_of_AbsConvergent' {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (∀ m, ((fun n ↦ f (n, m)):Series).absConverges) ∧
  (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set π: ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1)
  have hπ: Bijective π := Involutive.bijective (congrFun rfl)
  have ⟨ g, hg, hconv ⟩ := hf
  convert sum_of_sum_of_AbsConvergent (f := f ∘ π) _ using 2
  . exact (Sum.of_comp hf hπ).2
  refine ⟨ _, hπ.comp hg, ?_ ⟩
  convert hconv using 2

/-- Theorem 8.2.2, fourth version -/
theorem sum_comm {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).sum = (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).sum := by
  simp [sum_of_converges (sum_of_sum_of_AbsConvergent hf).2,
        sum_of_converges (sum_of_sum_of_AbsConvergent' hf).2]

/-- Lemma 8.2.3 / Exercise 8.2.1 -/
theorem AbsConvergent.iff {X:Type} (hX:CountablyInfinite X) (f : X → ℝ) :
  AbsConvergent f ↔ BddAbove ( (fun A ↦ ∑ x ∈ A, |f x|) '' .univ ) := by
  constructor
  . intro hf
    choose g' hg hf using hf
    let g:=Equiv.ofBijective _ hg
    rw [
      show (f∘g':Series)=f∘g by grind,
    ] at hf
    simp [absConverges] at hf
    choose L hL using hf
    have hLpos:L≥0:=by
      rw [←sum_of_converges hL]
      apply le_trans _ (partial_le_sum_of_nonneg (by
        intro n
        simp
        grind
      ) (by use L) 0)
      simp [Series.partial]
    use L
    intro y hy
    simp at hy
    choose X' hX' using hy
    rw [
      ←hX',
    ]
    by_cases h:IsEmpty X'
    . rw [Finset.isEmpty_coe_sort.mp h]
      simp [hLpos]
    simp at h
    let N:=X'.image g.symm
    let M:=N.max' (by simp [N]; exact Finset.nonempty_iff_ne_empty.mpr h)
    rw [←sum_of_converges hL]
    apply le_trans _ (partial_le_sum_of_nonneg (by
      intro n
      simp
      grind
    ) (by use L) M)
    simp [Series.partial]
    have:=Finset.sum_image (s:=X') (g:=g.symm) (f:=|f∘g|) (by
      intro a ha b hb hab
      simp at hab
      exact hab
    )
    rw [
      show ∑ x∈X',|(f∘g)| (g.symm x)=∑ x∈X',|f x| by
        congr
        simp,
    ] at this
    simp only [
      ←this,
      Pi.abs_apply,
      comp_apply,
    ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by
      intro i hi
      simp at hi
      choose a ha hi using hi
      simp
      rw [←hi]
      exact le_max' _ _ (by simp [N,ha])
    ) (by
      intro i _ _
      exact abs_nonneg _
    )
  intro h
  choose g hg using hX
  let g:=Equiv.ofBijective _ hg
  refine ⟨g.symm,g.symm.bijective,?_⟩
  simp [absConverges]
  apply converges_of_nonneg_iff (by
    intro n
    grind
  ) |>.mpr
  choose M hM using h
  have hMpos:M≥0:=by
    specialize hM (a:=|f <|g.symm 0|) (by
      simp
      use {g.symm 0}
      simp
    )
    grind
  use M
  intro n
  by_cases hn:0≤n
  . lift n to ℕ using hn
    simp [Series.partial]
    classical
    let A:=(Icc 0 n).image g.symm
    specialize hM (by
      simp
      use A
    )
    simp [A] at hM
    exact hM
  simp at hn
  simp [Series.partial,hn,hMpos]

abbrev AbsConvergent' {X:Type} (f: X → ℝ) : Prop := BddAbove ( (fun A ↦ ∑ x ∈ A, |f x|) '' .univ )

theorem AbsConvergent'.of_finite {X:Type} [Finite X] (f:X → ℝ) : AbsConvergent' f := by
  have _ := Fintype.ofFinite X
  simp [bddAbove_def]; use ∑ x, |f x|; intro A; apply Finset.sum_le_univ_sum_of_nonneg; simp

/-- Not in textbook, but should have been included. -/
theorem AbsConvergent'.of_countable {X:Type} (hX:CountablyInfinite X) {f:X → ℝ} :
  AbsConvergent' f ↔ AbsConvergent f := by
  constructor
  . intro hf; simp [bddAbove_def] at hf; choose L hL using hf
    have ⟨ g, hg ⟩ := hX.symm; refine ⟨ g, hg, ?_ ⟩
    unfold absConverges; rw [converges_of_nonneg_iff]
    . use L; intro N; by_cases hN: N ≥ 0
      . lift N to ℕ using hN
        set g':= Embedding.mk g hg.1
        convert hL (map g' (Icc 0 N))
        simp [Series.partial]; rfl
      convert hL ∅
      simp; apply partial_of_lt; grind
    simp [nonneg]
    intro n; by_cases h: n ≥ 0 <;> simp [h]
  intro hf; rwa [AbsConvergent.iff hX f] at hf

/-- Lemma 8.2.5 / Exercise 8.2.2 -/
theorem AbsConvergent'.countable_supp {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) :
  AtMostCountable { x | f x ≠ 0 } := by
  choose M hM using hf
  have hMpos:=hM (by
    simp
    use ∅
  )
  simp at hMpos
  let U:ℕ→Set X:=fun n↦{x| |f x| >(1/(n+1):ℝ)}
  apply AtMostCountable.equiv _ |>.mp (AtMostCountable.iUnion (by
    left
    exact Nat.countable
  ) U (by
    intro i
    by_contra h
    simp at h
    choose N hN using exists_nat_gt <|M*(i+1)
    have hNpos:0<N:=by
      by_contra
      simp at this
      rw [this] at hN
      simp at hN
      nlinarith
    let x:=h.2.nonempty.some
    have hg:=choice_inj h.2 x
    set g:=choice h.2 x
    classical
    let A:=(Finset.range (N+1)).image g
    let A':Finset X:=A.image (fun x:U i↦(x:X))
    specialize hM (by
      simp
      use A'
    )
    simp [A',A] at hM
    have:=Finset.sum_image (s:=range (N+1)) (g:=g) (f:=fun x:U i↦|f x|) (by
      intro i hi j hj hij
      apply hg at hij
      exact hij
    )
    simp only at this
    rw [this] at hM
    have:∑ n∈range (N+1),(M/(N+1):ℝ)<∑ n∈range (N+1),|f (g n)|:=by
      apply Finset.sum_lt_sum
      . intro n hn
        have:=g n |>.property
        simp [U] at this
        apply le_trans _ this.le
        field_simp
        linarith
      use 0
      simp
      have:=g 0 |>.property
      simp [U] at this
      apply lt_trans _ this
      field_simp
      linarith
    simp at this
    field_simp at this
    linarith
  ))
  use fun x↦⟨x,by
    have:=x.property
    rw [Set.mem_iUnion] at this
    choose i hi using this
    simp [U] at hi
    simp
    intro h
    rw [h] at hi
    simp at hi
    linarith
  ⟩
  constructor
  . intro a b hab
    simp at hab
    grind
  intro b
  use ⟨b,by
    simp
    have:f b≠0:=by grind
    choose n hn using exists_nat_gt (1/|f b|)
    use n
    simp [U]
    field_simp at hn ⊢
    nlinarith
  ⟩

/-- Compare with Mathlib's {name}`Summable.subtype` -/
theorem AbsConvergent'.subtype {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) (A: Set X) :
  AbsConvergent' (fun x:A ↦ f x) := by
  apply BddAbove.mono _ hf
  intro z hz; simp at *; choose A hA using hz
  use A.map (Embedding.subtype _); simp [hA]

/-- A generalized sum.  Note that this will give junk values if {name}`f` is not {name}`AbsConvergent'`. -/
noncomputable abbrev Sum' {X:Type} (f: X → ℝ) : ℝ := Sum (fun x : { x | f x ≠ 0 } ↦ f x)

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_finsupp {X:Type} {f:X → ℝ} {A: Finset X} (h: ∀ x ∉ A, f x = 0) : Sum' f = ∑ x ∈ A, f x := by
  unfold Sum'
  set E := { x | f x ≠ 0 }
  have hE : E ⊆ A := by intro _; simp [E]; grind
  have hfin : Finite E := Finite.Set.subset _ hE
  set E' := E.toFinite.toFinset
  rw [Sum.of_finite (fun x:E ↦ f x), ←E'.sum_subtype (by simp [E'])]
  replace hE : E' ⊆ A := by aesop
  apply sum_subset hE; aesop

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_countable_supp {X:Type} {f:X → ℝ} {A: Set X} (hA: CountablyInfinite A)
  (hfA : ∀ x ∉ A, f x = 0) (hconv: AbsConvergent' f):
  AbsConvergent' (fun x:A ↦ f x) ∧ Sum' f = Sum (fun x:A ↦ f x) := by
  -- We can adapt the proof of `AbsConvergent'.of_countable` to establish absolute convergence on A.
  have hconv' : AbsConvergent (fun x:A ↦ f x) :=
    (AbsConvergent'.of_countable hA).mp (hconv.subtype A)
  rw [AbsConvergent'.of_countable hA]
  refine ⟨ hconv', ?_ ⟩
  set E := { x | f x ≠ 0 }
  -- The main challenge here is to relate a sum on E with a sum on A.  First, we show containment.
  have hE : E ⊆ A := by intro _; simp [E]; by_contra!; aesop
  -- Now, we map A back to the natural numbers, thus identifying E with a subset E' of ℕ.
  choose g hg using hA.symm
  have hsum := Sum.eq hg (hconv'.comp hg)
  set E' := { n | ↑(g n) ∈ E }
  set ι : E' → E := fun ⟨ n, hn ⟩ ↦ ⟨ g n, by aesop ⟩
  have hι: Bijective ι := by
    split_ands
    . intro ⟨ _, _ ⟩ ⟨ _, _ ⟩ h; simp [ι, E', Subtype.val_inj] at *; exact hg.1 h
    . intro ⟨ x, hx ⟩; choose n hn using hg.2 ⟨ _, hE hx ⟩; use ⟨ n, by aesop ⟩; grind
  -- The cases of infinite and finite E' are handled separately.
  obtain hE' | hE' := Nat.atMostCountable_subset E'
  . --   use Nat.monotone_enum_of_infinite to enumerate E'
    --   show the partial sums of E' are a subsequence of the partial sums of A
    set hinf : Infinite E' := hE'.toInfinite
    choose a ha_bij ha_mono using (Nat.monotone_enum_of_infinite E').exists
    have : atTop.Tendsto (Nat.cast ∘ Subtype.val ∘ a: ℕ → ℤ) atTop := by
      apply tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop _)
      intro _ _ hnm; simp [ha_mono hnm]
    apply tendsto_nhds_unique  _ (hsum.comp this)
    have hconv'' : AbsConvergent (fun x:E ↦ f x) := by
      rw [←AbsConvergent'.of_countable]
      . exact hconv.subtype E
      apply (CountablyInfinite.equiv _).mp hE'; use ι
    replace := Sum.eq (hι.comp ha_bij) (hconv''.comp (hι.comp ha_bij))
    convert this.comp tendsto_natCast_atTop_atTop using 1; ext N
    simp [Series.partial, ι]
    calc
      _ = ∑ x ∈ .image (Subtype.val ∘ a) (.Icc 0 N), f ↑(g x) := by
        symm; apply sum_subset
        . intro m hm; simp at hm ⊢; obtain ⟨ n, hn, rfl ⟩ := hm
          simp [ha_mono.monotone hn]
        intro x hx hx'; simp at hx hx'; contrapose! hx'
        choose n hn using (hι.comp ha_bij).2 ⟨ g x, hx' ⟩
        simp [ι, Subtype.val_inj] at hn
        apply hg.1 at hn; subst hn
        use n; simpa [ha_mono.le_iff_le] using hx
      _ = _ := by
        apply sum_image
        intro _ _ _ _ h; simp [Subtype.val_inj] at h; exact ha_bij.1 h
  -- When E' is finite, we show that all sufficiently large partial sums of A are equal to
  -- the sum of E'.
  let hEfin : Finite E := hι.finite_iff.mp hE'
  let hE'fintype : Fintype E' := .ofFinite _
  let hEfintype : Fintype E := .ofFinite _
  apply convergesTo_uniq _ hsum
  simp [Sum.of_finite, Series.convergesTo]
  apply tendsto_nhds_of_eventually_eq
  have hE'bound : BddAbove E' := Set.Finite.bddAbove hE'
  rw [bddAbove_def] at hE'bound; choose N hN using hE'bound
  rw [eventually_atTop]
  use N; intro N' hN'
  lift N' to ℕ using (LE.le.trans (by positivity) hN')
  simp [Series.partial] at hN' ⊢
  calc
    _ = ∑ n ∈ E', f (g n) := by
      symm; apply sum_subset
      . intro x hx; simp at *; linarith [hN _ hx]
      intro _ _ hx'; simpa [E',E] using hx'
    _ = ∑ n:E', f (g n) := by convert (sum_set_coe _).symm
    _ = ∑ n, f (ι n) := sum_congr rfl (by grind)
    _ = _ := hι.sum_comp (g := fun x ↦ f x)

/-- Connection with Mathlib's {name}`Summable` property. Some version of this might be suitable
    for Mathlib? -/
theorem AbsConvergent'.iff_Summable {X:Type} (f:X → ℝ) : AbsConvergent' f ↔ Summable f := by
  simp [←summable_abs_iff, AbsConvergent']
  simp [summable_iff_vanishing_norm]
  classical
  constructor
  . intro h ε hε
    set s := Set.range fun A ↦ ∑ x ∈ A, |f x|
    have hnon : s.Nonempty := by simp [s]; use 0, ∅; simp
    have : (sSup s)-ε < sSup s := by linarith
    simp [lt_csSup_iff h hnon,s] at this; choose S hS using this
    use S; intro T hT
    rw [abs_of_nonneg (by positivity)]
    have : ∑ x ∈ T, |f x| + ∑ x ∈ S, |f x| ≤ sSup s := by
      apply le_csSup h
      simp [s]; exact ⟨ T ∪ S, sum_union hT ⟩
    linarith
  intro h; choose S hS using h 1 (by norm_num)
  rw [bddAbove_def]
  use ∑ x ∈ S, |f x| + 1; simp; intro T
  calc
    _ = ∑ x ∈ (T ∩ S), |f x| + ∑ x ∈ (T \ S), |f x| := (sum_inter_add_sum_diff _ _ _).symm
    _ ≤ _ := by
      gcongr
      . exact inter_subset_right
      apply le_of_lt (lt_of_abs_lt (hS _ disjoint_sdiff_self_left))

theorem AbsConvergent'.summable{X:Type} {f:X → ℝ} (hf:AbsConvergent' f):Summable f:=AbsConvergent'.iff_Summable f |>.mp hf

/-- Maybe suitable for porting to Mathlib? -/
theorem Filter.Eventually.int_natCast_atTop (p: ℤ → Prop) :
  (∀ᶠ n in .atTop, p n) ↔ ∀ᶠ n:ℕ in .atTop, p ↑n := by
  refine ⟨ Eventually.natCast_atTop, ?_ ⟩
  simp [eventually_atTop]
  intro N hN; use N; intro n hn
  lift n to ℕ using (by omega)
  simp at hn; solve_by_elim

theorem Filter.Tendsto.int_natCast_atTop {R:Type} (f: ℤ → R) (l: Filter R) :
atTop.Tendsto f l ↔ atTop.Tendsto (f ∘ Nat.cast) l := by
  simp [tendsto_iff_eventually]
  peel with p h
  simp [←eventually_atTop]
  convert Eventually.int_natCast_atTop _


/-- Connection with Mathlib's {name}`tsum` (or {kw (of := «termΣ'_,_»)}`Σ'`) operation -/
theorem Sum'.eq_tsum {X:Type} (f:X → ℝ) (h: AbsConvergent' f) :
  Sum' f = ∑' x, f x := by
  set E := {x | f x ≠ 0}
  obtain hE | hE := h.countable_supp
  . simp [Sum']
    choose g hg using hE.symm
    have : ((f ∘ Subtype.val) ∘ g:Series).absConverges := by
      apply AbsConvergent.comp hg
      rw [←AbsConvergent'.of_countable hE]
      exact h.subtype E
    replace this := Sum.eq hg this
    convert convergesTo_uniq this _ using 1
    · replace : ∑' x, f x = ∑' n, f (g n) := calc
        _ = ∑' x:E, f x := by
          exact (tsum_subtype_eq_of_support_subset (fun x hx => hx)).symm
        _ = _ := (Equiv.tsum_eq (Equiv.ofBijective _ hg) _).symm
      rw [this]
      unfold convergesTo; rw [Filter.Tendsto.int_natCast_atTop]
      convert (Summable.tendsto_sum_tsum_nat ?_).comp (tendsto_add_atTop_nat 1) with n
      . ext N; simp [Series.partial, Nat.range_succ_eq_Icc_zero]
      rw [AbsConvergent'.iff_Summable] at h
      exact h.comp_injective (i := Subtype.val ∘ g) (Subtype.val_injective.comp hg.1)
  rw [of_finsupp (A := E.toFinite.toFinset)]; symm; apply tsum_eq_sum
  all_goals simp [E]

/-- Proposition 8.2.6 (a) (Absolutely convergent series laws) / Exercise 8.2.3 -/
theorem Sum'.add {X:Type} {f g:X → ℝ} (hf: AbsConvergent' f) (hg: AbsConvergent' g) :
  AbsConvergent' (f+g) ∧ Sum' (f + g) = Sum' f + Sum' g := by
  have h:AbsConvergent' (f+g):=by
    choose m₀ hm₀ using hf
    choose m₁ hm₁ using hg
    use m₀+m₁
    intro a ha
    simp at ha
    choose A hA using ha
    specialize hm₀ (by simp; use A)
    specialize hm₁ (by simp; use A)
    have:∑ x∈A,|f x+g x|≤∑ x∈A,|f x|+∑ x∈A,|g x|:=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      exact abs_add_le _ _
    linarith
  refine ⟨h,?_⟩
  rw [eq_tsum _ h,eq_tsum _ hf,eq_tsum _ hg]
  simp [Summable.tsum_add hf.summable hg.summable]

/-- Proposition 8.2.6 (b) (Absolutely convergent series laws) / Exercise 8.2.3 -/
theorem Sum'.smul {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) (c: ℝ) :
  AbsConvergent' (c • f) ∧ Sum' (c • f) = c * Sum' f := by
  have h:AbsConvergent' (c•f):=by
    choose m hm using hf
    use |c| * m
    intro a ha
    simp at ha
    choose A hA using ha
    specialize hm (by simp; use A)
    simp [←smul_eq_mul,←Finset.smul_sum] at hA
    rw [smul_eq_mul] at hA
    rw [←hA]
    have:=abs_nonneg c
    nlinarith
  refine ⟨h,?_⟩
  rw [eq_tsum _ h,eq_tsum _ hf]
  simp [←smul_eq_mul,Summable.tsum_const_smul _ <|hf.summable]

/-- This law is not explicitly stated in Proposition 8.2.6, but follows easily from parts (a) and (b). -/
theorem Sum'.sub {X:Type} {f g:X → ℝ} (hf: AbsConvergent' f) (hg: AbsConvergent' g) :
  AbsConvergent' (f-g) ∧ Sum' (f - g) = Sum' f - Sum' g := by
  convert add hf (smul hg (-1)).1 using 2
  . simp; abel
  . congr; simp; abel
  rw [(smul hg (-1)).2]; ring

/-- Proposition 8.2.6 (c) (Absolutely convergent series laws) / Exercise 8.2.3.  The first
    part of this proposition has been moved to {lean}`AbsConvergent'.subtype`. -/
theorem Sum'.of_disjoint_union {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) {X₁ X₂ : Set X} (hdisj: Disjoint X₁ X₂):
  Sum' (fun x: (X₁ ∪ X₂: Set X) ↦ f x) = Sum' (fun x : X₁ ↦ f x) + Sum' (fun x : X₂ ↦ f x) := by
  rw [
    eq_tsum _ (hf.subtype _),
    eq_tsum _ (hf.subtype _),
    eq_tsum _ (hf.subtype _),
    Summable.tsum_union_disjoint hdisj (hf.subtype _).summable (hf.subtype _).summable,
  ]

/-- This technical claim, the analogue of {name}`tsum_univ`, is required due to the way Mathlib handles
    sets. -/
theorem Sum'.of_univ {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) :
  Sum' (fun x: (.univ : Set X) ↦ f x) = Sum' f := by
  rw [
    eq_tsum _ (hf.subtype _),
    eq_tsum _ hf,
  ]
  simp

theorem Sum'.of_comp {X Y:Type} {f:X → ℝ} (hf: AbsConvergent' f) {φ: Y → X}
  (hφ: Function.Bijective φ) :
  AbsConvergent' (f ∘ φ) ∧ Sum' f = Sum' (f ∘ φ) := by
  have h:AbsConvergent' (f∘φ):=by
    choose m hm using hf
    use m
    intro a ha
    simp at ha
    choose A hA using ha
    classical
    let A':=A.image φ
    rw [←hA]
    exact hm (by
      simp
      use A'
      simp [A']
      have:=Finset.sum_image (s:=A) (g:=φ) (f:=|f|) (by
        intro x hx y hy hxy
        apply hφ.injective at hxy
        exact hxy
      )
      simp at this
      exact this
    )
  refine ⟨h,?_⟩
  rw [
    eq_tsum _ hf,
    eq_tsum _ h,
  ]
  let g:=Equiv.ofBijective _ hφ
  rw [←Equiv.tsum_eq g f]
  simp
  rfl

lemma AbsConvergent.toInfinite{X:Type} {f:X→ℝ} (hf:AbsConvergent f):Infinite X:=by
  choose g hg _ using hf
  have:CountablyInfinite X:=by
    let g':=Equiv.ofBijective _ hg
    use g'.symm
    exact g'.symm.bijective
  exact this.toInfinite

lemma AbsConvergent.absConverges_of_plus{a:ℕ→ℝ} (ha:(a:Series).converges) (h:AbsConvergent (fun n:{n|a n≥0}↦a n)):
    (a:Series).absConverges:=by
  set A_plus := { n | a n ≥ 0 }
  set A_minus := {n | a n < 0 }
  let fplus:=fun n↦max 0 (a n)
  let fminus:=fun n↦max 0 (-a n)
  rw [
    show (a:Series)=fun n↦fplus n-fminus n by grind
  ] at ha
  rw [absConverges,show (a:Series).abs=fun n↦fplus n+fminus n by grind]
  letI:=h.toInfinite
  choose g hg _ using Nat.monotone_enum_of_infinite A_plus
  have hgn:=strictMono_ge_n hg.2
  let g':=Equiv.ofBijective _ hg.1
  have h:=h.comp hg.1
  simp [absConverges] at h
  choose L hL using h
  have hL:(fplus:Series).convergesTo L:=by
    rw [convergesTo,Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    specialize hL ε hε
    choose N hN using hL
    use g N.toNat
    intro n hn
    lift n to ℕ using by omega
    simp at hn
    let A':=(range (n+1)).filter (fun i↦a i≥0)
    have hA':A'.Nonempty:=by
      use g N.toNat
      simp [A',hn]
      have:=g N.toNat |>.property
      simp only [A_plus,Set.mem_setOf] at this
      exact this
    let n':=A'.max' hA'
    have hn':n'∈A_plus:=by
      simp [A_plus]
      have:=max'_mem A' hA'
      change n'∈A' at this
      simp [A'] at this
      exact this.2
    let ν':=g'.symm ⟨n',hn'⟩
    specialize hN ν' (by
      have:g N.toNat≤g ν':=by
        rw [
          show g ν'=⟨n',hn'⟩ by
            rw [show g=g'.toFun by rfl]
            simp [ν'],
        ]
        apply Subtype.coe_le_coe.mp
        simp
        exact le_max' _ _ (by
          simp [A',hn]
          have:=g N.toNat |>.property
          simp only [A_plus,Set.mem_setOf] at this
          exact this
        )
      have:=hg.2.le_iff_le |>.mp this
      omega
    )
    rw [
      show (fplus:Series).partial n=(fun n↦a (g n):Series).abs.partial ν' by
        simp [Series.partial]
        rw [
          show Icc 0 n=A'∪{i∈range (n+1)|a i<0} by
            ext i
            simp [A']
            grind,
          Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro i hi
            simp [A'] at hi
            simp [hi]
          ),
          show ∑ x∈range (n+1) with a x<0,fplus x=0 by
            apply sum_eq_zero
            intro x hx
            simp at hx
            simp [fplus,hx.2.le],
          add_zero,
          show A'=(Icc 0 ν').image (fun i↦(g i:ℕ)) by
            ext i
            simp [A']
            constructor
            . intro hi
              let ν:=g'.symm ⟨i,by simp [A_plus,hi.2]⟩
              use ν
              constructor
              . have:g ν≤g ν':=by
                  simp [ν,ν',show g=g'.toFun by rfl]
                  exact le_max' _ _ (by
                    simp [A',hi]
                  )
                exact hg.2.le_iff_le |>.mp this
              simp [ν,show g=g'.toFun by rfl]
            intro h
            choose ν hν using h
            rw [←hν.2]
            constructor
            . have:=hg.2.monotone hν.1
              have:=Subtype.coe_le_coe.mpr this
              apply le_trans this
              simp [ν',show g=g'.toFun by rfl]
              have:=max'_mem A' hA'
              change n'∈A' at this
              simp [A'] at this
              exact this.1
            have:=g ν |>.property
            simp only [A_plus,Set.mem_setOf] at this
            exact this,
        ]
        have:=sum_image (f:=fplus) (s:=Icc 0 ν') (g:=fun i↦(g i:ℕ)) (by
          intro i hi j hj hij
          simp [Subtype.val_inj] at hij
          apply hg.1.injective at hij
          exact hij
        )
        rw [this]
        congr
        ext i
        simp [fplus]
        have:=g i |>.property
        simp only [A_plus,Set.mem_setOf] at this
        simp [this,abs_of_nonneg],
    ]
    simp
    exact hN
  choose LM hLM using ha
  have hM:=hLM.sub hL
  rw [sub_coe (a:=fun n↦fplus n-fminus n),show (fun n↦fplus n-fminus n-fplus n)=fun n↦-fminus n by grind] at hM
  have:=hL.sub hM
  rw [sub_coe (b:=fun n↦-fminus n),show (fun n↦fplus n-(-fminus n))=fun n↦fplus n+fminus n by grind] at this
  use L-(LM-L)

lemma AbsConvergent.absConverges_of_minus{a:ℕ→ℝ} (ha:(a:Series).converges) (h:AbsConvergent (fun n:{n|a n<0}↦a n)):
    (a:Series).absConverges:=by
  set A_plus := { n | a n ≥ 0 }
  set A_minus := {n | a n < 0 }
  let fplus:=fun n↦max 0 (a n)
  let fminus:=fun n↦max 0 (-a n)
  rw [
    show (a:Series)=fun n↦fplus n-fminus n by grind
  ] at ha
  rw [absConverges,show (a:Series).abs=fun n↦fplus n+fminus n by grind]
  letI:=h.toInfinite
  choose g hg _ using Nat.monotone_enum_of_infinite A_minus
  have hgn:=strictMono_ge_n hg.2
  let g':=Equiv.ofBijective _ hg.1
  have h:=h.comp hg.1
  simp [absConverges] at h
  choose L hL using h
  have hL:(fminus:Series).convergesTo L:=by
    rw [convergesTo,Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    specialize hL ε hε
    choose N hN using hL
    use g N.toNat
    intro n hn
    lift n to ℕ using by omega
    simp at hn
    let A':=(range (n+1)).filter (fun i↦a i<0)
    have hA':A'.Nonempty:=by
      use g N.toNat
      simp [A',hn]
      have:=g N.toNat |>.property
      simp only [A_minus,Set.mem_setOf] at this
      exact this
    let n':=A'.max' hA'
    have hn':n'∈A_minus:=by
      simp [A_minus]
      have:=max'_mem A' hA'
      change n'∈A' at this
      simp [A'] at this
      exact this.2
    let ν':=g'.symm ⟨n',hn'⟩
    specialize hN ν' (by
      have:g N.toNat≤g ν':=by
        rw [
          show g ν'=⟨n',hn'⟩ by
            rw [show g=g'.toFun by rfl]
            simp [ν'],
        ]
        apply Subtype.coe_le_coe.mp
        simp
        exact le_max' _ _ (by
          simp [A',hn]
          have:=g N.toNat |>.property
          simp only [A_minus,Set.mem_setOf] at this
          exact this
        )
      have:=hg.2.le_iff_le |>.mp this
      omega
    )
    rw [
      show (fminus:Series).partial n=(fun n↦a (g n):Series).abs.partial ν' by
        simp [Series.partial]
        rw [
          show Icc 0 n=A'∪{i∈range (n+1)|a i≥0} by
            ext i
            simp [A']
            grind,
          Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro i hi
            simp [A'] at hi
            simp [hi]
          ),
          show ∑ x∈range (n+1) with a x≥0,fminus x=0 by
            apply sum_eq_zero
            intro x hx
            simp at hx
            simp [fminus,hx.2],
          add_zero,
          show A'=(Icc 0 ν').image (fun i↦(g i:ℕ)) by
            ext i
            simp [A']
            constructor
            . intro hi
              let ν:=g'.symm ⟨i,by simp [A_minus,hi.2]⟩
              use ν
              constructor
              . have:g ν≤g ν':=by
                  simp [ν,ν',show g=g'.toFun by rfl]
                  exact le_max' _ _ (by
                    simp [A',hi]
                  )
                exact hg.2.le_iff_le |>.mp this
              simp [ν,show g=g'.toFun by rfl]
            intro h
            choose ν hν using h
            rw [←hν.2]
            constructor
            . have:=hg.2.monotone hν.1
              have:=Subtype.coe_le_coe.mpr this
              apply le_trans this
              simp [ν',show g=g'.toFun by rfl]
              have:=max'_mem A' hA'
              change n'∈A' at this
              simp [A'] at this
              exact this.1
            have:=g ν |>.property
            simp only [A_minus,Set.mem_setOf] at this
            exact this,
        ]
        have:=sum_image (f:=fminus) (s:=Icc 0 ν') (g:=fun i↦(g i:ℕ)) (by
          intro i hi j hj hij
          simp [Subtype.val_inj] at hij
          apply hg.1.injective at hij
          exact hij
        )
        rw [this]
        congr
        ext i
        simp [fminus]
        have:=g i |>.property
        simp only [A_minus,Set.mem_setOf] at this
        simp [this.le,abs_of_nonpos],
    ]
    simp
    exact hN
  choose LM hLM using ha
  have hM:=hLM.add hL
  rw [add_coe (a:=fun n↦fplus n-fminus n),show (fun n↦fplus n-fminus n+fminus n)=fun n↦fplus n by grind] at hM
  have:=hM.add hL
  rw [add_coe] at this
  use LM+L+L

/-- Lemma 8.2.7 / Exercise 8.2.4 -/
theorem divergent_parts_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges) :
  ¬ AbsConvergent (fun n : {n | a n ≥ 0} ↦ a n) ∧ ¬ AbsConvergent (fun n : {n | a n < 0} ↦ a n)
  := by
  constructor
  . intro h
    apply ha'
    exact h.absConverges_of_plus ha
  intro h
  apply ha'
  exact h.absConverges_of_minus ha

lemma Nat.finite_max{A:Set ℕ} (hA:Finite A):∃M:ℕ,∀x:A,x≤M:=by
  by_cases h:A.Nonempty
  . use A.toFinset.max' (by simp [h])
    intro x
    exact le_max' _ _ (by simp)
  use 0
  intro x
  exact h ⟨x,x.property⟩ |>.elim

lemma condConverges.infinite_plus{a:ℕ→ℝ} (ha:(a:Series).condConverges):Infinite {n|a n≥0}:=by
  set A_plus := { n | a n ≥ 0 }
  obtain ⟨ha,ha'⟩:=ha
  by_contra
  simp at this
  choose N₀ hN₀ using Nat.finite_max this
  apply ha'
  let S:=∑ x∈A_plus.toFinset, a x
  have:∀n≥N₀,(a:Series).abs.partial n=2*S-(a:Series).partial n:=by
    intro n hn
    simp [Series.partial]
    rw [
      show Icc 0 n={i∈range (n+1)|a i≥0}∪{i∈range (n+1)|a i<0} by
        ext i
        simp
        grind,
      sum_union (by rw [disjoint_left]; grind),
      sum_union (by rw [disjoint_left]; grind),
      show ∑ x∈range (n+1) with a x≥0,|a x|=∑ x∈range (n+1) with a x≥0,a x by
        apply sum_congr rfl
        grind,
      show ∑ x∈range (n+1) with a x<0,|a x|=∑ x∈range (n+1) with a x<0,(-1)•(a x) by
        apply sum_congr rfl
        grind,
      ←smul_sum,
      neg_smul,
      one_smul,
      show ∑ x∈range (n+1) with a x≥0,a x=S by
        simp [S]
        apply sum_congr
        . ext i
          simp [A_plus]
          intro hi
          apply le_trans _ hn
          specialize hN₀ ⟨i,hi⟩
          simp at hN₀
          exact hN₀
        intro _ _; rfl,
    ]
    ring
  choose L hL using ha
  simp [absConverges]
  use 2*S-L
  rw [convergesTo,Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL ε hε
  choose N hN using hL
  use max N N₀
  intro n hn
  lift n to ℕ using by omega
  specialize this n (by omega)
  rw [this]
  specialize hN n (by omega)
  simp [dist] at hN ⊢
  rw [abs_sub_comm]
  exact hN

lemma condConverges.infinite_minus{a:ℕ→ℝ} (ha:(a:Series).condConverges):Infinite {n|a n<0}:=by
  set A_minus := { n | a n < 0 }
  obtain ⟨ha,ha'⟩:=ha
  by_contra
  simp at this
  choose N₀ hN₀ using Nat.finite_max this
  apply ha'
  let S:=∑ x∈A_minus.toFinset, a x
  have:∀n≥N₀,(a:Series).abs.partial n=(a:Series).partial n-2*S:=by
    intro n hn
    simp [Series.partial]
    rw [
      show Icc 0 n={i∈range (n+1)|a i≥0}∪{i∈range (n+1)|a i<0} by
        ext i
        simp
        grind,
      sum_union (by rw [disjoint_left]; grind),
      sum_union (by rw [disjoint_left]; grind),
      show ∑ x∈range (n+1) with a x≥0,|a x|=∑ x∈range (n+1) with a x≥0,a x by
        apply sum_congr rfl
        grind,
      show ∑ x∈range (n+1) with a x<0,|a x|=∑ x∈range (n+1) with a x<0,(-1)•(a x) by
        apply sum_congr rfl
        grind,
      ←smul_sum,
      neg_smul,
      one_smul,
      show ∑ x∈range (n+1) with a x<0,a x=S by
        simp [S]
        apply sum_congr
        . ext i
          simp [A_minus]
          intro hi
          apply le_trans _ hn
          specialize hN₀ ⟨i,hi⟩
          simp at hN₀
          exact hN₀
        intro _ _; rfl,
    ]
    ring
  choose L hL using ha
  simp [absConverges]
  use L-2*S
  rw [convergesTo,Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL ε hε
  choose N hN using hL
  use max N N₀
  intro n hn
  lift n to ℕ using by omega
  specialize this n (by omega)
  rw [this]
  specialize hN n (by omega)
  simp [dist] at hN ⊢
  exact hN

/-- Theorem 8.2.8 (Riemann rearrangement theorem) / Exercise 8.2.5 -/
theorem permute_convergesTo_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges) (L:ℝ) :
  ∃ f : ℕ → ℕ, Bijective f ∧ (a ∘ f:Series).convergesTo L
  := by
  -- This proof is written to follow the structure of the original text.
  choose h1 h2 using divergent_parts_of_divergent ha ha'
  set A_plus := { n | a n ≥ 0 }
  set A_minus := {n | a n < 0 }
  have hdisj : Disjoint A_plus A_minus := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext; simp [A_plus, A_minus]
  have hunion : A_plus ∪ A_minus = .univ := by
    ext; simp [A_plus, A_minus]; grind
  have hA_plus_inf : Infinite A_plus := condConverges.infinite_plus ⟨ha,ha'⟩
  have hA_minus_inf : Infinite A_minus := condConverges.infinite_minus ⟨ha,ha'⟩
  obtain ⟨ a_plus, ha_plus_bij, ha_plus_mono ⟩ := (Nat.monotone_enum_of_infinite A_plus).exists
  obtain ⟨ a_minus, ha_minus_bij, ha_minus_mono ⟩ := (Nat.monotone_enum_of_infinite A_minus).exists
  let F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ :=
    fun j n' ↦ if ∑ i:Fin j, a (n' i (by simp)) < L then
      Nat.min { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i (by simp) }
    else
      Nat.min { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i (by simp) }
  let n' : ℕ → ℕ := Nat.strongRec F
  have hn' (j:ℕ) : n' j = if ∑ i:Fin j, a (n' i) < L then
      Nat.min { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }
    else
      Nat.min { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }
    := Nat.strongRec.eq_def _ j
  have hn'_plus_inf (j:ℕ) : Infinite { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i } := by
    apply Set.infinite_coe_iff.mpr
    rw [
      show { n ∈ A_plus | ∀ i:Fin j, n ≠ n' i }=A_plus\Set.range (fun i:Fin j↦n' i) by
        ext n
        simp [A_plus]
        grind,
    ]
    have:=Set.infinite_coe_iff.mp hA_plus_inf
    exact this.diff (Set.finite_range _)
  have hn'_minus_inf (j:ℕ) : Infinite { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i } := by
    apply Set.infinite_coe_iff.mpr
    rw [
      show { n ∈ A_minus | ∀ i:Fin j, n ≠ n' i }=A_minus\Set.range (fun i:Fin j↦n' i) by
        ext n
        simp [A_minus]
        grind,
    ]
    have:=Set.infinite_coe_iff.mp hA_minus_inf
    exact this.diff (Set.finite_range _)
  have hn'_inj : Injective n' := by
    intro i j hij
    rw [hn' i] at hij
    by_cases hsi:∑ x:Fin i,a (n' x)<L
    . simp [hsi] at hij
      rw [hn' j] at hij
      by_cases hsj:∑ x:Fin j,a (n' x)<L
      . simp [hsj] at hij
        have hi:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_plus_inf i).nonempty)
        simp at hi
        set mni:=Nat.min {n | n ∈ A_plus ∧ ∀ (i_1 : Fin i), n ≠ n' ↑i_1}
        have hj:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_plus_inf j).nonempty)
        simp at hj
        set mnj:=Nat.min {n | n ∈ A_plus ∧ ∀ (i_1 : Fin j), n ≠ n' ↑i_1}
        rcases lt_trichotomy i j with h|h|h
        . have:=hj.1.2 ⟨i,by simp [h]⟩
          rw [hn'] at this
          simp [hsi] at this
          exact this hij.symm |>.elim
        . exact h
        have:=hi.1.2 ⟨j,by simp [h]⟩
        rw [hn'] at this
        simp [hsj] at this
        exact this hij |>.elim
      simp [hsj] at hij
      have hi:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_plus_inf i).nonempty)
      simp at hi
      set mni:=Nat.min {n | n ∈ A_plus ∧ ∀ (i_1 : Fin i), n ≠ n' ↑i_1}
      have hj:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_minus_inf j).nonempty)
      simp at hj
      set mnj:=Nat.min {n | n ∈ A_minus ∧ ∀ (i_1 : Fin j), n ≠ n' ↑i_1}
      have:=hi.1.1
      simp [A_plus,hij] at this
      have:=hj.1.1
      simp [A_minus] at this
      linarith
    simp [hsi] at hij
    rw [hn'] at hij
    by_cases hsj:∑ x:Fin j,a (n' x)<L
    . simp [hsj] at hij
      have hi:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_minus_inf i).nonempty)
      simp at hi
      set mni:=Nat.min {n | n ∈ A_minus ∧ ∀ (i_1 : Fin i), n ≠ n' ↑i_1}
      have hj:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_plus_inf j).nonempty)
      simp at hj
      set mnj:=Nat.min {n | n ∈ A_plus ∧ ∀ (i_1 : Fin j), n ≠ n' ↑i_1}
      have:=hi.1.1
      simp [A_minus,hij] at this
      have:=hj.1.1
      simp [A_plus] at this
      linarith
    simp [hsj] at hij
    have hi:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_minus_inf i).nonempty)
    simp at hi
    set mni:=Nat.min {n | n ∈ A_minus ∧ ∀ (i_1 : Fin i), n ≠ n' ↑i_1}
    have hj:=Nat.min_spec (Set.nonempty_coe_sort.mp (hn'_minus_inf j).nonempty)
    simp at hj
    set mnj:=Nat.min {n | n ∈ A_minus ∧ ∀ (i_1 : Fin j), n ≠ n' ↑i_1}
    rcases lt_trichotomy i j with h|h|h
    . have:=hj.1.2 ⟨i,by simp [h]⟩
      rw [hn'] at this
      simp [hsi] at this
      exact this hij.symm |>.elim
    . exact h
    have:=hi.1.2 ⟨j,by simp [h]⟩
    rw [hn'] at this
    simp [hsj] at this
    exact this hij |>.elim
  have h_case_I : Infinite { j | ∑ i:Fin j, a (n' i) < L } := by
    by_contra
    simp only [not_infinite_iff_finite] at this
    choose N₀ hN₀ using Nat.finite_max this
    simp at hN₀
    replace hN₀:∀n>N₀,∑ i:Fin n,a (n' i)≥L:=by
      intro n hn
      by_contra
      simp at this
      specialize hN₀ n this
      linarith
    apply h2
    refine ⟨a_minus,ha_minus_bij,?_⟩
    simp [absConverges]
    have hnneg:(fun n↦a (a_minus n):Series).abs.nonneg:=by
      intro n
      simp
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp
      simp [hn]
    apply converges_of_nonneg_iff hnneg|>.mpr
    have hi₀:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf (N₀+1)).nonempty
    set i₀:=Nat.min {n|n∈A_minus∧∀i:Fin (N₀+1),n≠n' i}
    simp at hi₀
    let g:=Equiv.ofBijective _ ha_minus_bij
    let ν₀:=g.symm ⟨i₀,hi₀.1.1⟩
    let Spre:=(fun n↦a (a_minus n):Series).abs.partial ν₀
    have hSν₀:=hN₀ (N₀+2) (by simp)
    set Sν₀:=∑ i:Fin (N₀+2),a (n' i)
    use Spre+(Sν₀-L)
    intro n
    by_cases hn:n≤ν₀
    . have hmono:=Series.partial_of_nonneg hnneg
      apply (hmono hn).trans
      simp [Spre,hSν₀]
    lift n to ℕ using by omega
    simp at hn
    simp [Series.partial]
    rw [
      show Icc 0 n=Icc 0 ν₀∪Icc (ν₀+1) n by
        ext i
        simp
        omega,
      sum_union (by
        rw [disjoint_left]
        intro i hil hir
        simp at hil hir
        omega
      ),
      show ∑ x∈Icc 0 ν₀,|a (a_minus x)|=Spre by
        simp [Spre,Series.partial],
      show ∑ x∈Icc (ν₀+1) n,|a (a_minus x)|=∑ x∈Icc (ν₀+1) n,(-1)•(a (a_minus x)) by
        congr
        ext x
        simp
        have:=a_minus x |>.property
        simp only [A_minus,Set.mem_setOf] at this
        exact this.le,
      ←smul_sum,
    ]
    simp
    have hshift:∀n,a_minus (ν₀+n)=Nat.min {x|x∈A_minus∧∀i:Fin (N₀+1+n),x≠n' i}:=by
      intro n
      induction n with
      | zero=> simp [ν₀,show a_minus=g.toFun by rfl,i₀]
      | succ n ih=>
        have hpre:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf (N₀+1+n)).nonempty
        set pre:=Nat.min {x | x ∈ A_minus ∧ ∀ (i : Fin (N₀ + 1 + n)), x ≠ n' ↑i}
        rw [←ih] at hpre
        simp at hpre
        symm
        apply Nat.min_eq (Set.nonempty_coe_sort.mp (hn'_minus_inf (N₀+1+(n+1))).nonempty)
        simp
        constructor
        . intro i
          rw [hn']
          by_cases h:∑ j:Fin i,a (n' j)<L
          . simp [h]
            have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf i).nonempty
            simp at this
            set R:=Nat.min {n_1 | n_1 ∈ A_plus ∧ ∀ (i_1 : Fin ↑i), ¬n_1 = n' ↑i_1}
            replace this:=this.1.1
            simp [A_plus] at this
            intro h
            set L:=a_minus (ν₀+(n+1))
            rw [←h] at this
            have:=L.property
            simp only [A_minus,Set.mem_setOf] at this
            linarith
          simp [h]
          intro h
          have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf i).nonempty
          simp at this
          set R:=Nat.min {n_1 | n_1 ∈ A_minus ∧ ∀ (i_1 : Fin ↑i), ¬n_1 = n' ↑i_1}
          replace this:=this.2
          rw [←h] at this
          specialize this (a_minus (ν₀+n)) (by simp) (by
            intro j
            have:=hpre.1 ⟨j,by omega⟩
            simp only at this
            exact this
          )
          simp [ha_minus_mono.le_iff_le] at this
        intro x hx h
        have:=hpre.2 x hx (by
          intro j
          have:=h ⟨j,by omega⟩
          simp only at this
          exact this
        )
        specialize h ⟨N₀+1+n,by omega⟩
        simp at h
        rw [hn' ] at h
        specialize hN₀ (N₀+1+n) (by omega)
        simp [not_lt_of_ge hN₀] at h
        simp [pre] at ih
        rw [←ih] at h
        replace h:a_minus (ν₀+n)<x:=by omega
        by_contra
        simp at this
        let ν:=g.symm ⟨x,hx⟩
        simp [show x=a_minus ν by simp [ν,show a_minus=g.toFun by rfl],ha_minus_mono.lt_iff_lt] at h this
        omega
    have:∀n,Sν₀+∑ x∈Icc (ν₀+1) (ν₀+n),a (a_minus x)=∑ i:Fin (N₀+2+n),a (n' i):=by
      intro n
      induction n with
      | zero=>simp [Sν₀]
      | succ n ih=>
        rw [←add_assoc,Finset.sum_Icc_succ_top (by omega),←add_assoc,ih,
          show N₀+2+(n+1)=N₀+2+n+1 by ring,Fin.sum_univ_castSucc
        ]
        simp
        specialize hn' (N₀+2+n)
        specialize hN₀ (N₀+2+n) (by omega)
        simp [not_lt_of_ge hN₀] at hn'
        rw [hn']
        congr
        have:=hshift (n+1)
        rw [←add_assoc,show N₀+1+(n+1)=N₀+2+n by ring] at this
        exact this
    specialize this (n-ν₀)
    simp [hn.le] at this
    rw [this]
    exact hN₀ _ (by omega)
  have h_case_II : Infinite { j | ∑ i:Fin j, a (n' i) ≥ L } := by
    by_contra
    simp only [not_infinite_iff_finite] at this
    choose N₀ hN₀ using Nat.finite_max this
    simp at hN₀
    replace hN₀:∀n>N₀,∑ i:Fin n,a (n' i)<L:=by
      intro n hn
      by_contra
      simp at this
      specialize hN₀ n this
      linarith
    apply h1
    refine ⟨a_plus,ha_plus_bij,?_⟩
    simp [absConverges]
    have hnneg:(fun n↦a (a_plus n):Series).abs.nonneg:=by
      intro n
      simp
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp
      simp [hn]
    apply converges_of_nonneg_iff hnneg|>.mpr
    have hi₀:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf (N₀+1)).nonempty
    set i₀:=Nat.min {n|n∈A_plus∧∀i:Fin (N₀+1),n≠n' i}
    simp at hi₀
    let g:=Equiv.ofBijective _ ha_plus_bij
    let ν₀:=g.symm ⟨i₀,hi₀.1.1⟩
    let Spre:=(fun n↦a (a_plus n):Series).abs.partial ν₀
    have hSν₀:=hN₀ (N₀+2) (by simp)
    set Sν₀:=∑ i:Fin (N₀+2),a (n' i)
    use Spre+(L-Sν₀)
    intro n
    by_cases hn:n≤ν₀
    . have hmono:=Series.partial_of_nonneg hnneg
      apply (hmono hn).trans
      simp [Spre,hSν₀.le]
    lift n to ℕ using by omega
    simp at hn
    simp [Series.partial]
    rw [
      show Icc 0 n=Icc 0 ν₀∪Icc (ν₀+1) n by
        ext i
        simp
        omega,
      sum_union (by
        rw [disjoint_left]
        intro i hil hir
        simp at hil hir
        omega
      ),
      show ∑ x∈Icc 0 ν₀,|a (a_plus x)|=Spre by
        simp [Spre,Series.partial],
      show ∑ x∈Icc (ν₀+1) n,|a (a_plus x)|=∑ x∈Icc (ν₀+1) n,a (a_plus x) by
        congr
        ext x
        simp
        have:=a_plus x |>.property
        simp only [A_plus,Set.mem_setOf] at this
        exact this.le,
    ]
    simp
    have hshift:∀n,a_plus (ν₀+n)=Nat.min {x|x∈A_plus∧∀i:Fin (N₀+1+n),x≠n' i}:=by
      intro n
      induction n with
      | zero=> simp [ν₀,show a_plus=g.toFun by rfl,i₀]
      | succ n ih=>
        have hpre:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf (N₀+1+n)).nonempty
        set pre:=Nat.min {x | x ∈ A_plus ∧ ∀ (i : Fin (N₀ + 1 + n)), x ≠ n' ↑i}
        rw [←ih] at hpre
        simp at hpre
        symm
        apply Nat.min_eq (Set.nonempty_coe_sort.mp (hn'_plus_inf (N₀+1+(n+1))).nonempty)
        simp
        constructor
        . intro i
          rw [hn']
          by_cases h:¬(∑ j:Fin i,a (n' j)<L)
          . simp [h]
            have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf i).nonempty
            simp at this
            set R:=Nat.min {n_1 | n_1 ∈ A_minus ∧ ∀ (i_1 : Fin ↑i), ¬n_1 = n' ↑i_1}
            replace this:=this.1.1
            simp [A_minus] at this
            intro h
            set L:=a_plus (ν₀+(n+1))
            rw [←h] at this
            have:=L.property
            simp only [A_plus,Set.mem_setOf] at this
            linarith
          simp at h
          simp [h]
          intro h
          have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf i).nonempty
          simp at this
          set R:=Nat.min {n_1 | n_1 ∈ A_plus ∧ ∀ (i_1 : Fin ↑i), ¬n_1 = n' ↑i_1}
          replace this:=this.2
          rw [←h] at this
          specialize this (a_plus (ν₀+n)) (by simp) (by
            intro j
            have:=hpre.1 ⟨j,by omega⟩
            simp only at this
            exact this
          )
          simp [ha_plus_mono.le_iff_le] at this
        intro x hx h
        have:=hpre.2 x hx (by
          intro j
          have:=h ⟨j,by omega⟩
          simp only at this
          exact this
        )
        specialize h ⟨N₀+1+n,by omega⟩
        simp at h
        rw [hn' ] at h
        specialize hN₀ (N₀+1+n) (by omega)
        simp [hN₀] at h
        simp [pre] at ih
        rw [←ih] at h
        replace h:a_plus (ν₀+n)<x:=by omega
        by_contra
        simp at this
        let ν:=g.symm ⟨x,hx⟩
        simp [show x=a_plus ν by simp [ν,show a_plus=g.toFun by rfl],ha_plus_mono.lt_iff_lt] at h this
        omega
    have:∀n,Sν₀+∑ x∈Icc (ν₀+1) (ν₀+n),a (a_plus x)=∑ i:Fin (N₀+2+n),a (n' i):=by
      intro n
      induction n with
      | zero=>simp [Sν₀]
      | succ n ih=>
        rw [←add_assoc,Finset.sum_Icc_succ_top (by omega),←add_assoc,ih,
          show N₀+2+(n+1)=N₀+2+n+1 by ring,Fin.sum_univ_castSucc
        ]
        simp
        specialize hn' (N₀+2+n)
        specialize hN₀ (N₀+2+n) (by omega)
        simp [hN₀] at hn'
        rw [hn']
        congr
        have:=hshift (n+1)
        rw [←add_assoc,show N₀+1+(n+1)=N₀+2+n by ring] at this
        exact this
    specialize this (n-ν₀)
    simp [hn.le] at this
    rw [le_sub_iff_add_le,add_comm,this]
    exact hN₀ _ (by omega) |>.le
  have hn'_surj : Surjective n' := by
    intro j
    by_contra h
    simp at h
    have h1:∃j',n' j'>j∧∑ i:Fin j',a (n' i)<L:=by
      by_contra h
      simp at h
      have:{n|∑ i:Fin n,a (n' i)<L}={n|n' n≤j∧∑ i:Fin n,a (n' i)<L}:=by
        ext n
        simp
        intro hn
        by_contra
        simp at this
        specialize h n this
        linarith
      rw [this] at h_case_I
      apply not_finite_iff_infinite.mpr h_case_I
      apply Finite.of_injective (fun n:{n|n' n≤j∧∑ i:Fin n,a (n' i)<L}↦(⟨n' n,by
        have:=n.property
        simp only [Set.mem_setOf] at this
        omega
      ⟩:Fin (j+1)))
      intro n m hnm
      simp at hnm
      apply hn'_inj at hnm
      grind
    have h2:∃j',n' j'>j∧∑ i:Fin j',a (n' i)≥L:=by
      by_contra h
      simp at h
      have:{n|∑ i:Fin n,a (n' i)≥L}={n|n' n≤j∧∑ i:Fin n,a (n' i)≥L}:=by
        ext n
        simp
        intro hn
        by_contra
        simp at this
        specialize h n this
        linarith
      rw [this] at h_case_II
      apply not_finite_iff_infinite.mpr h_case_II
      apply Finite.of_injective (fun n:{n|n' n≤j∧∑ i:Fin n,a (n' i)≥L}↦(⟨n' n,by
        have:=n.property
        simp only [Set.mem_setOf] at this
        omega
      ⟩:Fin (j+1)))
      intro n m hnm
      simp at hnm
      apply hn'_inj at hnm
      grind
    by_cases hj:a j≥0
    . choose j' hj' h1 using h1
      specialize hn' j'
      simp [h1] at hn'
      have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf j').nonempty
      simp at this
      rw [←hn'] at this
      replace this:=this.2
      specialize this j (by simp [A_plus,hj]) (by
        intro i
        exact Ne.symm <|h i
      )
      linarith
    simp at hj
    choose j' hj' h2 using h2
    specialize hn' j'
    simp [not_lt_of_ge h2] at hn'
    have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf j').nonempty
    simp at this
    rw [←hn'] at this
    replace this:=this.2
    specialize this j (by simp [A_minus,hj]) (by
      intro i
      exact Ne.symm <|h i
    )
    linarith
  have hconv : atTop.Tendsto (a ∘ n') (nhds 0) := by
    replace ha:=decay_of_converges ha
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    specialize ha ε hε
    choose N hN using ha
    let M:=N.toNat
    let g:=Equiv.ofBijective _ ⟨hn'_inj,hn'_surj⟩
    let A:=range (M+1) |>.image g.symm
    let N':=A.max' (by simp [A])
    use N'+1
    intro n hn
    specialize hN (n' n) (by
      apply (show N≤M by omega).trans
      simp
      by_contra h
      simp at h
      replace h:g.symm (n' n)∈A:=by
        simp [A,h.le]
      simp [show n'=g.toFun by rfl] at h
      have:=le_max' _ n h
      omega
    )
    simp at hN ⊢
    exact hN
  have hsum : (a ∘ n':Series).convergesTo L := by
    simp [convergesTo,Metric.tendsto_atTop] at hconv ⊢
    intro ε hε
    specialize hconv ε hε
    choose N hN using hconv
    have:∃N₀,N₀≥N∧∑ i:Fin N₀,a (n' i)<L∧∑ i:Fin (N₀+1),a (n' i)≥L:=by
      choose N₀ hN₀ hNN₀ using (Set.infinite_coe_iff.mp h_case_I).exists_gt N
      have h1:=Set.infinite_coe_iff.mp h_case_II |>.exists_gt N₀
      have hN₁:=Nat.find_spec h1
      set N₁:=Nat.find h1
      simp at hN₁
      have:N₁≥1:=by omega
      refine ⟨N₁-1,by omega,?_,by rw [show N₁-1+1=N₁ by simp [this]]; exact hN₁.1⟩
      by_contra h
      simp at h
      have:=Nat.find_min' h1 (m:=N₁-1) (by
        simp [h]
        rw [lt_iff_le_and_ne]
        constructor
        . omega
        intro h01
        simp at hN₀
        rw [h01] at hN₀
        linarith
      )
      simp only [N₁] at this
      omega
    choose N₀ hN₀ using this
    use N₀
    intro n hn
    lift n to ℕ using by omega
    simp [Series.partial]
    have:∀n,dist (∑ x:Fin (N₀+1+n),a (n' x)) L<ε:=by
      intro n
      induction n with
      | zero=>
        simp
        simp [dist,abs_lt]
        constructor
        . linarith
        rw [Fin.sum_univ_castSucc]
        simp
        specialize hN N₀ (by omega)
        rw [abs_lt] at hN
        linarith
      | succ n ih=>
        rw [←add_assoc,Fin.sum_univ_castSucc]
        specialize hN (N₀+1+n) (by omega)
        simp [dist,abs_lt] at ih hN ⊢
        set pre:=∑ x:Fin (N₀+1+n),a (n' x)
        by_cases h:pre<L
        . have:a (n' (N₀+1+n))≥0:=by
            rw [hn']
            simp [pre] at h
            simp [h]
            have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_plus_inf (N₀+1+n)).nonempty
            simp at this
            set cur:=(Nat.min {n_1 | n_1 ∈ A_plus ∧ ∀ (i : Fin (N₀ + 1 + n)), ¬n_1 = n' ↑i})
            replace this:=this.1.1
            simp [A_plus] at this
            exact this
          grind
        have:a (n' (N₀+1+n))<0:=by
          rw [hn']
          simp [pre] at h
          simp [not_lt_of_ge h]
          have:=Nat.min_spec <| Set.nonempty_coe_sort.mp (hn'_minus_inf (N₀+1+n)).nonempty
          simp at this
          set cur:=(Nat.min {n_1 | n_1 ∈ A_minus ∧ ∀ (i : Fin (N₀ + 1 + n)), ¬n_1 = n' ↑i})
          replace this:=this.1.1
          simp [A_minus] at this
          exact this
        grind
    specialize this (n-N₀)
    rw [
      Fin.sum_univ_eq_sum_range (fun n↦a (n' n)) (N₀+1+(n-N₀)),
      show range (N₀+1+(n-N₀))=Icc 0 n by grind,
    ] at this
    exact this
  use n'
  refine ⟨ ⟨ hn'_inj, hn'_surj ⟩, ?_ ⟩; convert hsum

/-- Exercise 8.2.6 -/
theorem permute_diverges_of_divergent {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges)  :
  ∃ f : ℕ → ℕ,  Bijective f ∧ atTop.Tendsto (fun N ↦ ((a ∘ f:Series).partial N : EReal)) (nhds ⊤) := by
  choose h1 h2 using divergent_parts_of_divergent ha ha'
  set A_plus := { n | a n ≥ 0 }
  set A_minus := {n | a n < 0 }
  have hdisj : Disjoint A_plus A_minus := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext; simp [A_plus, A_minus]
  have hunion : A_plus ∪ A_minus = .univ := by
    ext; simp [A_plus, A_minus]; grind
  have hA_plus_inf : Infinite A_plus := condConverges.infinite_plus ⟨ha,ha'⟩
  have hA_minus_inf : Infinite A_minus := condConverges.infinite_minus ⟨ha,ha'⟩
  obtain ⟨ a_plus, ha_plus_bij, ha_plus_mono ⟩ := (Nat.monotone_enum_of_infinite A_plus).exists
  obtain ⟨ a_minus, ha_minus_bij, ha_minus_mono ⟩ := (Nat.monotone_enum_of_infinite A_minus).exists
  let gpl:=Equiv.ofBijective _ ha_plus_bij
  let gmin:=Equiv.ofBijective _ ha_minus_bij
  have hdicho:∀n m,(a_plus n).val≠(a_minus m):=by
    intro n m h
    have:=a_plus n |>.property
    simp only [A_plus,Set.mem_setOf,h] at this
    have:=a_minus m |>.property
    simp only [A_minus,Set.mem_setOf] at this
    linarith
  have hpartial:∀S,∃N:ℕ,(fun n↦a (a_plus n):Series).partial N>S:=by
    by_contra h
    simp at h
    choose S hS using h
    apply h1
    refine ⟨a_plus,ha_plus_bij,?_⟩
    simp [absConverges]
    apply converges_of_nonneg_iff (by grind) |>.mpr
    use S
    intro N
    by_cases hN:N<0
    . specialize hS 0
      simp [Series.partial,hN] at hS ⊢
      apply le_trans _ hS
      have:=a_plus 0 |>.property
      simp only [A_plus,Set.mem_setOf] at this
      exact this
    lift N to ℕ using by omega
    specialize hS N
    rw [
      show (fun n↦a (a_plus n):Series).abs=fun n↦a (a_plus n) by
        ext n
        . rfl
        by_cases hn:0≤n
        . lift n to ℕ using hn
          simp
          have:=a_plus n |>.property
          simp only [A_plus,Set.mem_setOf] at this
          exact this
        simp [hn],
    ]
    exact hS
  set a':ℕ→ℝ:=(fun n↦a (a_plus n))
  have ha':(a':Series).nonneg:=by
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp
      have:=a_plus n |>.property
      simp only [A_plus,Set.mem_setOf] at this
      exact this
    simp [hn]
  have ha'_mono:=partial_of_nonneg ha'
  let fidx:ℕ→ℕ:=Nat.rec
    (hpartial (1-a (a_minus 0)) |>.choose)
    (fun n prev↦
      hpartial (((a':Series).partial prev)+1-a (a_minus (n+1))) |>.choose)
  have hfidx_succ(n:ℕ):fidx (n+1)=(hpartial (((a':Series).partial (Int.ofNat (fidx n)))+1-a (a_minus (n+1)))).choose:=by rfl
  have hfidx:StrictMono fidx:=by
    have hsucc:∀n,fidx (n+1)>fidx n:=by
      intro n
      rw [
        hfidx_succ,
      ]
      have hsucc:=(hpartial (((a':Series).partial (Int.ofNat (fidx n)))+1-a (a_minus (n+1)))).choose_spec
      set succ:=(hpartial (((a':Series).partial (Int.ofNat (fidx n)))+1-a (a_minus (n+1)))).choose
      simp at hsucc
      by_contra h
      simp at h
      replace h:=ha'_mono (show (succ:ℤ)≤Int.ofNat (fidx n) by simp [h])
      simp at h
      replace h:=lt_of_lt_of_le hsucc h
      rw [sub_eq_add_neg,add_assoc] at h
      simp at h
      have:=a_minus (n+1) |>.property
      simp only [A_minus,Set.mem_setOf] at this
      linarith
    intro n m hnm
    have:∀i>0,fidx n<fidx (n+i):=by
      intro i
      induction i with
      | zero=>simp
      | succ i ih=>
        intro _
        by_cases hi:i>0
        . specialize ih hi
          rw [←add_assoc]
          specialize hsucc (n+i)
          exact ih.trans hsucc
        simp at hi
        simp [hi]
        exact hsucc n
    specialize this (m-n) (by simp [hnm])
    simp [hnm.le] at this
    exact this
  have hinf(n:ℕ):∃x,(fidx x)+(x+1)≥n:=by
    use n
    omega
  let lowbd(n:ℕ):=Nat.find (hinf n)
  have hinf'(n:ℕ):∃ x,(fidx x)+0≥n:=by
    use n
    exact strictMono_ge_n hfidx _
  let lowbd'(n:ℕ):=Nat.find (hinf' n)
  have hlowbd(m:ℕ):lowbd ((fidx m)+(m+1))=m:=by
    simp [lowbd]
    apply Nat.find_eq_iff _ |>.mpr
    simp
    intro n hn
    specialize hfidx hn
    linarith
  have hlowbd'(n:ℕ) (hn:n≠(fidx (lowbd n))+((lowbd n)+1)):lowbd' (n-(lowbd n))=lowbd n:=by
    simp [lowbd']
    apply Nat.find_eq_iff _ |>.mpr
    have:=Nat.find_spec (hinf n)
    change (fidx (lowbd n))+((lowbd n)+1)≥n at this
    simp [le_iff_lt_or_eq,hn] at this
    rw [←add_assoc] at this
    simp at this
    simp [this]
    intro m hm
    replace this:=Nat.find_min (hinf n) (show (lowbd n)-1<lowbd n by omega)
    simp [show lowbd n≥1 by omega] at this
    apply lt_of_le_of_lt _ this
    simp
    apply hfidx.le_iff_le.mpr
    omega
  let toF:ℕ→ℕ:=fun n↦
      let m:=lowbd n
      if n=(fidx m)+(m+1) then a_minus m |>.val
      else a_plus (n-m) |>.val
  let invF:ℕ→ℕ:=fun ν↦
      if h:a ν<0 then
        let m:=gmin.symm ⟨ν,by simp [A_minus,h]⟩
        (fidx m)+(m+1)
      else
        let n':=gpl.symm ⟨ν,by simp at h; simp [A_plus,h]⟩
        let m':=lowbd' n'
        n'+m'
  let f:Equiv ℕ ℕ:={
    toFun:=toF
    invFun:=invF
    left_inv:=by
      intro n
      simp [toF]
      set m:=lowbd n
      by_cases hn:n=(fidx m)+(m+1)
      . simp [hn,invF]
        have:=a_minus m |>.property
        simp only [A_minus,Set.mem_setOf] at this
        simp [this]
        simp [show a_minus=gmin.toFun by rfl]
      simp [hn,invF]
      have:=a_plus (n-m) |>.property
      simp only [A_plus,Set.mem_setOf] at this
      simp [not_lt_of_ge this]
      simp [show a_plus=gpl.toFun by rfl]
      have hmn:=Nat.find_min' (hinf n) (m:=n) (by omega)
      change m≤n at hmn
      specialize hlowbd' n hn
      change lowbd' (n-m)=m at hlowbd'
      simp [hlowbd',hmn]
    right_inv:=by
      intro ν
      simp [invF]
      by_cases hν:a ν<0
      . simp [hν,toF]
        set m:=gmin.symm ⟨ν,by simp [A_minus,hν]⟩
        specialize hlowbd m
        simp [hlowbd]
        simp [m,show a_minus=gmin.toFun by rfl]
      simp [hν,toF]
      set n':=gpl.symm ⟨ν,by simp at hν; simp [A_plus,hν]⟩
      set n:=n'+lowbd' n'
      rw [
        show lowbd n=lowbd' n' by
          simp [lowbd]
          apply Nat.find_eq_iff _ |>.mpr
          constructor
          . simp [n]
            have:=Nat.find_spec (hinf' n')
            simp at this
            change n'≤fidx (lowbd' n') at this
            linarith
          intro m hm
          simp [n]
          have:=Nat.find_min (hinf' n') (show (lowbd' n')-1<lowbd' n' by omega)
          simp at this
          replace this:=lt_of_le_of_lt (hfidx.le_iff_le.mpr (show m≤(lowbd' n')-1 by omega)) this
          linarith
      ]
      simp [
        show ¬(n=(fidx (lowbd' n'))+((lowbd' n')+1)) by
          have:=Nat.find_spec (hinf' n')
          simp at this
          change n'≤fidx (lowbd' n') at this
          simp [n]
          linarith
      ]
      simp [n,n',show a_plus=gpl.toFun by rfl]
  }
  refine ⟨f,f.bijective,?_⟩
  rw [EReal.tendsto_nhds_top_iff_real]
  simp [Filter.eventually_atTop]
  intro M
  choose M' hM' using exists_nat_gt M
  use Int.ofNat (fidx M')+(M'+1)
  intro n hn
  simp at hn
  lift n to ℕ using by omega
  replace hn:(fidx M')+(M'+1)≤n:=mod_cast hn
  have hsubarr:∀n,∑ i∈Icc ((fidx n)+(n+1)+1) ((fidx (n+1))+(n+1)+1),a (f i)>1:=by
    intro n
    have:=hfidx (show n<n+1 by simp)
    rw [
      sum_Icc_succ_top (by omega),
      show a (f (fidx (n+1)+(n+1)+1))=a (a_minus (n+1)) by
        congr
        specialize hlowbd (n+1)
        rw [←add_assoc] at hlowbd
        simp [f,toF,hlowbd]
        ring_nf
        simp,
      hfidx_succ,
    ]
    have hsucc:=(hpartial (((a':Series).partial (Int.ofNat (fidx n)))+1-a (a_minus (n+1)))).choose_spec
    set succ:=(hpartial (((a':Series).partial (Int.ofNat (fidx n)))+1-a (a_minus (n+1)))).choose
    simp [Series.partial] at hsucc
    set pre:=fidx n
    have:=hfidx (show n<n+1 by simp)
    change pre<succ at this
    rw [
      show Icc 0 succ=Icc 0 pre∪Icc (pre+1) succ by
        ext i
        simp
        omega,
      sum_union (by
        rw [disjoint_left]
        intro i hil hir
        simp at hil hir
        omega
      ),
      sub_eq_add_neg,
      add_assoc
    ] at hsucc
    simp at hsucc
    apply lt_of_lt_of_eq hsucc
    simp
    set k:=n+1
    have:=sum_image (s:=Icc (pre+1) succ) (g:=fun i↦i+k) (f:=fun i↦a (f i)) (by
      intro i hi j hj hij
      simp at hij
      exact hij
    )
    simp at this
    rw [show pre+k+1=pre+1+k by ring,this]
    apply sum_congr rfl
    intro x hx
    simp at hx
    simp [f,toF,
      show lowbd (x+k)=k by
        simp [lowbd]
        apply Nat.find_eq_iff _ |>.mpr
        constructor
        . change _≤succ+(k+1)
          omega
        intro l hl
        simp
        simp [k] at hl
        have:=hfidx.le_iff_le.mpr hl
        replace this:=lt_of_le_of_lt this hx.1
        omega,
      show x+k≠fidx k+(k+1) by change _≠succ+(k+1); omega,
      a'
    ]
  have hind:∀n,∑ i∈Icc 0 ((fidx n)+(n+1)),a (f i)>n+1:=by
    intro n
    induction n with
    | zero=>
      simp
      rw [
        sum_Icc_succ_top (by omega),
        show a (f ((fidx 0)+1))=a (a_minus 0) by
          congr
          simp [f,toF,hlowbd 0],
      ]
      simp [fidx]
      have hm:=hpartial (1-a (a_minus 0)) |>.choose_spec
      set m:=hpartial (1-a (a_minus 0)) |>.choose
      simp [Series.partial,sub_lt_iff_lt_add] at hm
      apply lt_of_lt_of_eq hm
      simp
      apply sum_congr rfl
      intro x hx
      simp at hx
      simp [a',f,toF,
        show lowbd x=0 by
          simp [lowbd]
          change x≤m+1
          omega,
        show x≠(fidx 0)+1 by
          change x≠m+1
          omega,
      ]
    | succ n ih=>
      simp
      have:=hfidx (show n<1+n by simp)
      specialize hsubarr n
      set pre:=fidx n+(n+1)
      ring_nf at hsubarr ⊢
      set succ:=2+n+(fidx (1+n))
      rw [
        show Icc 0 succ=Icc 0 pre∪Icc (1+pre) succ by
          ext i
          simp
          omega,
        sum_union (by
          rw [disjoint_left]
          intro i hil hir
          simp at hil hir
          omega
        ),
      ]
      linarith
  specialize hind M'
  simp [Series.partial]
  apply lt_of_lt_of_le (show M<M'+1 by linarith)
  apply hind.le.trans
  set n₀:=(fidx M')+(M'+1)
  have:∀n,∑ i∈Icc 0 n₀,a (f i)≤∑ i∈Icc 0 (n₀+n),a (f i):=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      by_cases h:n=0
      . simp [h]
      set m:=lowbd (n₀+n)
      by_cases hm:n₀+n=(fidx m)+(m+1)
      . by_cases h:m=0
        . simp [h,n₀] at hm
          have:M'=0:=by
            by_contra
            replace this:M'>0:=by omega
            have:=hfidx this
            linarith
          simp [this] at hm
          omega
        let m':=m-1
        rw [
          show m=m'+1 by omega
        ] at hm
        rw [hm]
        specialize hsubarr m'
        set pre:=(fidx m')+(m'+1)
        ring_nf at hsubarr hm ⊢
        set succ:=2+m'+fidx (1+m')
        have:=hfidx (show m'<1+m' by omega)
        replace this:pre<succ:=by omega
        rw [
          show Icc 0 succ=Icc 0 pre∪Icc (1+pre) succ by
            ext i
            simp
            omega,
          sum_union (by
            rw [disjoint_left]
            intro i hil hir
            simp at hil hir
            omega
          ),
        ]
        have hpre:pre≥n₀:=by
          by_contra h
          simp [pre,n₀] at h
          replace h:m'<M':=by
            by_contra
            simp at this
            have:=hfidx.monotone this
            linarith
          replace hm:n₀<succ:=by omega
          simp [n₀,succ] at hm
          replace hm:M'<1+m':=by
            by_contra
            simp at this
            have:=hfidx.monotone this
            linarith
          omega
        specialize ih (pre-n₀) (by omega)
        simp [hpre] at ih
        apply ih.trans
        simp
        linarith
      rw [show n₀+n=n₀+n-1+1 by omega,sum_Icc_succ_top (by omega)]
      specialize ih (n-1) (by omega)
      rw [show n₀+(n-1)=n₀+n-1 by omega] at ih
      apply ih.trans
      simp only [m] at hm
      simp [show n₀+n-1+1=n₀+n by omega,f,toF,hm]
      grind
  specialize this (n-n₀)
  simp [hn] at this
  exact this

theorem permute_diverges_of_divergent' {a: ℕ → ℝ} (ha: (a:Series).converges)
  (ha': ¬ (a:Series).absConverges)  :
  ∃ f : ℕ → ℕ,  Bijective f ∧ atTop.Tendsto (fun N ↦ ((a ∘ f:Series).partial N : EReal)) (nhds ⊥) := by
  let b : ℕ → ℝ := fun n => -a n
  have hb : (b : Series).converges := by
    obtain ⟨L, hL⟩ := ha
    replace hL:=hL.smul (c:=-1)
    simp [smul_coe] at hL
    simp [b]
    use -L
  have hb' : ¬ (b : Series).absConverges := by
    intro h
    apply ha'
    simp [absConverges] at h ⊢
    rw [
      show (a:Series).abs=(b:Series).abs by grind
    ]
    exact h

  obtain ⟨f, hf, htop⟩ :=
    permute_diverges_of_divergent (a := b) hb hb'

  refine ⟨f, hf, ?_⟩
  rw [EReal.tendsto_nhds_top_iff_real] at htop
  rw [EReal.tendsto_nhds_bot_iff_real]
  simp [Filter.eventually_atTop] at htop ⊢
  intro M
  specialize htop (-M)
  choose N hN using htop
  use N
  intro n hn
  specialize hN n hn
  rw [
    show (fun n↦b (f n):Series).partial n=-(fun n↦a (f n):Series).partial n by
      rw [eq_neg_iff_add_eq_zero]
      simp [Series.partial,←sum_add_distrib]
      apply sum_eq_zero
      simp [b]
      grind,
  ] at hN
  simp at hN
  exact hN

end Chapter8
