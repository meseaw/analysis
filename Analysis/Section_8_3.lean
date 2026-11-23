import Mathlib.Tactic
import Analysis.Section_8_1
import Analysis.Section_8_2

/-!
# Analysis I, Section 8.3: Uncountable sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Uncountable sets.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

-/

namespace Chapter8

/-- Theorem 8.3.1 -/
theorem EqualCard.power_set_false (X:Type) : ¬ EqualCard X (Set X) := by
  -- This proof is written to follow the structure of the original text.
  by_contra!; choose f hf using this
  set A := {x | x ∉ f x }; choose x hx using hf.2 A
  by_cases h : x ∈ A <;> have h' := h
  . simp [A] at h'; simp_all
  rw [←hx] at h'
  have : x ∈ A := by simp [A, h']
  contradiction

theorem Uncountable.iff (X:Type) : Uncountable X ↔ ¬ AtMostCountable X := by
  rw [AtMostCountable.iff, uncountable_iff_not_countable]


theorem Uncountable.equiv {X Y: Type} (hXY : EqualCard X Y) :
  Uncountable X ↔ Uncountable Y := by
    simp [Uncountable.iff, AtMostCountable.equiv hXY]

/-- Corollary 8.3.3 -/
theorem Uncountable.power_set_nat : Uncountable (Set ℕ) := by
  -- This proof is written to follow the structure of the original text.
  rw [Uncountable.iff]
  unfold AtMostCountable
  have : ¬ CountablyInfinite (Set ℕ) := by
    have := EqualCard.power_set_false ℕ
    contrapose! this; exact this.symm
  have : ¬ Finite (Set ℕ) := by
    by_contra!
    have : Finite ((fun x:ℕ ↦ ({x}:Set ℕ)) '' .univ) := Finite.Set.subset (s := .univ) (by aesop)
    replace : Finite ℕ := by
      apply Finite.of_finite_univ
      rw [←Set.finite_coe_iff]
      apply Finite.Set.finite_of_finite_image (f := fun x ↦ ({x}:Set ℕ))
      intro _ _ _ _ _; aesop
    have hinf : ¬ Finite ℕ := by rw [not_finite_iff_infinite]; infer_instance
    contradiction
  tauto

open Real in
/-- Corollary 8.3.4 -/
theorem Uncountable.real : Uncountable ℝ := by
  -- This proof is written to follow the structure of the original text.
  set a : ℕ → ℝ := fun n ↦ (10:ℝ)^(-(n:ℝ))
  set f : Set ℕ → ℝ := fun A ↦ ∑' n:A, a n
  have hsummable (A: Set ℕ) : Summable (fun n:A ↦ a n) := by
    apply Summable.subtype (f := a)
    convert summable_geometric_of_lt_one (?_:0 ≤ (1/10:ℝ)) ?_ using 2 with n <;> try norm_num
    unfold a
    rw [one_div_pow, rpow_neg, one_div]; simp; norm_num
  have h_decomp {A B C: Set ℕ} (hC : C = A ∪ B) (hAB: ∀ n, n ∉ A ∩ B) :  ∑' n:C, a n = ∑' n:A, a n + ∑' n:B, a n := by
    convert Summable.tsum_union_disjoint ?_ ?_ ?_ <;> first | infer_instance | try apply hsummable
    . rw [hC]
    rw [Set.disjoint_iff_inter_eq_empty]; grind
  have h_nonneg (A:Set ℕ) : ∑' n:A, a n ≥ 0 := by simp [a]; positivity
  have h_congr {A B: Set ℕ} (hAB: A = B) : ∑' n:A, a n = ∑' n:B, a n  := by rw [hAB]
  have : Function.Injective f := by
    intro A B hAB; by_contra!
    rw [←Set.symmDiff_nonempty] at this
    apply Nat.min_spec at this
    set n₀ := Nat.min (symmDiff A B)
    simp [symmDiff] at this; choose h1 h2 using this
    wlog h : n₀ ∈ A ∧ n₀ ∉ B generalizing A B
    . simp [h] at h1
      apply this hAB.symm <;> simp [symmDiff_comm] <;> grind
    replace h2 {n:ℕ} (hn: n < n₀) : n ∈ A ↔ n ∈ B := by grind
    have : (0:ℝ) > 0 := calc
      _ = f A - f B := by linarith
      _ = ∑' n:A, a n - ∑' n:B, a n := rfl
      _ = (∑' n:{n ∈ A|n ≤ n₀}, a n + ∑' n:{n ∈ A|n > n₀}, a n) -
          (∑' n:{n ∈ B|n ≤ n₀}, a n + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp; grind
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + ∑' n:{n ∈ A|n = n₀}, a n) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + ∑' n:{n ∈ B|n = n₀}, a n) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp [le_iff_lt_or_eq]
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + a n₀) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + 0) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr 3
        . calc
            _ = ∑' n:({n₀}:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
        . calc
            _ = ∑' n:(∅:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
      _ = (∑' n:{n ∈ A|n < n₀}, a n - ∑' n:{n ∈ B|n < n₀}, a n) + a n₀ +
          ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by abel
      _ = 0 + a n₀ + ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by
        congr; rw [sub_eq_zero]; apply tsum_congr_set_coe; grind
      _ ≥ 0 + a n₀ + 0 - ∑' n:{n|n > n₀}, a n := by
        gcongr; positivity
        calc
          _ = ∑' (n : {n ∈ B|n > n₀}), a n + ∑' (n : {n ∉ B|n > n₀}), a n := by
            apply h_decomp
            . ext n; simp; tauto
            intro n hn; simp at hn; tauto
          _ ≥ ∑' (n : {n ∈ B|n > n₀}), a n + 0 := by gcongr; solve_by_elim
          _ = _ := by simp
      _ = 0 + (10:ℝ)^(-(n₀:ℝ)) + 0 - (1 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by
        congr
        set ι : ℕ → {n | n > n₀} := fun j ↦ ⟨ j+(n₀+1), by simp; linarith ⟩
        have hι : Function.Bijective ι := by
          split_ands
          . intro j k hjk; simpa [ι] using hjk
          intro ⟨ n, hn ⟩; simp [ι] at hn ⊢; use n - n₀ - 1; omega
        rw [←(Equiv.ofBijective ι hι).tsum_eq]
        simp [ι, a]
        calc
          _ = ∑' j:ℕ, (10:ℝ)^(-1-n₀:ℝ) * (1/(10:ℝ))^j := by
            apply tsum_congr; intro j
            simp only [Equiv.ofBijective, DFunLike.coe, EquivLike.coe]
            rw [pow_add, pow_add, rpow_sub, rpow_neg, rpow_one, rpow_natCast] <;> try positivity
            simp; congr
          _ = (10:ℝ)^(-1-n₀:ℝ) * ∑' j:ℕ, (1/(10:ℝ))^j := tsum_mul_left
          _ = _ := by
            rw [tsum_geometric_of_lt_one, (?_:-1 - (n₀:ℝ) = (-n₀:ℝ) + (-1:ℝ)),
                rpow_add, rpow_neg, rpow_natCast] <;> try positivity
            ring; abel; norm_num
      _ = (8 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by ring
      _ > 0 := by positivity
    simp at this
  replace : EqualCard (Set ℕ) (Set.range f) := ⟨(Equiv.ofInjective _ this).toFun, (Equiv.ofInjective _ this).bijective⟩
  replace := (equiv this).mp power_set_nat
  contrapose this
  rw [not_uncountable_iff] at this ⊢
  apply SetCoe.countable

/-- Exercise 8.3.1 -/
theorem _root_.Finite.powerset_card {X:Type} [Finite X] : Nat.card (Set X) = 2 ^ Nat.card X := by
  have:∀n,∀A:Set X,Nat.card A=n→Nat.card (Set A)=2^n:=by
    intro n
    induction n with
    | zero=>
      intro A hA
      have:=Finite.card_eq_zero_iff.mp hA
      simp at this
      simp [this]
    | succ n ih=>
      intro A hA
      simp at hA
      choose x hx using Set.nonempty_of_ncard_ne_zero (s:=A) (by omega)
      let A':=A\{x}
      have hA':Nat.card A'=n:=by
        simp [A']
        rw [Set.ncard_diff_singleton_of_mem hx]
        simp [hA]
      specialize ih A' hA'
      have:Nat.card (.univ:Set (Set A))=2^(n+1):=by
        rw [
          pow_succ,
          mul_two,
          show (.univ:Set (Set A))={S:Set A|⟨x,hx⟩∈S}∪{S:Set A|⟨x,hx⟩∉S} by
            ext a
            simp
            tauto,
        ]
        simp
        rw [
          Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]
            intro a hal har
            simp at hal har
            tauto
          )
        ]
        congr
        . rw [←ih]
          simp
          apply Fintype.card_congr
          exact {
            toFun:=fun S↦
              {a|⟨a,a.2.1⟩∈S.1}
            invFun:=fun T↦
              ⟨(T.image (fun a':A'↦⟨a',a'.2.1⟩))∪{⟨x,hx⟩},by simp⟩
            left_inv:=by
              intro S
              simp
              ext a
              simp
              constructor
              . intro h
                rcases h with h|h
                . rw [h]
                  exact S.property
                choose a' ha' using h
                choose ha' ha'S ha'a using ha'
                rw [←ha'a]
                exact ha'S
              intro h
              by_cases ha:a=⟨x,hx⟩
              . simp [ha]
              right
              use a
              use (by
                simp [A']
                grind
              )
            right_inv:=by
              intro T
              simp
              ext a
              simp
              intro ha
              have:=a.2
              set a':=a.1
              simp [A'] at this
              tauto
          }
        rw [←ih]
        simp only [Set.toFinset_card,Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact {
          toFun:=fun S↦
            {a|⟨a,a.2.1⟩∈S.1}
          invFun:=fun T↦
            ⟨T.image (fun a':A'↦⟨a',a'.2.1⟩),by simp [A']⟩
          left_inv:=by
            intro S
            simp
            ext a
            simp
            constructor
            . intro h
              choose a' ha' using h
              choose ha' ha'S ha'a using ha'
              rw [←ha'a]
              exact ha'S
            intro h
            use a
            use (by
              simp [A']
              intro ha
              replace ha:a=⟨x,hx⟩:=Subtype.ext ha
              rw [ha] at h
              exact S.property h
            )
          right_inv:=by
            intro T
            simp
        }
      rw [←this]
      simp
  specialize this (Nat.card X) (.univ) (by simp)
  rw [←this]
  apply Nat.card_congr
  apply Equiv.Set.congr
  exact Equiv.Set.univ X |>.symm

open Classical in
/-- Exercise 8.3.2.  Some subtle type changes due to how sets are implemented in Mathlib. Also we shift the sequence {lit}`D` by one so that we can work in {lean}`Set A` rather than {lean}`Set B`. -/
theorem Schroder_Bernstein_lemma {X: Type} {A B C: Set X} (hAB: A ⊆ B) (hBC: B ⊆ C) (f: C ↪ A) :
  ∃g:A→B,Function.Bijective g:=by
  let D : ℕ → Set A := Nat.rec ((f.image ∘ ((B.embeddingOfSubset _ hBC).image)) {x:B | ↑x ∉ A}) (fun _ ↦ (f.image ∘ ((B.embeddingOfSubset _ hBC).image) ∘ (A.embeddingOfSubset _ hAB).image))
  let g : A → B := fun x ↦ if h: x ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = x then h.2.choose else ⟨ ↑x, hAB x.property ⟩
  -- have hD:Set.univ.PairwiseDisjoint D:=by
  --   have:∀n,∀m<n,Disjoint (D n) (D m):=by
  --     intro n
  --     induction n using Nat.strong_induction_on with
  --     | h n ih=>
  --       intro m hmn
  --       rw [Set.disjoint_iff_forall_ne]
  --       intro a ha b hb hab
  --       let n':=n-1
  --       have hn':n=n'+1:=by omega
  --       simp only [hn',D,hab] at ha
  --       set Dn':Set A:=(Nat.rec ((⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) {x | ↑x ∉ A})
  --         (fun x ↦ ⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) n')
  --       by_cases hm:m=0
  --       . simp only [hm,D,Nat.rec_zero] at hb
  --         set A':=((A.embeddingOfSubset B hAB).image Dn')
  --         set B':={x:B|x.1∉A}
  --         rw [
  --           show (⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) Dn'=
  --             (⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) A' by simp [A'],
  --         ] at ha
  --         have:Disjoint A' B':=by
  --           rw [Set.disjoint_iff_forall_ne]
  --           intro a ha b hb hab
  --           simp [A',B'] at ha hb
  --           obtain ⟨a',ha',_,h⟩:=ha
  --           replace h:=congrArg (fun b:B↦(b:X)) h
  --           simp at h
  --           rw [h,hab] at ha'
  --           tauto
  --         simp at ha hb
  --         obtain ⟨c1,hc1,⟨b1,hb1,h1,hbc1⟩,ha⟩:=ha
  --         obtain ⟨c2,hc2,⟨b2,hb2,h2,hbc2⟩,hb⟩:=hb
  --         rw [←hb] at ha
  --         apply f.injective at ha
  --         rw [ha,←hbc2] at hbc1
  --         simp at hbc1
  --         rw [hbc1] at hb1
  --         grind
  --       let m':=m-1
  --       have hm':m=m'+1:=by omega
  --       simp only [hm',D] at hb
  --       set Dm':Set A:=(Nat.rec ((⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) {x | ↑x ∉ A})
  --         (fun x ↦ ⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) m')
  --       specialize ih n' (by omega) m' (by omega)
  --       change Disjoint Dn' Dm' at ih
  --       simp at ha hb
  --       obtain ⟨c1,hc1,⟨b1,hb1,⟨a1,ha1,h1,hab1⟩,hbc1⟩,ha⟩:=ha
  --       obtain ⟨c2,hc2,⟨b2,hb2,⟨a2,ha2,h2,hab2⟩,hbc2⟩,hb⟩:=hb
  --       rw [←hb] at ha
  --       apply f.injective at ha
  --       rw [ha,←hbc2] at hbc1
  --       simp only [EmbeddingLike.apply_eq_iff_eq] at hbc1
  --       rw [hbc1,←hab2] at hab1
  --       simp only [EmbeddingLike.apply_eq_iff_eq] at hab1
  --       rw [hab1] at h1
  --       grind
  --   intro n _ m _ hnm
  --   rw [Function.onFun]
  --   rcases lt_trichotomy n m with h|h|h
  --   . exact this m n h|>.symm
  --   . tauto
  --   exact this n m h
  use g
  constructor
  . intro a b hab
    simp only [g] at hab
    by_cases ha:a ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = a
    . simp only [ha,and_self,↓reduceDIte] at hab
      change ha.2.choose=_ at hab
      have ha':=ha.2.choose_spec
      set a':=ha.2.choose
      by_cases hb:b ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = b
      . simp only [hb,and_self,↓reduceDIte] at hab
        change _=hb.2.choose at hab
        have hb':=hb.2.choose_spec
        set b':=hb.2.choose
        rw [hab] at ha'
        rw [ha'] at hb'
        exact hb'
      simp only [hb,↓reduceDIte] at hab
      simp only [hab] at ha'
      have:=ha.1
      simp at this
      choose i hi using this
      cases i with
      | zero=>
        simp [D] at hi
        obtain ⟨c1,hc1,⟨b1,hb1,h1,hbc1⟩,ha⟩:=hi
        rw [←ha'] at ha
        apply f.injective at ha
        simp at ha
        replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
        simp at hbc1
        rw [ha] at hbc1
        rw [hbc1] at hb1
        exact hb1 b.2 |>.elim
      | succ i=>
        simp only [D] at hi
        set Di:Set A:=(Nat.rec ((⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) {x | ↑x ∉ A})
          (fun x ↦ ⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) i)
        simp at hi
        obtain ⟨c1,hc1,⟨b1,hb1,⟨a1,ha1,h1,hab1⟩,hbc1⟩,ha⟩:=hi
        rw [←ha'] at ha
        apply f.injective at ha
        simp at ha
        replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
        simp at hbc1
        rw [ha] at hbc1
        replace hab1:=congrArg (fun b:B↦(b:X)) hab1
        simp at hab1
        rw [hbc1] at hab1
        replace hab1:⟨a1,ha1⟩=b:=by grind
        rw [hab1] at h1
        contrapose! hb
        constructor
        . simp
          use i
        simp [Di] at h1
        cases i with
        | zero=>
          simp at h1
          obtain ⟨c1,hc1,⟨b1,hb1,h1,hbc1⟩,ha⟩:=h1
          use ⟨b1,h1⟩
          rw [←ha]
          simp
          replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
          simp at hbc1
          exact hbc1
        | succ i=>
          simp at h1
          obtain ⟨c1,hc1,⟨b1,hb1,⟨a1,ha1,h1,hab1⟩,hbc1⟩,ha⟩:=h1
          use ⟨b1,hb1⟩
          rw [←ha]
          simp
          replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
          simp at hbc1
          exact hbc1
    simp only [ha,↓reduceDIte] at hab
    by_cases hb:b ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = b
    . simp only [hb,and_self,↓reduceDIte] at hab
      change _=hb.2.choose at hab
      have hb':=hb.2.choose_spec
      set b':=hb.2.choose
      simp only [←hab] at hb'
      have:=hb.1
      simp at this
      choose i hi using this
      cases i with
      | zero=>
        simp [D] at hi
        obtain ⟨c1,hc1,⟨b1,hb1,h1,hbc1⟩,ha⟩:=hi
        rw [←hb'] at ha
        apply f.injective at ha
        simp at ha
        replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
        simp at hbc1
        rw [ha] at hbc1
        rw [hbc1] at hb1
        exact hb1 a.2 |>.elim
      | succ i=>
        simp only [D] at hi
        set Di:Set A:=(Nat.rec ((⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) {x | ↑x ∉ A})
          (fun x ↦ ⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) i)
        simp at hi
        contrapose! ha
        obtain ⟨c1,hc1,⟨b1,hb1,⟨a1,ha1,h1,hab1⟩,hbc1⟩,ha⟩:=hi
        rw [←hb'] at ha
        apply f.injective at ha
        simp at ha
        replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
        simp at hbc1
        rw [ha] at hbc1
        replace hab1:=congrArg (fun b:B↦(b:X)) hab1
        simp at hab1
        rw [hbc1] at hab1
        replace hab1:⟨a1,ha1⟩=a:=by grind
        rw [hab1] at h1
        constructor
        . simp
          use i
        simp [Di] at h1
        cases i with
        | zero=>
          simp at h1
          obtain ⟨c1,hc1,⟨b1,hb1,h1,hbc1⟩,ha⟩:=h1
          use ⟨b1,h1⟩
          rw [←ha]
          simp
          replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
          simp at hbc1
          exact hbc1
        | succ i=>
          simp at h1
          obtain ⟨c1,hc1,⟨b1,hb1,⟨a1,ha1,h1,hab1⟩,hbc1⟩,ha⟩:=h1
          use ⟨b1,hb1⟩
          rw [←ha]
          simp
          replace hbc1:=congrArg (fun c:C↦(c:X)) hbc1
          simp at hbc1
          exact hbc1
    simp only [hb,↓reduceDIte] at hab
    simp [Subtype.val_inj] at hab
    exact hab
  intro b
  let a:=f ⟨b,hBC b.2⟩
  letI : Decidable (∃ i : ℕ, (a : A) ∈ D i) :=
    Classical.propDecidable _
  by_cases ha:∃i,a∈D i
  . use a
    simp only [g]
    have h:a ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = a:=by
      simp [ha,a]
    simp [h]
    change h.2.choose=b
    have:=h.2.choose_spec
    simp only [a] at this
    apply f.injective at this
    grind
  let b':A:=⟨b,by
    contrapose! ha
    use 0
    simp [D]
    refine ⟨b,hBC b.2,⟨b,ha,b.2,?_⟩,rfl⟩
    have:=Set.embeddingOfSubset_apply_coe B C hBC b
    grind
  ⟩
  use b'
  simp only [g]
  have h:¬(b' ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = b'):=by
    intro h
    have:=h.1
    simp at this
    choose i hi using this
    apply ha
    use (i+1)
    simp only [D]
    set Di:Set A:=(Nat.rec ((⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image) {x | ↑x ∉ A})
      (fun x ↦ ⇑f.image ∘ ⇑(B.embeddingOfSubset C hBC).image ∘ ⇑(A.embeddingOfSubset B hAB).image) i)
    change b'∈Di at hi
    simp
    refine ⟨b,hBC b.2,⟨b,b.2,⟨b',b'.2,hi,?_⟩,?_⟩,rfl⟩
    . have:=Set.embeddingOfSubset_apply_coe A B hAB b'
      grind
    have:=Set.embeddingOfSubset_apply_coe B C hBC b
    grind
  simp only [h]
  simp [b']

abbrev LeCard (X Y: Type) : Prop := ∃ f: X → Y, Function.Injective f

/-- Exercise 8.3.3 -/
theorem Schroder_Bernstein {X Y:Type} (hXY : LeCard X Y) (hYX : LeCard Y X) : EqualCard X Y := by
  choose f hf using hXY
  choose g hg using hYX
  have:=Schroder_Bernstein_lemma
    (A:=(.univ:Set X).image f |>.image g)
    (B:=(.univ:Set Y).image g)
    (C:=(.univ:Set X))
    (by
      intro a
      simp
      intro x h
      use f x
    )
    (by
      intro a
      simp
    )
    (by
      use fun x↦⟨g (f x),by simp⟩
      intro a b hab
      simp at hab
      apply hg at hab
      apply hf at hab
      grind
    )
  choose f' hf' using this
  have hx'(x:X):∃y,g y=f' ⟨g (f x),by simp⟩:=by
    set x':=f' ⟨g (f x),by simp⟩
    have:=x'.2
    simp at this
    exact this
  use fun x↦
    hx' x |>.choose
  constructor
  . intro a b hab
    simp at hab
    have ha:=hx' a |>.choose_spec
    set a':=hx' a |>.choose
    have hb:=hx' b |>.choose_spec
    set b':=hx' b |>.choose
    rw [hab] at ha
    rw [ha] at hb
    rw [Subtype.val_inj] at hb
    apply hf'.injective at hb
    simp at hb
    apply hg at hb
    apply hf at hb
    exact hb
  intro b
  let eq:=Equiv.ofBijective _ hf'
  have:=eq.symm ⟨g b,by simp⟩ |>.2
  simp at this
  choose a ha using this
  use a
  simp
  have ha':=hx' a |>.choose_spec
  set a':=hx' a |>.choose
  replace ha:⟨g (f a),by simp⟩=eq.symm ⟨g b,by simp⟩:=by grind
  rw [ha] at ha'
  simp [show f'=eq.toFun by rfl] at ha'
  apply hg at ha'
  exact ha'

abbrev LtCard (X Y: Type) : Prop := LeCard X Y ∧ ¬ EqualCard X Y

/-- Exercise 8.3.4 -/
example {X:Type} : LtCard X (Set X) := by
  constructor
  . use fun x↦{x}
    intro a b hab
    simp at hab
    exact hab
  exact EqualCard.power_set_false _

example {A B C: Type} (hAB: LtCard A B) (hBC: LtCard B C) :
  LtCard A C := by
  simp only [LtCard] at hAB hBC ⊢
  constructor
  . choose f hf using hAB.1
    choose g hg using hBC.1
    use g∘f
    exact hg.comp hf
  intro h
  choose f hf using h
  let f:=Equiv.ofBijective _ hf
  choose g hg using hBC.1
  have hBA:LeCard B A:=by
    use f.symm∘g
    exact f.symm.injective.comp hg
  exact hAB.2 <|Schroder_Bernstein hAB.1 hBA

abbrev CardOrder : Preorder Type := {
  le := LeCard
  lt := LtCard
  le_refl := by
    intro X
    use fun x↦x
    intro a b hab
    simp at hab
    exact hab
  le_trans := by
    intro X Y Z hXY hYZ
    choose f hf using hXY
    choose g hg using hYZ
    use g∘f
    intro a b hab
    simp at hab
    apply hg at hab
    apply hf at hab
    exact hab
  lt_iff_le_not_ge := by
    intro X Y
    constructor
    . intro h
      simp only [LtCard] at h
      refine ⟨h.1,?_⟩
      intro h'
      exact h.2 <|Schroder_Bernstein h.1 h'
    intro h
    simp only [LtCard]
    refine ⟨h.1,?_⟩
    intro h'
    choose f hf using h'
    let f:=Equiv.ofBijective _ hf
    apply h.2
    use f.symm
    exact f.symm.injective
}

/-- Exercise 8.3.5 -/
example (X:Type) : ¬ CountablyInfinite (Set X) := by
  intro h
  have hX:AtMostCountable X:=by
    rw [AtMostCountable.iff_inj]
    choose g hg using h
    use fun x↦g {x}
    intro a b hab
    simp at hab
    apply hg.injective at hab
    simp at hab
    exact hab
  rcases hX with hX|hX
  . have:Uncountable (Set X):=by
      apply Uncountable.equiv _ |>.mp Uncountable.power_set_nat
      choose g hg using hX
      let f:=Equiv.Set.congr (Equiv.ofBijective _ hg)
      use f.symm
      exact f.symm.bijective
    simp only [Uncountable.iff,AtMostCountable] at this
    tauto
  have:=Nat.finite_of_card_ne_zero (by
    have:=hX.powerset_card
    rw [this]
    simp
  )
  simp only [CountablyInfinite.iff'] at h
  exact h.2.false

end Chapter8
