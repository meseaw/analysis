import Mathlib.Tactic
import Analysis.Section_6_1
import Mathlib.Data.Nat.Nth
import Analysis.Section_9_6
/-!
# Analysis I, Section 9.9: Uniform continuity

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- API for Mathlib's {name}`UniformContinuousOn`.
- Continuous functions on compact intervals are uniformly continuous.

-/

open Chapter6 Filter

namespace Chapter9

example : ContinuousOn (fun x:ℝ ↦ 1/x) (.Ioo 0 2) := by
  intro x hx
  simp at hx
  exact continuousWithinAt_const.div (continuousWithinAt_id) (by linarith)

example : ¬ BddOn (fun x:ℝ ↦ 1/x) (.Ioo 0 2) := by
  intro h
  obtain ⟨M,hM⟩:=h
  have:=abs_nonneg M
  specialize hM (min 1 (1/(|M|+1))) (by simp; linarith)
  simp at hM
  field_simp at hM
  rw [abs_of_nonneg (by simp; linarith),min_def] at hM
  by_cases h:1≤1/(|M|+1)
  . simp only [h] at hM
    simp at hM
    field_simp at h
    grind
  simp only [h] at hM
  simp at hM
  field_simp at hM
  grind

/-- Example 9.9.1 -/
example (x : ℝ) :
  let f : ℝ → ℝ := fun x ↦ 1/x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 1
  let δ : ℝ := 1/11
  |x-x₀| ≤ δ → |f x - f x₀| ≤ ε := by
  extract_lets f ε x₀ δ
  intro hx
  subst f x₀ δ ε
  have:x≠0:=by intro h; subst x; norm_num at hx
  simp only [one_div_one,show 1/x-1=(1-x)/x by field_simp,abs_div,abs_sub_comm]
  field_simp
  apply hx.trans
  field_simp
  rw [mul_comm,←mul_assoc]
  norm_num
  grind

example (x:ℝ) :
  let f : ℝ → ℝ := fun x ↦ 1/x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 0.1
  let δ : ℝ := 1/1010
  |x-x₀| ≤ δ → |f x - f x₀| ≤ ε := by
  extract_lets -merge f ε x₀ δ -- need the `-merge` flag due to the collision of `ε` and `x₀`
  intro hx
  subst f ε x₀ δ
  have:x≠0:=by intro h; subst x; norm_num at hx
  simp only [show 1/x-1/0.1=(0.1-x)/(0.1*x) by field_simp,abs_div,abs_sub_comm]
  field_simp
  apply hx.trans
  field_simp
  norm_num
  rw [←mul_assoc]
  norm_num
  rw [abs_le] at hx
  have:x≥0.1-1/1010:=by linarith
  norm_num at this
  grind

example (x:ℝ) :
  let g : ℝ → ℝ := fun x ↦ 2*x
  let ε : ℝ := 0.1
  let x₀ : ℝ := 1
  let δ : ℝ := 0.05
  |x-x₀| ≤ δ → |g x - g x₀| ≤ ε := by
  extract_lets g ε x₀ δ
  subst g ε x₀ δ
  intro hx
  simp
  rw [show 2*x-2=2*(x-1) by ring,abs_mul]
  simp
  linarith

example (x₀ x : ℝ) :
  let g : ℝ → ℝ := fun x ↦ 2*x
  let ε : ℝ := 0.1
  let δ : ℝ := 0.05
  |x-x₀| ≤ δ → |g x - g x₀| ≤ ε := by
  extract_lets g ε δ
  subst g ε δ
  intro hx
  simp
  rw [show 2*x-2*x₀=2*(x-x₀) by ring,abs_mul]
  simp
  linarith

/-- Definition 9.9.2.  Here we use the Mathlib term {name}`UniformContinuousOn` -/
theorem UniformContinuousOn.iff (f: ℝ → ℝ) (X:Set ℝ) : UniformContinuousOn f X  ↔
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x₀ ∈ X, ∀ x ∈ X, δ.Close x x₀ → ε.Close (f x) (f x₀) := by
  simp_rw [Metric.uniformContinuousOn_iff_le, Real.Close]
  grind

theorem ContinuousOn.ofUniformContinuousOn {X:Set ℝ} (f: ℝ → ℝ) (hf: UniformContinuousOn f X) :
  ContinuousOn f X := by
  intro x hx
  rw [ContinuousWithinAt.iff]
  intro ε hε
  rw [UniformContinuousOn.iff] at hf
  specialize hf (ε/2) (by simp [hε])
  obtain ⟨δ,hδ,hf⟩:=hf
  refine ⟨δ,hδ,?_⟩
  intro x' hx'
  specialize hf x hx x' hx'.1 (by simp [dist]; grind)
  simp [dist] at hf
  linarith

example : ¬ UniformContinuousOn (fun x:ℝ ↦ 1/x) (Set.Ioo 0 2) := by
  intro h
  rw [UniformContinuousOn.iff] at h
  specialize h 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  let x:=min δ (1/2)
  have hx:0<x:=by simp [x,hδ]
  specialize h x (by simp [x]; grind) (x/2) (by simp [x,hδ]; field_simp; simp; norm_num) (by
    simp [dist]
    rw [abs_of_nonpos (by simp [hx.le])]
    simp [x]
    left
    field_simp
    simp [hδ.le]
  )
  simp [dist,show 2/x-x⁻¹=1/x by field_simp; ring,abs_of_nonneg hx.le] at h
  field_simp at h
  simp [x] at h
  norm_num at h

end Chapter9

/--
Definition 9.9.5.  This is similar but not identical to {name}`Real.CloseSeq` from
Section 6.1.
-/
abbrev Real.CloseSeqs (ε:ℝ) (a b: Chapter6.Sequence) : Prop :=
  (a.m = b.m) ∧ ∀ n ≥ a.m, ε.Close (a n) (b n)

abbrev Real.EventuallyCloseSeqs (ε:ℝ) (a b: Chapter6.Sequence) : Prop :=
  ∃ N ≥ a.m, ε.CloseSeqs (a.from N) (b.from N)

abbrev Chapter6.Sequence.equiv (a b: Sequence) : Prop :=
  ∀ ε > (0:ℝ), ε.EventuallyCloseSeqs a b

/-- Remark 9.9.6 -/
theorem Chapter6.Sequence.equiv_iff_rat (a b: Sequence) :
  a.equiv b ↔ ∀ ε > (0:ℚ), (ε:ℝ).EventuallyCloseSeqs a b := by
  constructor
  . intro h ε hε
    exact h ε (by simp [hε])
  intro h ε hε
  obtain ⟨q,hq⟩:=exists_rat_btwn hε
  simp at hq
  specialize h q hq.1
  obtain ⟨N,hN,⟨hab,h⟩⟩:=h
  simp [hN] at hab
  refine ⟨N,hN,?_⟩
  constructor
  . simp [hN,hab]
  intro n hn
  simp at hn
  specialize h n (by simp [hn])
  simp [dist,hn,hab] at h ⊢
  apply h.trans
  linarith

/-- Lemma 9.9.7 / Exercise 9.9.1 -/
theorem Chapter6.Sequence.equiv_iff (a b: Sequence) :
  a.equiv b ↔ atTop.Tendsto (fun n ↦ a n - b n) (nhds 0) := by
  constructor
  . intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    specialize h (ε/2) (by simp [hε])
    obtain ⟨N,hN,⟨hab,h⟩⟩:=h
    simp [hN] at hab
    use N
    intro n hn
    specialize h n (by simp [hn,hN])
    simp [hN,hn,hab,dist] at h ⊢
    linarith
  intro h ε hε
  rw [Metric.tendsto_atTop] at h
  specialize h ε hε
  obtain ⟨N,hN⟩:=h
  use max N (max a.m b.m)
  simp
  constructor
  . simp
  intro n hn
  simp at hn
  specialize hN n (by simp [hn])
  simp [hn,dist] at hN ⊢
  exact hN.le


namespace Chapter9


/-- Proposition 9.9.8 / Exercise 9.9.2 -/
theorem UniformContinuousOn.iff_preserves_equiv {X:Set ℝ} (f: ℝ → ℝ) :
  UniformContinuousOn f X ↔
  ∀ x y: ℕ → ℝ, (∀ n, x n ∈ X) → (∀ n, y n ∈ X) →
  (x:Sequence).equiv (y:Sequence) →
  (f ∘ x:Sequence).equiv (f ∘ y:Sequence) := by
  constructor
  . intro h x y hxX hyX hxy ε hε
    rw [iff] at h
    specialize h ε hε
    obtain ⟨δ,hδ,h⟩:=h
    specialize hxy δ hδ
    obtain ⟨N,hN,⟨hm,hxy⟩⟩:=hxy
    simp at hN
    lift N to ℕ using hN
    refine ⟨N,by simp,?_⟩
    constructor
    . simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    specialize hxy n (by simp [hn])
    simp [hn,dist] at hxy ⊢
    specialize h (y n) (hyX _) (x n) (hxX _) (by simp [dist,hxy])
    simp [dist] at h
    exact h
  intro h
  rw [iff]
  intro ε hε
  contrapose! h
  let x:=fun n:ℕ↦(h (1/(n+1)) (by positivity)).choose
  use x
  let y:=fun n:ℕ↦(h (1/(n+1)) (by positivity)).choose_spec.2.choose
  use y
  split_ands
  . intro n
    exact (h (1/(n+1)) (by positivity)).choose_spec.1
  . intro n
    exact (h (1/(n+1)) (by positivity)).choose_spec.2.choose_spec.1
  . intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    refine ⟨N,by simp,?_⟩
    constructor
    . simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    simp [hn,dist]
    have:=(h (1/(n+1)) (by positivity)).choose_spec.2.choose_spec.2.1
    change (1/(n+1:ℝ)).Close (y n) (x n) at this
    simp [dist] at this
    rw [abs_sub_comm] at this
    apply this.trans
    field_simp at hN ⊢
    apply hN.le.trans
    field_simp
    replace hn:(N:ℝ)≤n:=mod_cast hn
    linarith
  simp
  refine ⟨ε,hε,?_⟩
  intro N hN
  lift N to ℕ using hN
  refine ⟨N,by simp,by simp,?_⟩
  simp [dist]
  have:=(h (1/(N+1)) (by positivity)).choose_spec.2.choose_spec.2.2
  change ε<dist (f (y N)) (f (x N)) at this
  simp [dist] at this
  rw [abs_sub_comm] at this
  exact this

/-- Remark 9.9.9 -/
theorem Chapter6.Sequence.equiv_const (x₀: ℝ) (x:ℕ → ℝ) : atTop.Tendsto x (nhds x₀) ↔
  (x:Sequence).equiv (fun n:ℕ ↦ x₀:Sequence) := by
  constructor
  . intro h ε hε
    rw [Metric.tendsto_atTop] at h
    specialize h ε hε
    obtain ⟨N,hN⟩:=h
    refine ⟨N,by simp,?_⟩
    constructor
    . simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    simp at hn
    specialize hN n hn
    simp [hn] at hN ⊢
    exact hN.le
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  specialize h (ε/2) (by simp [hε])
  obtain ⟨N,hN,_,h⟩:=h
  simp at hN
  lift N to ℕ using hN
  use N
  intro n hn
  specialize h n (by simp [hn])
  simp [hn] at h ⊢
  linarith

/-- Example 9.9.10 -/
noncomputable abbrev f_9_9_10 : ℝ → ℝ := fun x ↦ 1/x

theorem ex_9_9_10_1 : (fun n:ℕ ↦ 1/(n+1:ℝ):Sequence).equiv (fun n:ℕ ↦ 1/(2*(n+1):ℝ):Sequence) := by
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
  refine ⟨N,by simp,?_⟩
  constructor
  . simp
  intro n hn
  simp at hn
  lift n to ℕ using by omega
  simp [hn,dist]
  rw [abs_of_nonneg (by simp; field_simp; simp)]
  field_simp at hN ⊢
  norm_num
  apply hN.le.trans
  field_simp
  ring_nf
  replace hn:(N:ℝ)≤n:=mod_cast hn
  linarith

theorem ex_9_9_10_2 (n:ℕ) : 1/(n+1:ℝ) ∈ Set.Ioo 0 2 := by
  simp
  split_ands
  . linarith
  field_simp
  linarith

theorem ex_9_9_10_3 (n:ℕ) : 1/(2*(n+1):ℝ) ∈ Set.Ioo 0 2 := by
  simp
  split_ands
  . linarith
  field_simp
  linarith

theorem ex_9_9_10_4 : ¬ (fun n:ℕ ↦ f_9_9_10 (1/(n+1:ℝ)):Sequence).equiv (fun n:ℕ ↦ f_9_9_10 (1/(2*(n+1):ℝ)):Sequence) := by
  intro h
  specialize h (1/2) (by simp)
  obtain ⟨N,hN,_,h⟩:=h
  simp at hN
  lift N to ℕ using hN
  specialize h N (by simp)
  simp [dist] at h
  rw [abs_of_nonpos (by simp; linarith)] at h
  simp at h
  rw [show 2*(N+1:ℝ)=(N+1)+(N+1) by ring] at h
  simp at h
  linarith

example : ¬ UniformContinuousOn f_9_9_10 (.Ioo 0 2) := by
  intro h
  rw [UniformContinuousOn.iff_preserves_equiv] at h
  specialize h (fun n:ℕ ↦ 1/(n+1:ℝ)) (fun n:ℕ ↦ 1/(2*(n+1):ℝ)) ex_9_9_10_2 ex_9_9_10_3 ex_9_9_10_1
  exact ex_9_9_10_4 h

/-- Example 9.9.11 -/
abbrev f_9_9_11 : ℝ → ℝ := fun x ↦ x^2

theorem ex_9_9_11_1 : ((fun n:ℕ ↦ (n+1:ℝ)):Sequence).equiv ((fun n:ℕ ↦ (n+1)+1/(n+1:ℝ)):Sequence) := by
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
  refine ⟨N,by simp,?_⟩
  constructor
  . simp
  intro n hn
  simp at hn
  lift n to ℕ using by omega
  simp [hn,dist]
  rw [abs_of_nonneg (by linarith)]
  field_simp at hN ⊢
  apply hN.le.trans
  field_simp
  ring_nf
  replace hn:(N:ℝ)≤n:=mod_cast hn
  linarith

theorem ex_9_9_11_2 : ¬ ((fun n:ℕ ↦ f_9_9_11 (n+1:ℝ)):Sequence).equiv ((fun n:ℕ ↦ f_9_9_11 ((n+1)+1/(n+1:ℝ))):Sequence) := by
  intro h
  specialize h 1 (by simp)
  obtain ⟨N,hN,_,h⟩:=h
  simp at hN
  lift N to ℕ using hN
  specialize h N (by simp)
  simp [dist,f_9_9_11] at h
  rw [
    show (N+1+(N+1:ℝ)⁻¹)^2=(N+1)^2+(N+1:ℝ)⁻¹^2+2*((N+1)*(N+1:ℝ)⁻¹) by ring,
    mul_inv_cancel₀ (by linarith),
  ] at h
  ring_nf at h
  rw [abs_of_nonpos (by simp; field_simp; nlinarith)] at h
  simp at h
  field_simp at h
  nlinarith

example : ¬ UniformContinuousOn f_9_9_11 .univ := by
  intro h
  rw [UniformContinuousOn.iff_preserves_equiv] at h
  specialize h (fun n:ℕ ↦ (n+1:ℝ)) (fun n:ℕ ↦ (n+1)+1/(n+1:ℝ)) (by simp) (by simp) ex_9_9_11_1
  exact ex_9_9_11_2 h

/-- Proposition 9.9.12 / Exercise 9.9.3  -/
theorem UniformContinuousOn.ofCauchy  {X:Set ℝ} (f: ℝ → ℝ)
  (hf: UniformContinuousOn f X) {x: ℕ → ℝ} (hx: (x:Sequence).IsCauchy) (hmem : ∀ n, x n ∈ X) :
  (f ∘ x:Sequence).IsCauchy := by
  rw [iff] at hf
  intro ε hε
  specialize hf ε hε
  obtain ⟨δ,hδ,h⟩:=hf
  specialize hx δ hδ
  obtain ⟨N,hN,hx⟩:=hx
  simp at hN
  lift N to ℕ using hN
  refine ⟨N,by simp,?_⟩
  intro n hn m hm
  simp at hn hm
  lift n to ℕ using by omega
  lift m to ℕ using by omega
  specialize hx n (by simp [hn]) m (by simp [hm])
  simp [hn,hm] at hx ⊢
  specialize h (x m) (hmem _) (x n) (hmem _) (by simp [hx])
  exact h

/-- Example 9.9.13 -/
theorem ex_9_9_13_1 : ((fun n:ℕ ↦ 1/(n+1:ℝ)):Sequence).IsCauchy := by
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
  refine ⟨N,by simp,?_⟩
  intro n hn m hm
  simp at hn hm
  lift n to ℕ using by omega
  lift m to ℕ using by omega
  simp [hn,hm,dist]
  by_cases h:n≤m
  . rw [abs_of_nonneg (by field_simp; simp [h])]
    apply (show _≤(n+1:ℝ)⁻¹ by simp; linarith).trans
    field_simp at hN ⊢
    apply hN.le.trans
    field_simp
    replace hn:(N:ℝ)≤n:=mod_cast hn
    linarith
  simp at h
  rw [abs_of_nonpos (by simp; field_simp; simp [h.le])]
  apply (show _≤(m+1:ℝ)⁻¹ by simp; linarith).trans
  field_simp at hN ⊢
  apply hN.le.trans
  field_simp
  replace hm:(N:ℝ)≤m:=mod_cast hm
  linarith

theorem ex_9_9_13_2 (n:ℕ) : 1/(n+1:ℝ) ∈ Set.Ioo 0 2 := by
  simp
  split_ands
  . linarith
  field_simp
  linarith

theorem ex_9_9_13_3 : ¬ ((fun n:ℕ ↦ f_9_9_10 (1/(n+1:ℝ))):Sequence).IsCauchy := by
  intro h
  simp at h
  specialize h (1/2) (by simp)
  obtain ⟨N,hN,h⟩:=h
  simp at hN
  lift N to ℕ using hN
  specialize h (N) (by simp) (N+1) (by simp)
  simp [show (0:ℤ)≤N+1 by omega] at h
  norm_num at h

example : ¬ UniformContinuousOn f_9_9_10 (Set.Ioo 0 2) := by
  intro h
  apply ex_9_9_13_3
  exact UniformContinuousOn.ofCauchy _ h ex_9_9_13_1 ex_9_9_13_2

/-- Corollary 9.9.14 / Exercise 9.9.4 -/
theorem UniformContinuousOn.limit_at_adherent  {X:Set ℝ} (f: ℝ → ℝ)
  (hf: UniformContinuousOn f X) {x₀:ℝ} (hx₀: AdherentPt x₀ X) :
  ∃ L:ℝ, (nhdsWithin x₀ X).Tendsto f (nhds L) := by
  suffices h:∃L,Convergesto X f L x₀ by
    obtain ⟨L,hL⟩:=h
    use L
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    specialize hL ε hε
    obtain ⟨δ,hδ,h⟩:=hL
    refine ⟨δ,hδ,?_⟩
    intro x hx hxd
    simp [dist,abs_lt] at hxd
    specialize h x (by simp [hx]; split_ands <;> linarith)
    simp [dist]
    exact h
  let a:=fun n:ℕ↦hx₀ (1/(n+1)) (by positivity) |>.choose
  have ha:Tendsto a atTop (nhds x₀):=by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=exists_nat_gt (1/ε)
    use N
    intro n hn
    simp [dist]
    have han:=hx₀ (1/(n+1)) (by positivity) |>.choose_spec.2
    change |x₀-a n|≤_ at han
    rw [abs_sub_comm]
    apply lt_of_le_of_lt han
    field_simp at hN ⊢
    apply hN.trans
    field_simp
    replace hn:(N:ℝ)≤n:=mod_cast hn
    linarith
  have hfa:=ofCauchy _ hf (x:=a) (by
    rw [Sequence.isCauchy_iff_isCauSeq]
    exact ha.cauchySeq.isCauSeq
  ) (fun n↦hx₀ _ (by positivity) |>.choose_spec.1)
  rw [Sequence.isCauchy_iff_isCauSeq] at hfa
  use CauSeq.lim ⟨_,hfa⟩
  rw [Convergesto.iff_conv]
  intro b hbX hb
  rw [iff_preserves_equiv] at hf
  specialize hf a b (fun n↦hx₀ _ (by positivity) |>.choose_spec.1) hbX (by
    rw [Sequence.equiv_iff]
    suffices h:Tendsto (fun n↦a n-b n) atTop (nhds 0) by
      rw [Metric.tendsto_atTop] at h ⊢
      intro ε hε
      specialize h ε hε
      obtain ⟨N,hN⟩:=h
      use N
      intro n hn
      lift n to ℕ using by omega
      simp at hn
      exact hN n hn
    convert Tendsto.sub ha hb using 1; . simp
  )
  rw [Sequence.equiv_iff] at hf
  replace hf:Tendsto (fun n↦f (a n)-f (b n)) atTop (nhds 0):=by
    rw [Metric.tendsto_atTop] at hf ⊢
    intro ε hε
    specialize hf ε hε
    obtain ⟨N,hN⟩:=hf
    use N.toNat
    intro n hn
    specialize hN n (by omega)
    simp at hN ⊢
    exact hN
  replace hf:=hf.neg
  simp at hf
  convert hf.add (CauSeq.tendsto_limit ⟨_,hfa⟩) using 1; all_goals try simp

/-- Proposition 9.9.15 / Exercise 9.9.5 -/
theorem UniformContinuousOn.of_bounded {E X:Set ℝ} {f: ℝ → ℝ}
  (hf: UniformContinuousOn f X) (hEX: E ⊆ X) (hE: Bornology.IsBounded E) :
  Bornology.IsBounded (f '' E) := by
  rw [isBounded_def] at hE ⊢
  obtain ⟨M,hM,hE⟩:=hE
  by_contra! h
  replace h(M) (hM:M>0):∃x∈E,M< |f x|:=by
    specialize h M hM
    contrapose! h
    intro y hy
    simp at hy
    obtain ⟨x,hx,hy⟩:=hy
    specialize h x hx
    subst y
    simp [abs_le] at h ⊢
    exact h
  let a:ℕ→ℝ:=fun n↦h (n+1) (by positivity) |>.choose
  obtain ⟨b,⟨g,hg,hbn⟩,hb⟩:=Sequence.convergent_of_subseq_of_bounded (a:=a) (by
    refine ⟨M,hM.le,?_⟩
    intro n
    by_cases hn:0≤n
    . lift n to ℕ using hn
      simp
      have:=h (n+1) (by positivity) |>.choose_spec.1
      change a n∈E at this
      replace:=hE this
      simp [abs_le] at this ⊢
      exact this
    simp [hn]
    exact hM.le
  )
  replace hb:=Sequence.IsCauchy.convergent hb
  replace hb:=ofCauchy _ hf hb (by
    intro n
    apply hEX
    rw [hbn]
    exact h ((g n)+1) (by positivity) |>.choose_spec.1
  )
  replace hb:=Sequence.bounded_of_cauchy hb
  obtain ⟨N,hN,hb⟩:=hb
  obtain ⟨n,hn⟩:=exists_nat_gt N
  specialize hb n
  simp at hb
  rw [hbn] at hb
  have:=h ((g n)+1) (by positivity) |>.choose_spec.2
  replace:=lt_of_lt_of_le this hb
  have:=Sequence.strictMono_ge_n hg n
  replace:(n:ℝ)≤g n:=mod_cast this
  linarith

/-- Theorem 9.9.16 -/
theorem UniformContinuousOn.of_continuousOn {a b:ℝ} {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b)) :
  UniformContinuousOn f (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  by_contra h; rw [iff_preserves_equiv] at h
  simp [-Set.mem_Icc] at h
  choose x hx y hy hequiv ε hε h using h
  set E : Set ℕ := {n | ¬ ε.Close (f (x n)) (f (y n)) }
  have hE : Infinite E := by
    rw [←not_finite_iff_infinite]
    by_contra! this
    replace : ε.EventuallyCloseSeqs (fun n ↦ f (x n):Sequence) (fun n ↦ f (y n):Sequence) := by
      rw [Set.finite_coe_iff] at this
      have hE:this.toFinset.Nonempty:=by
        simp
        specialize h 0 (by simp)
        obtain ⟨n,_,hn,h⟩:=h
        lift n to ℕ using hn
        simp at h
        use n
        simp [E]
        exact h
      let N:=this.toFinset.max' hE
      refine ⟨N+1,by simp; omega,?_⟩
      constructor
      . simp
      intro n hn
      simp at hn
      lift n to ℕ using hn.1
      simp at hn
      simp [hn]
      by_contra! h
      rw [lt_iff_not_ge] at hn
      apply hn
      exact Finset.le_max' _ _ (by
        simp [E]
        exact h
      )
    obtain ⟨N,hN,_,hclose⟩:=this
    simp at hN
    lift N to ℕ using hN
    specialize h N (by simp)
    obtain ⟨n,h0,hn,h⟩:=h
    lift n to ℕ using h0
    specialize hclose n (by simp [hn])
    simp [hn] at hclose h
    order
  observe : Countable E
  set n : ℕ → ℕ := Nat.nth E
  rw [Set.infinite_coe_iff] at hE
  have hmono : StrictMono n := by apply_rules [Nat.nth_strictMono]
  have hmem (j:ℕ) : n j ∈ E := j.nth_mem_of_infinite hE
  have hsep (j:ℕ) : |f (x (n j)) - f (y (n j))| > ε := by
    specialize hmem j
    simpa [E, Real.Close, Real.dist_eq] using hmem
  observe hxmem : ∀ j, x (n j) ∈ Set.Icc a b
  observe hymem : ∀ j, y (n j) ∈ Set.Icc a b
  observe hclosed : IsClosed (.Icc a b)
  observe hbounded : Bornology.IsBounded (.Icc a b)
  have ⟨ j, hj, ⟨ L, hL, hconv⟩ ⟩ := (Heine_Borel (.Icc a b)).mp ⟨ hclosed, hbounded ⟩ _ hxmem
  replace hcont := ContinuousOn.continuousWithinAt hcont hL
  have hconv' := hconv.comp_of_continuous hcont (fun k ↦ hxmem (j k))
  rw [Sequence.equiv_iff] at hequiv
  replace hequiv : atTop.Tendsto (fun k ↦ x (n (j k)) - y (n (j k))) (nhds 0) := by
    observe hj' : atTop.Tendsto j .atTop
    observe hn' : atTop.Tendsto n .atTop
    observe hcoe : atTop.Tendsto (fun n:ℕ ↦ (n:ℤ)) .atTop
    exact hequiv.comp (hcoe.comp (hn'.comp hj'))
  have hyconv : atTop.Tendsto (fun k ↦ y (n (j k))) (nhds L) := by
    convert hconv.sub hequiv with k
    . abel
    simp
  replace hyconv := hyconv.comp_of_continuous hcont (fun k ↦ hymem (j k))
  have : atTop.Tendsto (fun k ↦ f (x (n (j k))) - f (y (n (j k)))) (nhds 0) := by
    convert hconv'.sub hyconv; simp
  rw [Metric.tendsto_atTop] at this
  specialize this ε hε
  obtain ⟨N,hN⟩:=this
  specialize hN N (by simp)
  simp at hN
  specialize hsep (j N)
  order


/-- Exercise 9.9.6 -/
theorem UniformContinuousOn.comp {X Y: Set ℝ} {f g:ℝ → ℝ}
  (hf: UniformContinuousOn f X) (hg: UniformContinuousOn g Y)
  (hrange: f '' X ⊆ Y) : UniformContinuousOn (g ∘ f) X := by
  rw [iff] at hf hg ⊢
  intro ε hε
  specialize hg ε hε
  obtain ⟨δ,hδ,hg⟩:=hg
  specialize hf δ hδ
  obtain ⟨γ,hγ,hf⟩:=hf
  refine ⟨γ,hγ,?_⟩
  intro x hx y hy hxy
  specialize hf x hx y hy hxy
  exact hg (f x) (by apply hrange; simp; use x) (f y) (by apply hrange; simp; use y) hf

end Chapter9
