import Mathlib.Tactic
import Mathlib.Data.Real.Sign
import Mathlib.Topology.ContinuousOn
import Analysis.Section_9_3
import Analysis.Section_6_5
/-!
# Analysis I, Section 9.4: Continuous functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Continuity of functions, using the Mathlib notions

-/

namespace Chapter9

/--
Definition 9.4.1.  Here we use the Mathlib definition of continuity.  The hypothesis {lean}`x₀ ∈ X` is not needed!
-/
theorem ContinuousWithinAt.iff (X:Set ℝ) (f: ℝ → ℝ)  (x₀:ℝ) :
  ContinuousWithinAt f X x₀ ↔ Convergesto X f (f x₀) x₀ := by
  rw [ContinuousWithinAt.eq_1, Convergesto.iff, nhdsWithin.eq_1]

#check ContinuousOn.eq_1
#check continuousOn_univ
#check continuousWithinAt_univ

/-- Example 9.4.2. -/
example (c x₀:ℝ) : ContinuousWithinAt (fun x ↦ c) .univ x₀ := by
  rw [ContinuousWithinAt.iff]
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro x hx
  simp at hx
  simp [hε]

example (c x₀:ℝ) : ContinuousAt (fun x ↦ c) x₀ := by
  rw [←continuousWithinAt_univ]
  exact continuousWithinAt_const

example (c:ℝ) : ContinuousOn (fun x:ℝ ↦ c) .univ := by
  rw [ContinuousOn.eq_1]
  intro x₀ hx₀
  exact continuousWithinAt_const

example (c:ℝ) : Continuous (fun x:ℝ ↦ c) := by
  rw [←continuousOn_univ]
  rw [ContinuousOn.eq_1]
  intro x₀ hx₀
  exact continuousWithinAt_const

/-- Example 9.4.3. -/
example : Continuous (fun x:ℝ ↦ x) := by
  rw [←continuousOn_univ,ContinuousOn.eq_1]
  intro x₀ _
  rw [ContinuousWithinAt.iff]
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro x hx
  simp at hx
  simp [abs_lt]
  split_ands <;> try linarith

/-- Example 9.4.4. -/
example {x₀:ℝ} (h: x₀ ≠ 0) : ContinuousAt Real.sign x₀ := by
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff]
  intro ε hε
  refine ⟨|x₀|,by simp [h],?_⟩
  intro x hx
  simp at hx
  simp [Real.sign]
  grind

example  :¬ ContinuousAt Real.sign 0 := by
  intro h
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff] at h
  specialize h 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  specialize h (δ/2) (by simp; split_ands <;> try linarith)
  simp [Real.sign] at h
  grind

/-- Example 9.4.5. -/
example (x₀:ℝ) : ¬ ContinuousAt f_9_3_21 x₀ := by
  intro h
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff] at h
  specialize h 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  simp [f_9_3_21] at h
  by_cases hx₀:x₀∈(fun q:ℚ↦(q:ℝ)) '' .univ
  . simp [if_pos hx₀] at h
    obtain ⟨q,hir,hq⟩:=exists_irrational_btwn (show x₀-δ<x₀+δ by linarith)
    specialize h q (by simp [hq])
    simp [
      f_9_3_21,
      if_neg (show ¬(q∈(fun q:ℚ↦(q:ℝ)) '' .univ) by
        intro h
        simp at h
        exact hir h
      ),
    ] at h
  simp [if_neg hx₀] at h
  obtain ⟨q,hq⟩:=exists_rat_btwn (show x₀-δ<x₀+δ by linarith)
  specialize h q (by simp [hq])
  simp [
    f_9_3_21
  ] at h

/-- Example 9.4.6. -/
noncomputable abbrev f_9_4_6 (x:ℝ) : ℝ := if x ≥ 0 then 1 else 0

example {x₀:ℝ} (h: x₀ ≠ 0) : ContinuousAt f_9_4_6 x₀ := by
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff]
  intro ε hε
  refine ⟨|x₀|,by simp [h],?_⟩
  intro x hx
  simp at hx
  simp [f_9_4_6]
  by_cases hx₀:0≤x₀
  . simp [hx₀,show 0≤x by grind,hε]
  simp [hx₀,show ¬(0≤x) by grind,hε]

example : ¬ ContinuousAt f_9_4_6 0 := by
  intro h
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff] at h
  specialize h 1 (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  simp [f_9_4_6] at h
  specialize h (-δ/2) (by simp; split_ands <;> try linarith)
  simp [f_9_4_6,show ¬(0≤-δ/2) by linarith] at h

example : ContinuousWithinAt f_9_4_6 (.Ici 0) 0 := by
  rw [ContinuousWithinAt.iff]
  intro ε hε
  refine ⟨1,by simp,?_⟩
  intro x hx
  simp at hx
  simp [f_9_4_6,hx,hε]

/-- Proposition 9.4.7 / Exercise 9.4.1. -/
theorem ContinuousWithinAt.tfae (X:Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) :
  [
    ContinuousWithinAt f X x₀,
    ∀ a:ℕ → ℝ, (∀ n, a n ∈ X) → Filter.atTop.Tendsto a (nhds x₀) → Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (f x₀)),
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x-x₀| < δ → |f x - f x₀| < ε,
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x-x₀| ≤ δ → |f x - f x₀| ≤ ε
  ].TFAE := by
  tfae_have 1→2:=by
    intro h
    rw [ContinuousWithinAt.iff,Convergesto.iff_conv] at h
    exact h
  tfae_have 2→3:=by
    intro h
    rw [←Convergesto.iff_conv] at h
    intro ε hε
    specialize h ε hε
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ,hδ,?_⟩
    intro x hxX hx
    rw [abs_lt] at hx
    exact h x (by simp [hxX]; split_ands <;> try linarith)
  tfae_have 3→4:=by
    intro h ε hε
    specialize h ε hε
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ/2,by simp [hδ],?_⟩
    intro x hxX hx
    rw [abs_le] at hx
    exact (h x hxX (by rw [abs_lt]; split_ands <;> try linarith)).le
  tfae_have 4→1:=by
    intro h
    rw [ContinuousWithinAt.iff]
    intro ε hε
    specialize h (ε/2) (by simp [hε])
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ,hδ,?_⟩
    intro x hx
    simp at hx
    specialize h x hx.1 (by rw [abs_le]; split_ands <;> try linarith)
    linarith
  tfae_finish

/-- Remark 9.4.8. -/
theorem _root_.Filter.Tendsto.comp_of_continuous {X:Set ℝ} {f: ℝ → ℝ} {x₀:ℝ}
  (h_cont: ContinuousWithinAt f X x₀) {a: ℕ → ℝ} (ha: ∀ n, a n ∈ X)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)):
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (f x₀)) := by
  have := (ContinuousWithinAt.tfae X f x₀).out 0 1
  grind

/-- Proposition 9.4.9 -/
theorem ContinuousWithinAt.add {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f + g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.add hg using 1


theorem ContinuousWithinAt.sub {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f - g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.sub hg using 1

theorem ContinuousWithinAt.max {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (max f g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.max hg using 1


theorem ContinuousWithinAt.min {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (min f g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.min hg using 1


theorem ContinuousWithinAt.mul' {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f * g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.mul hg using 1

theorem ContinuousWithinAt.div' {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ} (hM: g x₀ ≠ 0)
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f / g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.div hM hg using 1

open Chapter6 in
/-- Proposition 9.4.10 / Exercise 9.4.3  -/
theorem Continuous.exp {a:ℝ} (ha: a>0) : Continuous (fun x:ℝ ↦ a ^ x) := by
  rw [←continuousOn_univ,ContinuousOn.eq_1]
  intro x hx
  rw [ContinuousWithinAt.iff,Convergesto.iff_conv]
  intro b _ hb
  convert Filter.Tendsto.mul_const (f:=fun n↦a^(b n-x)) (a:=1) (a^x) _ using 1
  . ext; rw [←Real.rpow_add ha]; simp
  . simp
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨p,this,hp⟩:=Sequence.lim_of_roots ha (ε/2) (by simp [hε])
  simp at this
  lift p to ℕ using this
  obtain ⟨q,this,hq⟩:=Sequence.lim_of_roots (x:=1/a) (by simp [ha]) (ε/2) (by simp [hε])
  simp at this
  lift q to ℕ using this
  specialize hp p (by simp)
  specialize hq q (by simp)
  specialize hb (min (p+1)⁻¹ (q+1)⁻¹) (by simp; split_ands <;> try linarith)
  obtain ⟨N,hN⟩:=hb
  use N
  intro n hn
  specialize hN n hn
  simp [dist] at hp hq hN ⊢
  rw [abs_lt,abs_lt] at hN
  apply lt_of_le_of_lt _ (show ε/2<ε by linarith)
  set d:=b n-x
  rcases (lt_trichotomy a 1) with h|h|h
  . rw [abs_of_nonpos (by
      simp
      apply le_of_le_of_eq _ (show (1:ℝ)^(p+1:ℝ)⁻¹=1 by simp)
      gcongr
    )] at hp
    rw [abs_of_nonneg (by
      simp
      apply le_of_eq_of_le (show 1=(1:ℝ)^(q+1:ℝ)⁻¹ by simp)
      gcongr
      field_simp
      exact h.le
    )] at hq
    by_cases hd:d≥0
    . rw [abs_of_nonpos (by
        simp
        apply le_of_le_of_eq _ (show (1:ℝ)^d=1 by simp)
        gcongr
      )]
      apply le_trans _ hp
      ring_nf
      rw [sub_le_sub_iff_left]
      suffices h':(a⁻¹)^d≤(a⁻¹)^(1+p:ℝ)⁻¹ by
        rw [Real.inv_rpow ha.le,Real.inv_rpow ha.le] at h'
        field_simp at h'
        simp at h'
        exact h'
      gcongr
      . field_simp; exact h.le
      rw [add_comm]
      linarith
    rw [
      abs_of_nonneg (by
        simp
        suffices h':1≤(a⁻¹)^(-d) by
          rw [Real.rpow_neg (by field_simp; simp),Real.inv_rpow ha.le] at h'
          simp at h'
          exact h'
        apply le_of_eq_of_le (show 1=(1:ℝ)^(-d) by simp)
        gcongr
        . linarith
        field_simp
        exact h.le
      )
    ]
    apply le_trans _ hq
    simp
    rw [
      show (a^d=(a⁻¹)^(-d)) by
        rw [Real.rpow_neg (by field_simp; simp),Real.inv_rpow ha.le]
        simp
    ]
    gcongr
    . field_simp
      exact h.le
    linarith
  . subst a
    simp
    linarith
  rw [abs_of_nonneg (by
    simp
    apply le_of_eq_of_le (show 1=(1:ℝ)^(p+1:ℝ)⁻¹ by simp)
    gcongr
  )] at hp
  rw [abs_of_nonpos (by
    simp
    apply le_of_le_of_eq _ (show (1:ℝ)^(q+1:ℝ)⁻¹=1 by simp)
    gcongr
    field_simp
    exact h.le
  )] at hq
  by_cases hd:d≥0
  . rw [abs_of_nonneg (by
      simp
      apply le_of_eq_of_le (show 1=(1:ℝ)^d by simp)
      gcongr
    )]
    apply le_trans _ hp
    simp
    gcongr
    . exact h.le
    linarith
  rw [
    abs_of_nonpos (by
      simp
      suffices h':1≤a^(-d) by
        rw [Real.rpow_neg ha.le] at h'
        field_simp at h'
        exact h'
      apply le_of_eq_of_le (show 1=(1:ℝ)^(-d) by simp)
      gcongr
      linarith
    )
  ]
  apply le_trans _ hq
  ring_nf
  rw [sub_le_sub_iff_left]
  rw [
    show (a⁻¹)^(1+q:ℝ)⁻¹=a^(-(1+q:ℝ)⁻¹) by
      rw [Real.rpow_neg ha.le,Real.inv_rpow ha.le]
  ]
  gcongr
  . exact h.le
  rw [add_comm]
  linarith

/-- Proposition 9.4.11 / Exercise 9.4.4 -/
lemma pow_tendsto_1(m:ℕ) {b:ℕ→ℝ} (hb:Filter.Tendsto b Filter.atTop (nhds 1)):
  Filter.Tendsto (fun n↦(b n)^m) Filter.atTop (nhds 1):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    convert Filter.Tendsto.mul ih hb
    simp
lemma rpow_tendsto_1{a:ℕ→ℝ} (han:∀n,a n≥0) (hb:Filter.Tendsto a Filter.atTop (nhds 1)) {p:ℝ} (hp:0≤p):
  Filter.Tendsto (fun n↦(a n)^p) Filter.atTop (nhds 1):=by
  have hl:=Nat.floor_le hp
  set l:=Nat.floor p
  have hr:=Nat.le_ceil p
  set r:=Nat.ceil p
  have hpowl:=pow_tendsto_1 l hb
  have hpowr:=pow_tendsto_1 r hb
  rw [Metric.tendsto_atTop] at hpowl hpowr ⊢
  intro ε hε
  specialize hpowl ε hε
  obtain ⟨N,hN⟩:=hpowl
  specialize hpowr ε hε
  obtain ⟨M,hM⟩:=hpowr
  use max N M
  intro n hn
  simp at hn
  specialize hN n hn.1
  specialize hM n hn.2
  simp [dist] at hN hM ⊢
  rw [←Real.rpow_natCast] at hN hM
  set b:=a n
  by_cases hb:1≤b
  . have:b^(l:ℝ)≤b^p:=by gcongr; exact hb
    have:b^p≤b^(r:ℝ):=by gcongr; exact hb
    grind
  simp at hb
  have h0b:0≤b:=by simp [b]; solve_by_elim
  rw [le_iff_eq_or_lt] at h0b
  rcases h0b with h0b|h0b
  . symm at h0b
    rw [h0b] at hN hM ⊢
    rw [le_iff_eq_or_lt] at hp
    rcases hp with hp|hp
    . symm at hp
      subst p
      simp [hε]
    rw [Real.zero_rpow (by linarith)]
    simp
    rw [Real.zero_rpow (by
      intro h
      rw [h] at hr
      linarith
    )] at hM
    simp at hM
    exact hM
  replace hb:b⁻¹>1:=by field_simp; exact hb
  have:(b⁻¹)^(l:ℝ)≤(b⁻¹)^p:=by gcongr; exact hb.le
  rw [Real.inv_rpow h0b.le,Real.inv_rpow h0b.le] at this
  field_simp at this
  have:(b⁻¹)^p≤(b⁻¹)^(r:ℝ):=by gcongr; exact hb.le
  rw [Real.inv_rpow h0b.le,Real.inv_rpow h0b.le] at this
  field_simp at this
  grind
theorem Continuous.exp' (p:ℝ) : ContinuousOn (fun x:ℝ ↦ x ^ p) (.Ioi 0) := by
  intro x hx
  simp at hx
  rw [ContinuousWithinAt.iff,Convergesto.iff_conv]
  intro a han ha
  replace ha:=ha.div (tendsto_const_nhds (x:=x)) (by linarith)
  rw [show x/x=1 by field_simp,show a/(fun _↦x)=fun n↦a n/x by ext; simp] at ha
  convert Filter.Tendsto.mul_const (f:=fun n↦(a n/x)^p) (a:=1) (x^p) _ using 1
  . ext n
    specialize han n
    simp at han
    rw [Real.div_rpow han.le]
    field_simp
    exact hx.le
  . simp
  by_cases hp:0≤p
  . exact rpow_tendsto_1 (by intro n; field_simp; simp; specialize han n; simp at han; exact han.le) ha hp
  simp at hp
  let q:=-p
  have hq:0<q:=by simp [q,hp]
  replace ha:=Filter.Tendsto.div (tendsto_const_nhds (x:=1)) ha (by simp)
  simp [show (fun _↦1)/(fun n↦a n/x)=fun n↦x/a n by ext; simp] at ha
  rw [
    show (fun n↦(a n/x)^p)=fun n↦(x/a n)^q by
      ext n
      specialize han n
      simp at han
      simp [q]
      rw [Real.rpow_neg (by field_simp; simp [hx.le])]
      field_simp
      rw [←Real.mul_rpow (by field_simp; simp [han.le]) (by field_simp; simp [hx.le])]
      rw [show a n/x*(x/a n)=1 by field_simp]
      simp
  ]
  exact rpow_tendsto_1 (by intro n; specialize han n; simp at han; field_simp; simp [hx.le]) ha hq.le
theorem Continuous.exp'_nonneg{p:ℝ} (hp:0≤p):ContinuousOn (fun x:ℝ↦x^p) (.Ici 0):=by
  intro x hx
  simp at hx
  rw [ContinuousWithinAt.iff,Convergesto.iff_conv]
  intro a han ha
  rw [le_iff_lt_or_eq] at hx
  rcases hx with hx|hx
  . replace ha:=ha.div (tendsto_const_nhds (x:=x)) (by linarith)
    rw [show x/x=1 by field_simp,show a/(fun _↦x)=fun n↦a n/x by ext; simp] at ha
    convert Filter.Tendsto.mul_const (f:=fun n↦(a n/x)^p) (a:=1) (x^p) _ using 1
    . ext n
      specialize han n
      simp at han
      rw [Real.div_rpow han]
      field_simp
      exact hx.le
    . simp
    exact rpow_tendsto_1 (by intro n; specialize han n; simp at han; field_simp; simp [han]) ha hp
  symm at hx
  subst x
  rw [le_iff_eq_or_lt] at hp
  rcases hp with hp|hp
  . symm at hp
    subst hp
    simp
  rw [Real.zero_rpow (by linarith)]
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  specialize ha (ε^(p⁻¹)) (Real.rpow_pos_of_pos hε _)
  obtain ⟨N,hN⟩:=ha
  use N
  intro n hn
  specialize hN n hn
  simp [dist] at hN ⊢
  specialize han n
  simp at han
  rw [Real.abs_rpow_of_nonneg han]
  apply lt_of_lt_of_eq _ (show (ε^(p⁻¹))^p=ε by
    rw [←Real.rpow_mul hε.le]
    field_simp
    simp
  )
  gcongr

/-- Proposition 9.4.12 -/
theorem Continuous.abs : Continuous (fun x:ℝ ↦ |x|) := by
  rw [show (fun x:ℝ↦|x|)=fun x↦max x (-1*x) by ext; grind]
  rw [←continuousOn_univ,ContinuousOn.eq_1]
  intro x _
  apply ContinuousWithinAt.max _ (g:=fun x↦-1*x) _ _
  . exact continuousWithinAt_id
  exact (continuousWithinAt_const).mul continuousWithinAt_id

/-- Proposition 9.4.13 / Exercise 9.4.5 -/
theorem ContinuousWithinAt.comp {X Y: Set ℝ} {f g:ℝ → ℝ} (hf: ∀ x ∈ X, f x ∈ Y) (x₀:ℝ)
  (hf_cont: ContinuousWithinAt f X x₀) (hg_cont: ContinuousWithinAt g Y (f x₀)):
  ContinuousWithinAt (g ∘ f) X x₀ := by
  rw [ContinuousWithinAt.iff,Convergesto.iff_conv] at hf_cont hg_cont ⊢
  intro a haX ha
  specialize hf_cont a haX ha
  exact hg_cont _ (by solve_by_elim) hf_cont

/-- Example 9.4.14 -/
example : Continuous (fun x:ℝ ↦ 3*x + 1) := by
  rw [←continuousOn_univ,ContinuousOn.eq_1]
  intro x _
  rw [show (fun x:ℝ↦3*x+1)=(fun x↦1)+(fun x↦3*x) by ext; simp; ring]
  apply (continuousWithinAt_const).add
  apply (continuousWithinAt_const).mul
  exact continuousWithinAt_id

example : Continuous (fun x:ℝ ↦ (5:ℝ)^x) := Continuous.exp (by simp)

example : Continuous (fun x:ℝ ↦ (5:ℝ)^(3*x+1)) := by
  have:=Continuous.exp (show 5>0 by simp)
  rw [←continuousOn_univ,ContinuousOn.eq_1] at this ⊢
  intro x _
  apply ContinuousWithinAt.comp (g:=fun (x:ℝ)↦(5:ℝ)^x) (by intro _ _; simp) _ _ (this _ (by simp))
  rw [show (fun x:ℝ↦3*x+1)=(fun x↦1)+(fun x↦3*x) by ext; simp; ring]
  apply (continuousWithinAt_const).add
  apply (continuousWithinAt_const).mul
  exact continuousWithinAt_id

lemma ContinuousWithinAt.pow{n:ℕ} {x:ℝ}:ContinuousWithinAt (fun x↦x^n) .univ x:=by
  induction n with
  | zero=>simp; exact continuousWithinAt_const
  | succ n ih=>
    rw [
      show (fun x↦x^(n+1))=(fun x↦x^n)*(fun x↦x) by
        ext x
        simp
        exact pow_succ _ _,
    ]
    apply ih.mul
    exact continuousWithinAt_id

example : Continuous (fun x:ℝ ↦ |x^2-8*x+8|^(Real.sqrt 2) / (x^2 + 1)) := by
  have hpow:=Continuous.exp'_nonneg (show 0≤Real.sqrt 2 by simp)
  have habs:=Continuous.abs
  rw [←continuousOn_univ,ContinuousOn.eq_1] at habs ⊢
  intro x _
  apply ContinuousWithinAt.div' _ _ (by have:=pow_two_nonneg x; linarith)
  . apply ContinuousWithinAt.comp (Y:=.Ici 0) (g:=fun x↦x^Real.sqrt 2) (by intro x _; simp) x _ (hpow _ (by simp))
    apply ContinuousWithinAt.comp (Y:=.univ) (g:=abs) (by intro x _; simp) _ _ (habs _ (by simp))
    apply ContinuousWithinAt.add_const
    apply ContinuousWithinAt.sub _ (g:=fun x↦8*x)
    . exact ContinuousWithinAt.pow
    exact (continuousWithinAt_const).mul continuousWithinAt_id
  exact (ContinuousWithinAt.pow).add (continuousWithinAt_const)

/-- Exercise 9.4.6 -/
theorem ContinuousOn.restrict {X Y:Set ℝ} {f: ℝ → ℝ} (hY: Y ⊆ X) (hf: ContinuousOn f X) : ContinuousOn f Y := by
  rw [ContinuousOn.eq_1] at hf ⊢
  intro x hxY
  specialize hf x (hY hxY)
  rw [ContinuousWithinAt.iff] at hf ⊢
  exact hf.restrict hY

/-- Exercise 9.4.7 -/
theorem Continuous.polynomial {n:ℕ} (c: Fin n → ℝ) : Continuous (fun x:ℝ ↦ ∑ i, c i * x ^ (i:ℕ)) := by
  induction n with
  | zero=>simp; exact continuous_const
  | succ n ih=>
    specialize ih (fun i↦c i.castSucc)
    rw [←continuousOn_univ,ContinuousOn.eq_1] at ih ⊢
    intro x hx
    specialize ih x hx
    rw [
      show (fun x↦∑ i:Fin (n+1),c i*x^↑i)=(fun x↦∑ i:Fin n,c i.castSucc*x^↑i)+fun x↦c (Fin.last n)*x^n by
        ext x
        simp
        exact Fin.sum_univ_castSucc _,
    ]
    apply ih.add
    exact continuousWithinAt_const.mul (ContinuousWithinAt.pow)
