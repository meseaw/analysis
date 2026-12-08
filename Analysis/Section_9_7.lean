import Mathlib.Tactic
import Analysis.Section_9_3
import Analysis.Section_9_4


/-!
# Analysis I, Section 9.7: The intermediate value theorem

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The intermediate value theorem.
-/

namespace Chapter9

/-- Theorem 9.7.1 (Intermediate value theorem) -/
theorem intermediate_value {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) {y:ℝ} (hy: y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) :
  ∃ c ∈ Set.Icc a b, f c = y := by
  -- This proof is written to follow the structure of the original text.
  obtain hy_left | hy_right := hy
  . by_cases hya : y = f a; use a; grind
    by_cases hyb : y = f b; use b; grind
    simp at hy_left
    replace hya : f a < y := by grind
    replace hyb : y < f b := by grind
    set E := {x | x ∈ Set.Icc a b ∧ f x < y}
    have hE : E ⊆ .Icc a b := fun x ⟨hx₁, hx₂⟩ ↦ hx₁
    have hE_bdd : BddAbove E := bddAbove_Icc.mono hE
    have hEa : a ∈ E := by simp [E, hya, le_of_lt hab]
    have hE_nonempty : E.Nonempty := by use a
    set c := sSup E
    have hc : c ∈ Set.Icc a b := by
      simp; split_ands
      . solve_by_elim [le_csSup]
      convert csSup_le_csSup bddAbove_Icc hE_nonempty hE
      grind [csSup_Icc]
    use c, hc
    have hfc_upper : f c ≤ y := by
      have hxe (n:ℕ) : ∃ x ∈ E, c - 1/(n+1:ℝ) < x := by
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c - 1/(n+1:ℝ) < sSup E := by linarith
        solve_by_elim [exists_lt_of_lt_csSup]
      set x := fun n ↦ (hxe n).choose
      have hx1 (n:ℕ) : x n ∈ E := (hxe n).choose_spec.1
      have hx2 (n:ℕ) : c - 1/(n+1:ℝ) < x n := (hxe n).choose_spec.2
      have : Filter.atTop.Tendsto x (nhds c) := by
        apply Filter.Tendsto.squeeze (g := fun j ↦ c - 1/(j+1:ℝ)) (h := fun j ↦ c) (f := x)
        . convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c;simp
        . exact tendsto_const_nhds
        . exact fun n ↦ le_of_lt (hx2 n)
        exact fun n ↦ le_csSup hE_bdd (hx1 n)
      replace := this.comp_of_continuous (hf.continuousWithinAt hc) (fun n ↦ hE (hx1 n))
      have hfxny (n:ℕ) : f (x n) ≤ y := by specialize hx1 n; simp [E] at hx1; grind
      exact le_of_tendsto' this hfxny
    have hne : c < b := by grind
    have hfc_lower : y ≤ f c := by
      have : ∃ N:ℕ, ∀ n ≥ N, (c+1/(n+1:ℝ)) < b := by
        choose N hN using exists_nat_gt (1/(b-c))
        use N; intro n hn
        have hpos : 0 < b-c := by linarith
        have : 1/(n+1:ℝ) < b-c := by rw [one_div_lt] <;> (try positivity); apply hN.trans; norm_cast; linarith
        linarith
      choose N hN using this
      have hmem : ∀ n ≥ N, (c + 1/(n+1:ℝ)) ∈ Set.Icc a b := by
        intro n hn
        simp [-one_div, le_of_lt (hN n hn)]
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c + 1/(n+1:ℝ) > c := by linarith
        grind
      have : ∀ n ≥ N, c + 1/(n+1:ℝ) ∉ E := by
        intro n _
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c + 1/(n+1:ℝ) > c := by linarith
        solve_by_elim [notMem_of_csSup_lt]
      replace : ∀ n ≥ N, f (c + 1/(n+1:ℝ)) ≥ y := by
        intro n hn; specialize this n hn; contrapose! this
        simp [E]
        have := hmem n hn
        simp_all
      have hconv : Filter.atTop.Tendsto (fun n:ℕ ↦ c + 1/(n+1:ℝ)) (nhds c) := by
        convert tendsto_one_div_add_atTop_nhds_zero_nat.const_add c; simp
      replace hf := (hf.continuousWithinAt hc).tendsto
      rw [nhdsWithin.eq_1] at hf
      have hconv' : Filter.atTop.Tendsto (fun n:ℕ ↦ c + 1/(n+1:ℝ)) (.principal (.Icc a b)) := by
        simp [-one_div, -Set.mem_Icc]; use N
      replace hconv' := Filter.tendsto_inf.mpr ⟨ hconv, hconv' ⟩
      apply ge_of_tendsto (hf.comp hconv') _
      simp [-one_div]; use N
    linarith
  by_cases hya : y = f a; use a; grind
  by_cases hyb : y = f b; use b; grind
  simp at hy_right
  replace hya : y < f a := by grind
  replace hyb : f b < y := by grind
  set E := {x | x ∈ Set.Icc a b ∧ f x < y}
  have hE : E ⊆ .Icc a b := fun x ⟨hx₁, hx₂⟩ ↦ hx₁
  have hE_bdd : BddBelow E := bddBelow_Icc.mono hE
  have hEb : b ∈ E := by simp [E, hyb, le_of_lt hab]
  have hE_nonempty : E.Nonempty := by use b
  set c := sInf E
  have hc : c ∈ Set.Icc a b := by
    simp; split_ands
    . convert csInf_le_csInf bddBelow_Icc hE_nonempty hE
      grind [csInf_Icc]
    solve_by_elim [csInf_le]
  use c, hc
  have hfc_lower : f c ≤ y := by
    have hxe (n:ℕ) : ∃ x ∈ E, x < c + 1/(n+1:ℝ) := by
      have : 1/(n+1:ℝ) > 0 := by positivity
      replace : sInf E < c + 1/(n+1:ℝ) := by linarith
      solve_by_elim [exists_lt_of_csInf_lt]
    set x := fun n ↦ (hxe n).choose
    have hx1 (n:ℕ) : x n ∈ E := (hxe n).choose_spec.1
    have hx2 (n:ℕ) : x n < c + 1/(n+1:ℝ) := (hxe n).choose_spec.2
    have : Filter.atTop.Tendsto x (nhds c) := by
      apply Filter.Tendsto.squeeze (g := fun j ↦ c) (h := fun j ↦ c + 1/(j+1:ℝ)) (f := x)
      . exact tendsto_const_nhds
      . convert tendsto_one_div_add_atTop_nhds_zero_nat.const_add c;simp
      . exact fun n ↦ csInf_le hE_bdd (hx1 n)
      exact fun n ↦ le_of_lt (hx2 n)
    replace := this.comp_of_continuous (hf.continuousWithinAt hc) (fun n ↦ hE (hx1 n))
    have hfxny (n:ℕ) : f (x n) ≤ y := by specialize hx1 n; simp [E] at hx1; grind
    exact le_of_tendsto' this hfxny
  have hne : a < c := by grind
  have hfc_lower : y ≤ f c := by
    have : ∃ N:ℕ, ∀ n ≥ N, a < (c-1/(n+1:ℝ)) := by
      choose N hN using exists_nat_gt (1/(c-a))
      use N; intro n hn
      have hpos : 0 < c-a := by linarith
      have : 1/(n+1:ℝ) < c-a := by rw [one_div_lt] <;> (try positivity); apply hN.trans; norm_cast; linarith
      linarith
    choose N hN using this
    have hmem : ∀ n ≥ N, (c - 1/(n+1:ℝ)) ∈ Set.Icc a b := by
      intro n hn
      simp [-one_div, le_of_lt (hN n hn)]
      have : 1/(n+1:ℝ) > 0 := by positivity
      replace : c - 1/(n+1:ℝ) < c := by linarith
      grind
    have : ∀ n ≥ N, c - 1/(n+1:ℝ) ∉ E := by
      intro n _
      have : 1/(n+1:ℝ) > 0 := by positivity
      replace : c - 1/(n+1:ℝ) < c := by linarith
      solve_by_elim [notMem_of_lt_csInf]
    replace : ∀ n ≥ N, f (c - 1/(n+1:ℝ)) ≥ y := by
      intro n hn; specialize this n hn; contrapose! this
      simp [E]
      have := hmem n hn
      simp_all
    have hconv : Filter.atTop.Tendsto (fun n:ℕ ↦ c - 1/(n+1:ℝ)) (nhds c) := by
      convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c; simp
    replace hf := (hf.continuousWithinAt hc).tendsto
    rw [nhdsWithin.eq_1] at hf
    have hconv' : Filter.atTop.Tendsto (fun n:ℕ ↦ c - 1/(n+1:ℝ)) (.principal (.Icc a b)) := by
      simp [-one_div, -Set.mem_Icc]; use N
    replace hconv' := Filter.tendsto_inf.mpr ⟨ hconv, hconv' ⟩
    apply ge_of_tendsto (hf.comp hconv') _
    simp [-one_div]; use N
  linarith

open Classical in
noncomputable abbrev f_9_7_1 : ℝ → ℝ := fun x ↦ if x ≤ 0 then -1 else 1

example : 0 ∈ Set.Icc (f_9_7_1 (-1)) (f_9_7_1 1) ∧ ¬ ∃ x ∈ Set.Icc (-1) 1, f_9_7_1 x = 0 := by
  constructor
  . simp [f_9_7_1]
    grind
  intro h
  obtain ⟨x,hx,h⟩:=h
  simp [f_9_7_1] at h
  grind

/-- Remark 9.7.2 -/
abbrev f_9_7_2 : ℝ → ℝ := fun x ↦ x^3 - x

example : f_9_7_2 (-2) = -6 := by norm_num
example : f_9_7_2 2 = 6 := by norm_num
example : f_9_7_2 (-1) = 0 := by norm_num
example : f_9_7_2 0 = 0 := by norm_num
example : f_9_7_2 1 = 0 := by norm_num

/-- Remark 9.7.3 -/
example : ∃ x:ℝ, 0 ≤ x ∧ x ≤ 2 ∧ x^2 = 2 := by
  suffices h:∃x∈Set.Icc (0:ℝ) 2,x^2=2 by
    obtain ⟨x,hx,h⟩:=h
    simp at hx
    refine ⟨x,hx.1,hx.2,h⟩
  apply intermediate_value (by simp)
  . intro x hx
    rw [show (fun x↦x^2)=fun x↦x*x by ext; ring]
    exact (continuousWithinAt_id).mul (continuousWithinAt_id)
  left
  simp
  norm_num

/-- Corollary 9.7.4 (Images of continuous functions) / Exercise 9.7.1 -/
theorem continuous_image_Icc {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) {y:ℝ} (hy: sInf (f '' .Icc a b) ≤ y ∧ y ≤ sSup (f '' .Icc a b)) : ∃ c ∈ Set.Icc a b, f c = y := by
  obtain ⟨xmx,hxmx,hmax⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hf
  obtain ⟨xmn,hxmn,hmin⟩:=isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  rw [
    show sInf (f '' Set.Icc a b)=f xmn by
      apply le_antisymm
      . exact csInf_le (by
          use f xmn
          intro y hy
          simp only [Set.mem_image] at hy
          obtain ⟨x,hx,hy⟩:=hy
          rw [←hy]
          exact hmin x hx
        ) (by use xmn)
      exact le_csInf (by use f xmn; simp only [Set.mem_image]; use xmn) (by
        intro y hy
        simp only [Set.mem_image] at hy
        obtain ⟨x,hx,hy⟩:=hy
        rw [←hy]
        exact hmin x hx
      ),
    show sSup (f '' Set.Icc a b)=f xmx by
      apply le_antisymm
      . exact csSup_le (by use f xmn; simp only [Set.mem_image]; use xmn) (by
          intro y hy
          simp only [Set.mem_image] at hy
          obtain ⟨x,hx,hy⟩:=hy
          rw [←hy]
          exact hmax x hx
        )
      exact le_csSup (by
        use f xmx
        intro y hy
        simp only [Set.mem_image] at hy
        obtain ⟨x,hx,hy⟩:=hy
        rw [←hy]
        exact hmax x hx
      ) (by use xmx)
  ] at hy
  rcases lt_trichotomy xmn xmx with h|h|h
  . have:=intermediate_value h (hf.mono (by grind)) (by left; simp; exact hy)
    obtain ⟨c,hc,hfc⟩:=this
    use c
    grind
  . simp [h] at hy
    use xmx
    grind
  have:=intermediate_value h (hf.mono (by grind)) (by right; simp; exact hy)
  obtain ⟨c,hc,hfc⟩:=this
  use c
  grind

theorem continuous_image_Icc' {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) : f '' .Icc a b = .Icc (sInf (f '' .Icc a b)) (sSup (f '' .Icc a b)) := by
  obtain ⟨xmx,hxmx,hmax⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hf
  obtain ⟨xmn,hxmn,hmin⟩:=isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf
  rw [isMinOn_iff] at hmin
  rw [isMaxOn_iff] at hmax
  ext y
  constructor
  . intro hy
    simp
    constructor
    . exact csInf_le (by
        use f xmn
        intro y hy
        simp only [Set.mem_image] at hy
        obtain ⟨x,hx,hy⟩:=hy
        rw [←hy]
        exact hmin x hx
      ) hy
    exact le_csSup (by
      use f xmx
      intro y hy
      simp only [Set.mem_image] at hy
      obtain ⟨x,hx,hy⟩:=hy
      rw [←hy]
      exact hmax x hx
    ) hy
  intro hy
  simp only [Set.mem_image]
  exact continuous_image_Icc hab hf hy

/-- Exercise 9.7.2 -/
theorem exists_fixed_pt {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc 0 1)) (hmap: f '' .Icc 0 1 ⊆ .Icc 0 1) : ∃ x ∈ Set.Icc 0 1, f x = x := by
  replace hf:=hf.sub (continuousOn_id)
  have h0:0≤f 0:=by
    suffices h:f 0∈Set.Icc 0 1 by
      simp at h
      exact h.1
    apply hmap
    simp
    use 0
    simp
  have h1:f 1-1≤0:=by
    suffices h:f 1∈Set.Icc 0 1 by
      simp at h
      linarith
    apply hmap
    simp
    use 1
    simp
  simp at hf
  have:=intermediate_value (show 0<1 by simp) hf (y:=0) (by right; simp [h1,h0])
  obtain ⟨c,hc,hfc⟩:=this
  rw [sub_eq_zero] at hfc
  use c

end Chapter9
