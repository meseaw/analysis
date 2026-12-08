import Mathlib.Tactic
import Analysis.Section_9_6

/-!
# Analysis I, Section 9.8: Monotonic functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Review of Mathlib monotonicity concepts.
-/

namespace Chapter9

/-- Definition 9.8.1 -/
theorem MonotoneOn.iff {X: Set ℝ} (f: ℝ → ℝ) : MonotoneOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y ≥ f x := by
  constructor
  . intros; solve_by_elim [le_of_lt]
  intro _ _ _ _ _ hxy; obtain hxy | rfl := le_iff_lt_or_eq.mp hxy
  . solve_by_elim
  simp

theorem StrictMono.iff {X: Set ℝ} (f: ℝ → ℝ) : StrictMonoOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y > f x := by
  constructor <;> intros <;> solve_by_elim

theorem AntitoneOn.iff {X: Set ℝ} (f: ℝ → ℝ) : AntitoneOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y ≤ f x := by
  constructor
  . intros; solve_by_elim [le_of_lt]
  intro _ _ _ _ _ hxy; obtain hxy | rfl := le_iff_lt_or_eq.mp hxy
  . solve_by_elim
  simp

theorem StrictAntitone.iff {X: Set ℝ} (f: ℝ → ℝ) : StrictAntiOn f X  ↔ ∀ x ∈ X, ∀ y ∈ X, y > x → f y < f x := by
  constructor <;> intros <;> solve_by_elim

/-- Examples 9.8.2 -/
example : StrictMonoOn (fun x:ℝ ↦ x^2) (.Ici 0) := by
  rw [StrictMono.iff]
  intro x hx y hy hxy
  simp at hx hy
  nlinarith

example : StrictAntiOn (fun x:ℝ ↦ x^2) (.Iic 0) := by
  rw [StrictAntitone.iff]
  intro x hx y hy hxy
  simp at hx hy
  nlinarith

theorem sq_not_mono : ¬ MonotoneOn (fun x:ℝ ↦ x^2) .univ := by
  intro h
  rw [MonotoneOn.iff] at h
  specialize h (-1) (by simp) 0 (by simp) (by simp)
  norm_num at h

theorem sq_not_anti : ¬ AntitoneOn (fun x:ℝ ↦ x^2) .univ := by
  intro h
  rw [AntitoneOn.iff] at h
  specialize h 0 (by simp) 1 (by simp) (by simp)
  norm_num at h

example {X:Set ℝ} {f:ℝ → ℝ} (hf: StrictMonoOn f X) : MonotoneOn f X := by
  rw [StrictMono.iff] at hf
  rw [MonotoneOn.iff]
  intro x hx y hy hxy
  specialize hf x hx y hy hxy
  exact hf.le

example (X:Set ℝ) : MonotoneOn (fun x:ℝ ↦ (6:ℝ)) X := by
  rw [MonotoneOn.iff]
  simp

example (X:Set ℝ) : AntitoneOn (fun x:ℝ ↦ (6:ℝ)) X := by
  rw [AntitoneOn.iff]
  simp

#check nontrivial_iff

example {X:Set ℝ} (hX: Nontrivial X) : ¬ StrictMonoOn (fun x:ℝ ↦ (6:ℝ)) X := by
  intro hmono
  rw [StrictMono.iff] at hmono
  obtain ⟨x,y,hxy⟩:=nontrivial_iff.mp hX
  rcases lt_trichotomy x y with h|h|h
  . specialize hmono x x.2 y y.2 (by simp [h])
    simp at hmono
  . exact hxy h
  specialize hmono y y.2 x x.2 (by simp [h])
  simp at hmono

example (X:Set ℝ) (hX: Nontrivial X) : ¬ StrictAntiOn (fun x:ℝ ↦ (6:ℝ)) X := by
  intro hmono
  rw [StrictAntitone.iff] at hmono
  obtain ⟨x,y,hxy⟩:=nontrivial_iff.mp hX
  rcases lt_trichotomy x y with h|h|h
  . specialize hmono x x.2 y y.2 (by simp [h])
    simp at hmono
  . exact hxy h
  specialize hmono y y.2 x x.2 (by simp [h])
  simp at hmono

example : ∃ (X:Set ℝ) (f:ℝ → ℝ), ContinuousOn f X ∧ ¬ MonotoneOn f X ∧ ¬ AntitoneOn f X := by
  refine ⟨.univ,fun x↦x^2,?_⟩
  split_ands
  . rw [show (fun x↦x^2)=fun x↦x*x by ext; ring]
    exact continuousOn_id.mul continuousOn_id
  . exact sq_not_mono
  exact sq_not_anti

example : ∃ (X:Set ℝ) (f:ℝ → ℝ), MonotoneOn f X ∧ ¬ ContinuousOn f X := by
  refine ⟨.univ,Real.sign,?_⟩
  constructor
  . intro x hx y hy hxy
    simp [Real.sign]
    grind

  intro h
  specialize h 0 (by simp)
  rw [ContinuousWithinAt.iff] at h
  specialize h (1/2) (by simp)
  obtain ⟨δ,hδ,h⟩:=h
  specialize h (δ/2) (by grind)
  simp [Real.sign] at h
  grind

/-- Proposition 9.8.3 / Exercise 9.8.4 -/
theorem MonotoneOn.exist_inverse {a b:ℝ} (h: a < b) (f: ℝ → ℝ) (hcont: ContinuousOn f (.Icc a b)) (hmono: StrictMonoOn f (.Icc a b)) :
  f '' (.Icc a b) = .Icc (f a) (f b) ∧
  ∃ finv: ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
  finv '' (.Icc (f a) (f b)) = .Icc a b ∧
  (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
  ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y
   := by
  have hex:f '' (.Icc a b) = .Icc (f a) (f b):=by
    apply le_antisymm
    . intro y hy
      simp only [Set.mem_image] at hy
      obtain ⟨x,hx,hy⟩:=hy
      rw [←hy]
      simp
      constructor
      . exact hmono.monotoneOn (a:=a) (by simp [h.le]) (b:=x) hx (by simp at hx; exact hx.1)
      exact hmono.monotoneOn (a:=x) hx (b:=b) (by simp [h.le]) (by simp at hx; exact hx.2)
    exact intermediate_value_Icc h.le hcont
  split_ands
  . exact hex
  replace hex{y} (hy:y∈Set.Icc (f a) (f b)):∃x∈Set.Icc a b,f x=y:=by
    rw [←hex] at hy
    simp only [Set.mem_image] at hy
    exact hy
  use fun y↦if hy:y∈Set.Icc (f a) (f b) then hex hy |>.choose else a
  split_ands
  . intro y hy
    obtain ⟨x,hx,hfx⟩:=hex hy
    rw [ContinuousWithinAt.iff]
    simp only [hy,↓reduceDIte]
    rw [
      show (hex hy).choose=x by
        obtain ⟨hx',hfx'⟩:=hex hy |>.choose_spec
        exact hmono.injOn hx' hx (by rw [hfx,hfx']),
      ←hfx
    ]
    intro ε hε
    let l:=max a (x-ε)
    have hl:l∈Set.Icc a b:=by grind
    let r:=min b (x+ε)
    have hr:r∈Set.Icc a b:=by grind
    by_cases hax:x=a
    . subst x
      have hfr:=hmono hx hr (by simp [r,h,hε])
      refine ⟨f r-f a,by simp [hfr],?_⟩
      intro y' hy'
      simp only [Set.mem_inter_iff] at hy'
      simp only [hy',↓reduceDIte]
      have hx':=hex hy'.1 |>.choose_spec
      set x':=hex hy'.1 |>.choose
      rw [abs_of_nonneg (by grind)]
      suffices h:x'<a+ε by linarith
      apply lt_of_lt_of_le _ (show r≤a+ε by simp [r])
      apply hmono.lt_iff_lt hx'.1 hr |>.mp
      grind
    by_cases hxb:x=b
    . subst x
      have hfl:=hmono hl hx (by simp [l,h,hε])
      refine ⟨f b-f l,by simp [hfl],?_⟩
      intro y' hy'
      simp only [Set.mem_inter_iff] at hy'
      simp only [hy',↓reduceDIte]
      have hx':=hex hy'.1 |>.choose_spec
      set x':=hex hy'.1 |>.choose
      rw [abs_of_nonpos (by grind)]
      suffices h:b-ε<x' by linarith
      apply lt_of_le_of_lt (show b-ε≤l by simp [l])
      apply hmono.lt_iff_lt hl hx'.1 |>.mp
      grind
    use min (f x-f l) (f r-f x)
    constructor
    . simp
      constructor
      . apply hmono hl hx
        simp [l,hε]
        grind
      apply hmono hx hr
      simp [r,hε]
      grind
    intro y' hy'
    simp only [Set.mem_inter_iff] at hy'
    simp only [hy',↓reduceDIte]
    have hx':=hex hy'.1 |>.choose_spec
    set x':=hex hy'.1 |>.choose
    by_cases hx'x:x'≤x
    . rw [abs_of_nonpos (by simp [hx'x])]
      suffices h:x-ε<x' by linarith
      apply lt_of_le_of_lt (show x-ε≤l by simp [l])
      apply hmono.lt_iff_lt hl hx'.1 |>.mp
      grind
    simp at hx'x
    rw [abs_of_nonneg (by simp [hx'x.le])]
    rw [sub_lt_iff_lt_add']
    apply lt_of_lt_of_le _ (show r≤x+ε by simp [r])
    apply hmono.lt_iff_lt hx'.1 hr |>.mp
    grind
  . intro x hx y hy hxy
    simp only [hx,hy,↓reduceDIte]
    have hfx:=hex hx |>.choose_spec
    have hfy:=hex hy |>.choose_spec
    apply hmono.lt_iff_lt hfx.1 hfy.1 |>.mp
    rw [hfx.2,hfy.2]
    exact hxy
  . ext y
    constructor
    . intro hy
      simp only [Set.mem_image] at hy
      obtain ⟨x,hx,hy⟩:=hy
      simp only [hx,↓reduceDIte] at hy
      rw [←hy]
      exact hex hx |>.choose_spec.1
    intro hy
    simp only [Set.mem_image]
    use f y
    have hfy:f y∈Set.Icc (f a) (f b):=by
      simp
      constructor
      . exact hmono.monotoneOn (a:=a) (by simp [h.le]) hy (by simp at hy; exact hy.1)
      exact hmono.monotoneOn hy (b:=b) (by simp [h.le]) (by simp at hy; exact hy.2)
    simp only [hfy,↓reduceDIte,true_and]
    have:=hex hfy |>.choose_spec
    apply hmono.injOn this.1 hy
    exact this.2
  . intro y hy
    have hfy:f y∈Set.Icc (f a) (f b):=by
      simp
      constructor
      . exact hmono.monotoneOn (a:=a) (by simp [h.le]) hy (by simp at hy; exact hy.1)
      exact hmono.monotoneOn hy (b:=b) (by simp [h.le]) (by simp at hy; exact hy.2)
    simp only [hfy,↓reduceDIte]
    have:=hex hfy |>.choose_spec
    apply hmono.injOn this.1 hy
    exact this.2
  intro y hy
  simp only [hy,←reduceDIte]
  exact hex hy |>.choose_spec.2

/-- Example 9.8.4 -/
example {R :ℝ} (hR: R > 0) {n:ℕ} (hn: n > 0) : ∃ g : ℝ → ℝ, ∀ x ∈ Set.Icc 0 (R^n), (g x)^n = x := by
  set f : ℝ → ℝ := fun x ↦ x^n
  have hcont : ContinuousOn f (.Icc 0 R) := by fun_prop
  have hmono : StrictMonoOn f (.Icc 0 R) := by
    intro _ hx _ _ hxy; simp_all [f]
    apply pow_lt_pow_left₀ hxy <;> grind
  obtain ⟨ g, ⟨ _, _, _, _, hg⟩ ⟩ := (MonotoneOn.exist_inverse (by positivity) f hcont hmono).2
  simp only [f, zero_pow (by positivity)] at hg; use g

/-- Exercise 9.8.1 -/
theorem IsMaxOn.of_monotone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: MonotoneOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  refine ⟨b,by simp [h.le],?_⟩
  intro x hx
  simp
  exact hf hx (by simp [h.le]) (by simp at hx; exact hx.2)

theorem IsMaxOn.of_strictmono_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: StrictMonoOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  exact of_monotone_on_compact h hf.monotoneOn

theorem IsMaxOn.of_antitone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: AntitoneOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  refine ⟨a,by simp [h.le],?_⟩
  intro x hx
  simp
  exact hf (by simp [h.le]) hx (by simp at hx; exact hx.1)

theorem IsMaxOn.of_strictantitone_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: StrictAntiOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  exact of_antitone_on_compact h hf.antitoneOn

theorem BddOn.of_monotone {a b:ℝ} {f:ℝ → ℝ} (hf: MonotoneOn f (.Icc a b)) :
  BddOn f (.Icc a b) := by
  rcases lt_trichotomy a b with h|h|h
  . obtain ⟨xmx,hxmx,hmax⟩:=IsMaxOn.of_monotone_on_compact h hf
    obtain ⟨xmn,hxmn,hmin⟩:=IsMaxOn.of_antitone_on_compact h hf.neg
    rw [BddOn.iff]
    constructor
    . exact BddAboveOn.isMaxOn hmax
    apply BddBelowOn.isMinOn (x₀:=xmn)
    rw [isMaxOn_iff] at hmin
    intro x hx
    specialize hmin x hx
    simp at hmin
    simp
    exact hmin
  . simp [h]
    use |f b|
    simp
  simp [h]
  use 0
  simp

theorem BddOn.of_antitone {a b:ℝ} {f:ℝ → ℝ} (hf: AntitoneOn f (.Icc a b)) :
  BddOn f (.Icc a b) := by
  obtain ⟨M,hM⟩:=of_monotone hf.neg
  use M
  intro x hx
  specialize hM x hx
  simp at hM
  exact hM



/-- Exercise 9.8.2 -/
theorem no_strictmono_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: StrictMonoOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  refine ⟨-1,1,by simp,fun x↦if x<0 then x-1 else x+1,?_,0,?_,?_⟩
  . intro x hx y hy hxy
    grind
  . left
    simp
    norm_num
  intro h
  obtain ⟨c,hc,hfc⟩:=h
  simp at hfc
  grind

theorem no_monotone_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: MonotoneOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  refine ⟨-1,1,by simp,fun x↦if x<0 then x-1 else x+1,?_,0,?_,?_⟩
  . intro x hx y hy hxy
    grind
  . left
    simp
    norm_num
  intro h
  obtain ⟨c,hc,hfc⟩:=h
  simp at hfc
  grind

theorem no_strictanti_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: StrictAntiOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  refine ⟨-1,1,by simp,fun x↦if x<0 then -x+1 else -x-1,?_,0,?_,?_⟩
  . intro x hx y hy hxy
    grind
  . right
    simp
    norm_num
  intro h
  obtain ⟨c,hc,hfc⟩:=h
  simp at hfc
  grind

theorem no_antitone_intermediate_value :
    ∃ (a b:ℝ) (hab: a < b) (f:ℝ → ℝ) (hf: AntitoneOn f (.Icc a b)),
      ∃ y, (y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) ∧
      ¬ ∃ c ∈ Set.Icc a b, f c = y := by
  refine ⟨-1,1,by simp,fun x↦if x<0 then -x+1 else -x-1,?_,0,?_,?_⟩
  . intro x hx y hy hxy
    grind
  . right
    simp
    norm_num
  intro h
  obtain ⟨c,hc,hfc⟩:=h
  simp at hfc
  grind

/-- Exercise 9.8.3 -/
theorem mono_of_continuous_inj {a b:ℝ} (hab: a < b) {f:ℝ → ℝ}
  (hf: ContinuousOn f (.Icc a b))
  (hinj: Function.Injective (fun x: Set.Icc a b ↦ f x )) :
  StrictMonoOn f (.Icc a b) ∨ StrictAntiOn f (.Icc a b) := by
  replace hinj{x y} (hx:x∈Set.Icc a b) (hy:y∈Set.Icc a b) (hxy:f x=f y):x=y:=by
    suffices h:(⟨x,hx⟩:Set.Icc a b)=⟨y,hy⟩ by
      simp at h
      exact h
    apply hinj
    simp [hxy]
  rcases lt_trichotomy (f a) (f b) with h|h|h
  . left
    intro x hx y hy hxy
    have hamin{x} (hx:x∈Set.Icc a b):f a≤f x:=by
      by_contra! h'
      have:=intermediate_value_Icc' (show a≤x by grind) (hf.mono (by grind))
      replace:=this (show (f a+f x)/2∈Set.Icc (f x) (f a) by grind)
      obtain ⟨c,hc,hfc⟩:=this
      have:=intermediate_value_Icc (show x≤b by grind) (hf.mono (by grind))
      replace:=this (show (f a+f x)/2∈Set.Icc (f x) (f b) by grind)
      obtain ⟨d,hd,hfd⟩:=this
      specialize hinj (x:=c) (by grind) (y:=d) (by grind) (by rw [hfc,hfd])
      subst c
      simp at hd hc
      have:=le_antisymm hc.2 hd.1
      subst d
      linarith
    by_contra! h'
    have hay:=hamin hy
    have:=intermediate_value_Icc (show a≤x by grind) (hf.mono (by grind))
    replace:=this (show f y∈Set.Icc (f a) (f x) by grind)
    obtain ⟨c,hc,hfc⟩:=this
    specialize hinj (x:=c) (by grind) hy hfc
    subst c
    simp at hc
    order
  . specialize hinj (by simp [hab.le]) (by simp [hab.le]) h
    order
  right
  intro x hx y hy hxy
  have hamax{x} (hx:x∈Set.Icc a b):f x≤f a:=by
    by_contra! h'
    have:=intermediate_value_Icc (show a≤x by grind) (hf.mono (by grind))
    replace:=this (show (f a+f x)/2∈Set.Icc (f a) (f x) by grind)
    obtain ⟨c,hc,hfc⟩:=this
    have:=intermediate_value_Icc' (show x≤b by grind) (hf.mono (by grind))
    replace:=this (show (f a+f x)/2∈Set.Icc (f b) (f x) by grind)
    obtain ⟨d,hd,hfd⟩:=this
    specialize hinj (x:=c) (by grind) (y:=d) (by grind) (by rw [hfc,hfd])
    subst c
    simp at hd hc
    have:=le_antisymm hc.2 hd.1
    subst d
    linarith
  by_contra! h'
  have hay:=hamax hy
  have:=intermediate_value_Icc' (show a≤x by grind) (hf.mono (by grind))
  replace:=this (show f y∈Set.Icc (f x) (f a) by grind)
  obtain ⟨c,hc,hfc⟩:=this
  specialize hinj (x:=c) (by grind) hy hfc
  subst c
  simp at hc
  order

/-- Exercise 9.8.4 (without continuity) -/
def MonotoneOn.exist_inverse_without_continuity :
    Decidable (∀ (a b : ℝ) (_ : a < b) (f : ℝ → ℝ) (_ : StrictMonoOn f (.Icc a b)),
      f '' (.Icc a b) = .Icc (f a) (f b) ∧
      ∃ finv : ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
        finv '' (.Icc (f a) (f b)) = .Icc a b ∧
        (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
        ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y) := by
  -- apply isFalse: strict mono alone doesn't guarantee a continuous inverse
  apply isFalse
  intro h
  specialize h (-1) 1 (by simp) (fun x↦if x<0 then x-1 else x+1) (by
    intro x hx y hy hxy
    grind
  )
  replace h:=h.1
  norm_num at h
  have:0∈Set.Icc (-2:ℝ) 2:=by simp
  rw [←h] at this
  simp at this
  obtain ⟨x,hx,h⟩:=this
  grind

/-- Exercise 9.8.4 (without strict monotonicity) -/
def MonotoneOn.exist_inverse_without_strictmono :
    Decidable (∀ (a b : ℝ) (_ : a < b) (f : ℝ → ℝ) (_ : ContinuousOn f (.Icc a b))
        (_ : MonotoneOn f (.Icc a b)),
      f '' (.Icc a b) = .Icc (f a) (f b) ∧
      ∃ finv : ℝ → ℝ, ContinuousOn finv (.Icc (f a) (f b)) ∧ StrictMonoOn finv (.Icc (f a) (f b)) ∧
        finv '' (.Icc (f a) (f b)) = .Icc a b ∧
        (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
        ∀ y ∈ Set.Icc (f a) (f b), f (finv y) = y) := by
  -- apply isFalse: e.g. a constant monotone f on [a,b] has no strict inverse
  apply isFalse
  intro h
  specialize h 0 1 (by simp) (fun x↦0) continuousOn_const (by intro _ _ _ _; simp)
  obtain ⟨_,finv,_,_,h,_⟩:=h
  simp at h
  have:0∈Set.Icc (0:ℝ) 1:=by simp
  rw [←h] at this
  simp at this
  have:1∈Set.Icc (0:ℝ) 1:=by simp
  rw [←h] at this
  simp at this
  linarith


/-
Exercise 9.8.4: state and prove an analogue of `MonotoneOn.exist_inverse` for `Antitone`
functions.
-/
theorem AntitoneOn.exist_inverse {a b:ℝ} (h: a < b) (f: ℝ → ℝ) (hcont: ContinuousOn f (.Icc a b)) (hmono: StrictAntiOn f (.Icc a b)) :
  f '' (.Icc a b) = .Icc (f b) (f a) ∧
  ∃ finv: ℝ → ℝ,
    ContinuousOn finv (.Icc (f b) (f a)) ∧
    StrictAntiOn finv (.Icc (f b) (f a)) ∧
    finv '' (.Icc (f b) (f a)) = .Icc a b ∧
    (∀ x ∈ Set.Icc a b, finv (f x) = x) ∧
    ∀ y ∈ Set.Icc (f b) (f a), f (finv y) = y:= by
  replace hcont:=hcont.neg
  replace hmono:=hmono.neg
  have:=MonotoneOn.exist_inverse h _ hcont hmono
  obtain ⟨himg,finv,⟨hcont',hmono',himg',hlinv,hrinv⟩⟩:=this
  split_ands
  . ext y
    constructor
    . intro h
      simp only [Set.mem_image] at h
      obtain ⟨x,hx,hy⟩:=h
      simp
      have:-y∈(fun x ↦ -f x) '' Set.Icc a b:=by
        simp only [Set.mem_image]
        refine ⟨x,hx,?_⟩
        simp [hy]
      rw [himg] at this
      simp at this
      rw [and_comm]
      exact this
    intro hy
    simp at hy
    have:-y∈(fun x ↦ -f x) '' Set.Icc a b:=by
      rw [himg]
      simp
      rw [and_comm]
      exact hy
    simp only [Set.mem_image] at this ⊢
    obtain ⟨x,hx,hy⟩:=this
    simp at hy
    use x
  use fun y↦finv (-y)
  split_ands
  . intro y hy
    specialize hcont' (-y) (by grind)
    rw [ContinuousWithinAt.iff] at hcont' ⊢
    intro ε hε
    specialize hcont' ε hε
    obtain ⟨δ,hδ,hcont'⟩:=hcont'
    refine ⟨δ,hδ,?_⟩
    intro y' hy'
    simp at hy'
    specialize hcont' (-y') (by grind)
    exact hcont'
  . intro x hx y hy hxy
    simp at hx hy
    specialize hmono' (a:=-y) (by simp [hy]) (b:=-x) (by simp [hx]) (by simp [hxy])
    simp
    exact hmono'
  . ext x
    constructor
    . intro h
      rw [Set.mem_image] at h
      obtain ⟨y,hy,hx⟩:=h
      rw [←himg']
      simp only [Set.mem_image]
      refine ⟨-y,by grind,hx⟩
    intro h
    rw [←himg'] at h
    simp only [Set.mem_image] at h ⊢
    obtain ⟨y,hy,hx⟩:=h
    refine ⟨-y,by grind,by simp [hx]⟩
  . intro x hx
    simp
    exact hlinv x hx
  intro y hy
  simp
  specialize hrinv (-y) (by grind)
  simp at hrinv
  exact hrinv

/-- An equivalence between the natural numbers and the rationals. -/
noncomputable abbrev q_9_8_5 : ℕ ≃ ℚ := nonempty_equiv_of_countable.some

noncomputable abbrev g_9_8_5 : ℚ → ℝ := fun q ↦ (2:ℝ)^(-q_9_8_5.symm q:ℤ)

noncomputable abbrev f_9_8_5 : ℝ → ℝ := fun x ↦ ∑' r : {r:ℚ // (r:ℝ) < x}, g_9_8_5 r

lemma f_9_8_5_eq{x:ℝ}:f_9_8_5 x=∑' n:↑{n|q_9_8_5 n<x},(2:ℝ)^(-n:ℤ):=by
  simp only [f_9_8_5,g_9_8_5]
  exact Equiv.tsum_eq (γ:={r:ℚ//r<x}) (β:={n//q_9_8_5 n<x}) (f:=fun n↦(2:ℝ)^(-n:ℤ)) {
    toFun q:=⟨q_9_8_5.symm q,by simp [q.2]⟩
    invFun n:=⟨q_9_8_5 n,n.2⟩
    left_inv q:=by simp
    right_inv n:=by simp
  }

lemma summable_geo:Summable (fun n:ℕ↦(2:ℝ)^(-n:ℤ)):=by
  rw [show (fun n:ℕ↦(2:ℝ)^(-n:ℤ))=fun n↦(1/2)^n by ext; simp]
  apply summable_geometric_of_lt_one
  <;> try norm_num

/-- Exercise 9.8.5(a) -/
theorem StrictMonoOn.of_f_9_8_5 : StrictMonoOn f_9_8_5 .univ := by
  intro x _ y _ hxy
  simp only [f_9_8_5_eq]
  rw [
    show {n|q_9_8_5 n<y}={n|q_9_8_5 n<x}∪{n|x≤q_9_8_5 n∧q_9_8_5 n<y} by ext; grind,
    Summable.tsum_union_disjoint (by
      rw [Set.disjoint_iff_forall_ne]
      intro a ha b hb h
      subst a
      simp at ha hb
      order
    ) (summable_geo.subtype _) (summable_geo.subtype _),
  ]
  simp only [lt_add_iff_pos_right]
  exact Summable.tsum_pos (summable_geo.subtype _) (by intro _; simp) (by
    choose q hq using exists_rat_btwn hxy
    exact ⟨q_9_8_5.symm q,by simp [hq.2,hq.1.le]⟩
  ) (by simp)

/-- Exercise 9.8.5(b) -/
theorem ContinuousAt.of_f_9_8_5' (r:ℚ) : ¬ ContinuousAt f_9_8_5 r := by
  intro h
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff] at h
  let ε:=g_9_8_5 r
  specialize h ε (by simp [ε])
  obtain ⟨δ,hδ,h⟩:=h
  obtain ⟨x,hx⟩:=exists_rat_btwn (show r<r+δ by simp [hδ])
  specialize h x (by simp [hx]; linarith)
  rw [abs_of_nonneg (by simp; exact StrictMonoOn.of_f_9_8_5 (by simp) (by simp) hx.1 |>.le)] at h
  simp only [f_9_8_5_eq] at h
  rw [
    show {n|q_9_8_5 n<(x:ℝ)}={n|q_9_8_5 n<(r:ℝ)}∪{n|(r:ℝ)≤q_9_8_5 n∧q_9_8_5 n<(x:ℝ)} by ext; grind,
    Summable.tsum_union_disjoint (by
      rw [Set.disjoint_iff_forall_ne]
      intro a ha b hb h
      subst a
      simp at ha hb
      order
    ) (summable_geo.subtype _) (summable_geo.subtype _),
    add_sub_cancel_left,
    show {n|(r:ℝ)≤q_9_8_5 n∧q_9_8_5 n<(x:ℝ)}={n|(r:ℝ)<q_9_8_5 n∧q_9_8_5 n<(x:ℝ)}∪{q_9_8_5.symm r} by
      ext n
      constructor
      . intro h
        simp at h
        simp
        grind
      intro h
      simp at h
      simp
      rcases h with h|h
      . subst n
        simp
        simp at hx
        exact hx.1
      grind,
    Summable.tsum_union_disjoint (by
      rw [Set.disjoint_iff_forall_ne]
      intro a ha b hb h
      subst a
      subst b
      simp at ha
    ) (summable_geo.subtype _) (summable_geo.subtype _),
    tsum_singleton (b:=q_9_8_5.symm r) (f:=fun n:ℕ↦2^(-n:ℤ))
  ] at h
  simp only [ε,g_9_8_5,add_lt_iff_neg_right] at h
  rw [lt_iff_not_ge] at h
  apply h
  exact Summable.tsum_pos (summable_geo.subtype _) (by intro _; simp) (by
    choose q hq using exists_rat_btwn hx.1
    simp at hq
    exact ⟨q_9_8_5.symm q,by simp [hq]⟩
  ) (by simp) |>.le

/-- Exercise 9.8.5(c) -/
theorem ContinuousAt.of_f_9_8_5 {x:ℝ} (hx: ¬ ∃ r:ℚ, x = r) : ContinuousAt f_9_8_5 x := by
  let fn(N:ℕ):ℝ→ℝ:=fun x↦∑' n:↑{n|q_9_8_5 n<x∧n≤N},(2:ℝ)^(-n:ℤ)
  rw [←continuousWithinAt_univ,ContinuousWithinAt.iff]
  intro ε hε
  --2^n≥n+1≥1/ε
  obtain ⟨N,hN⟩:=exists_nat_gt (3/ε)
  suffices h:Convergesto Set.univ (fn N) (fn N x) x by
    specialize h (ε/3) (by simp [hε])
    obtain ⟨δ,hδ,h⟩:=h
    refine ⟨δ,hδ,?_⟩
    intro x' hx'
    specialize h x' hx'
    suffices h:∀x,|f_9_8_5 x-fn N x|≤ε/3 by
      have:=h x'
      have:=h x
      grind
    intro x
    apply le_trans _ (show (2:ℝ)^(-N:ℤ)≤ε/3 by
      simp
      field_simp at hN ⊢
      apply hN.le.trans
      field_simp
      apply (show (N:ℝ)≤1+N by simp).trans
      apply le_of_eq_of_le _ (one_add_mul_sub_le_pow (by norm_num) N)
      norm_num
    )
    rw [
      show f_9_8_5 x-fn N x=?_ by
        simp only [f_9_8_5_eq,fn]
        rw [
          show {n|q_9_8_5 n<(x:ℝ)}={n|q_9_8_5 n<(x:ℝ)∧n≤N}∪{n|q_9_8_5 n<(x:ℝ)∧n>N} by ext; grind,
          Summable.tsum_union_disjoint (by
            rw [Set.disjoint_iff_forall_ne]
            intro a ha b hb h
            subst a
            simp at ha hb
            order
          ) (summable_geo.subtype _) (summable_geo.subtype _),
          add_sub_cancel_left,
        ],
      abs_of_nonneg (by
        by_cases h:Nonempty {n|q_9_8_5 n<(x:ℝ)∧n>N}
        . exact Summable.tsum_pos (summable_geo.subtype _) (by intro _; simp) h.some (by simp) |>.le
        rw [Set.not_nonempty_iff_eq_empty'] at h
        rw [h]
        simp
      ),
    ]
    apply le_trans _ (show ∑' n:{n|n>N},(2:ℝ)^(-n:ℤ)≤_ by
      clear hN h
      induction N with
      | zero=>
        norm_num
        suffices h:∑' n:(Set.univ:Set ℕ),(2:ℝ)^(-n:ℤ)=2 by
          rw [
            show .univ={n|n>0}∪{0} by ext; grind,
            Summable.tsum_union_disjoint (by
              rw [Set.disjoint_iff_forall_ne]
              intro a ha b hb h
              subst a
              simp at ha hb
              order
            ) (summable_geo.subtype _) (summable_geo.subtype _),
            tsum_singleton (f:=fun n:ℕ↦2^(-n:ℤ)),
          ] at h
          norm_num at h
          linarith
        apply Eq.trans _ (tsum_geometric_inv_two)
        simp
        exact Equiv.tsum_eq (Equiv.Set.univ ℕ) (fun n↦((2:ℝ)^n)⁻¹)
      | succ N ih=>
        rw [
          show {n|n>N}={n|n>N+1}∪{N+1} by ext; grind,
          Summable.tsum_union_disjoint (by
            rw [Set.disjoint_iff_forall_ne]
            intro a ha b hb h
            subst a
            simp at ha hb
            order
          ) (summable_geo.subtype _) (summable_geo.subtype _),
          tsum_singleton (f:=fun n:ℕ↦2^(-n:ℤ)),
          ←le_sub_iff_add_le,
        ] at ih
        apply le_of_le_of_eq ih
        rw [
          show (-N:ℤ)=(-(N+1:ℕ):ℤ)+1 by omega,
          zpow_add_one₀ (by simp),
        ]
        ring
    )
    rw [
      show {n|n>N}={n|q_9_8_5 n<(x:ℝ)∧n>N}∪{n|q_9_8_5 n≥(x:ℝ)∧n>N} by ext; simp; grind,
      Summable.tsum_union_disjoint (by
        rw [Set.disjoint_iff_forall_ne]
        intro a ha b hb h
        subst a
        simp at ha hb
        order
      ) (summable_geo.subtype _) (summable_geo.subtype _),
      le_add_iff_nonneg_right
    ]
    by_cases h:Nonempty {n|q_9_8_5 n≥(x:ℝ)∧n>N}
    . exact Summable.tsum_pos (summable_geo.subtype _) (by intro _; simp) h.some (by simp) |>.le
    rw [Set.not_nonempty_iff_eq_empty'] at h
    rw [h]
    simp
  intro ε hε
  let δ:=(Finset.range (N+1)).image (fun n↦|x-q_9_8_5 n|) |>.min' (by simp)
  have hδ:0<δ:=by
    simp [δ]
    intro n nh
    rw [sub_eq_zero]
    contrapose! hx
    subst x
    simp
  refine ⟨δ,hδ,?_⟩
  intro x' hx'
  simp at hx'
  apply lt_of_eq_of_lt _ hε
  simp
  rw [sub_eq_zero]
  simp only [fn]
  suffices h:{n|(q_9_8_5 n)<x'∧n≤N}={n|(q_9_8_5 n)<x∧n≤N} by rw [h]
  ext n
  constructor
  . intro hn
    simp at hn ⊢
    simp [hn]
    by_contra! h
    replace h:¬(δ≤|x-q_9_8_5 n|):=by grind
    apply h
    exact Finset.min'_le _ _ (by
      simp
      use n
      simp [hn]
    )
  intro hn
  simp at hn ⊢
  simp [hn]
  by_contra! h
  replace h:¬(δ≤|x-q_9_8_5 n|):=by grind
  apply h
  exact Finset.min'_le _ _ (by
    simp
    use n
    simp [hn]
  )

end Chapter9
