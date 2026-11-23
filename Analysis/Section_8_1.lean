import Mathlib.Tactic

/-!
# Analysis I, Section 8.1: Countability

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Custom notions for "equal cardinality", "countable", and "at most countable".  Note that Mathlib's
{name}`Countable` typeclass corresponds to what we call "at most countable" in this text.
- Countability of the integers and rationals.

Note that as the Chapter 3 set theory has been deprecated, we will not re-use relevant constructions from that theory here, replacing them with Mathlib counterparts instead.

-/

namespace Chapter8

/-- The definition of equal cardinality. For simplicity we restrict attention to the Type 0 universe.
This is analogous to `Chapter3.SetTheory.Set.EqualCard`, but we are not using the latter since
the Chapter 3 set theory is deprecated. -/
abbrev EqualCard (X Y : Type) : Prop := ∃ f : X → Y, Function.Bijective f

/-- Relation with Mathlib's {name}`Equiv` concept -/
theorem EqualCard.iff {X Y : Type} : EqualCard X Y ↔ Nonempty (X ≃ Y) := by
  simp [EqualCard]; constructor
  . intro ⟨ f, hf ⟩; exact ⟨ .ofBijective f hf ⟩
  intro ⟨ e ⟩; exact ⟨ e.toFun, e.bijective ⟩

/-- Equivalence with Mathlib's {name}`Cardinal.mk` concept -/
theorem EqualCard.iff' {X Y : Type} : EqualCard X Y ↔ Cardinal.mk X = Cardinal.mk Y := by
  simp [Cardinal.eq, iff]

theorem EqualCard.refl (X : Type) : EqualCard X X := by
  use fun a↦a
  constructor
  . intro a b h
    grind
  intro b
  use b

theorem EqualCard.symm {X Y : Type} (hXY : EqualCard X Y) : EqualCard Y X := by
  choose f hf using hXY
  have eq:=Equiv.ofBijective f hf
  use eq.symm
  exact eq.symm.bijective

theorem EqualCard.trans {X Y Z : Type} (hXY : EqualCard X Y) (hYZ : EqualCard Y Z) :
  EqualCard X Z := by
  choose f hf using hXY
  choose g hg using hYZ
  use g∘f
  exact hg.comp hf

instance EqualCard.instSetoid : Setoid Type := ⟨ EqualCard, ⟨ refl, symm, trans ⟩ ⟩

theorem EqualCard.univ (X : Type) : EqualCard (.univ : Set X) X :=
  ⟨ Subtype.val, Subtype.val_injective, by intro _; aesop ⟩

abbrev CountablyInfinite (X : Type) : Prop := EqualCard X ℕ

abbrev AtMostCountable (X : Type) : Prop := CountablyInfinite X ∨ Finite X

theorem CountablyInfinite.equiv {X Y: Type} (hXY : EqualCard X Y) :
  CountablyInfinite X ↔ CountablyInfinite Y := ⟨ hXY.symm.trans, hXY.trans ⟩

theorem Finite.equiv {X Y: Type} (hXY : EqualCard X Y) :
  Finite X ↔ Finite Y := by obtain ⟨ f, hf ⟩ := hXY; exact (Equiv.ofBijective f hf).finite_iff

theorem AtMostCountable.equiv {X Y: Type} (hXY : EqualCard X Y) :
  AtMostCountable X ↔ AtMostCountable Y := by
  simp [AtMostCountable, CountablyInfinite.equiv hXY, Finite.equiv hXY]

/-- Equivalence with Mathlib's {name}`Denumerable` concept (cf. Remark 8.1.2) -/
theorem CountablyInfinite.iff (X : Type) : CountablyInfinite X ↔ Nonempty (Denumerable X) := by
  simp [CountablyInfinite, EqualCard.iff]; constructor
  . intro ⟨ e ⟩; exact ⟨ Denumerable.mk' e ⟩
  intro ⟨ h ⟩; exact ⟨ h.eqv X ⟩

/-- Equivalence with Mathlib's {name}`Countable` typeclass -/
theorem CountablyInfinite.iff' (X : Type) : CountablyInfinite X ↔ Countable X ∧ Infinite X := by
  rw [iff, nonempty_denumerable_iff]

theorem CountablyInfinite.toCountable {X : Type} (hX: CountablyInfinite X) : Countable X := by
  simp_all [iff']

theorem CountablyInfinite.toInfinite {X : Type} (hX: CountablyInfinite X) : Infinite X := by
  simp_all [iff']

theorem AtMostCountable.iff (X : Type) : AtMostCountable X ↔ Countable X := by
  observe h1 : CountablyInfinite X ↔ Countable X ∧ Infinite X
  observe h2 : Finite X ∨ Infinite X
  observe h3 : Finite X → Countable X
  tauto

theorem CountablyInfinite.iff_image_inj {A:Type} (X: Set A) : CountablyInfinite X ↔ ∃ f : ℕ ↪ A, X = f '' .univ := by
  constructor
  . intro ⟨ g, hg ⟩
    choose f hleft hright using Function.bijective_iff_has_inverse.mp hg
    refine ⟨ ⟨ Subtype.val ∘ f, ?_ ⟩, ?_ ⟩
    . intro x y hxy; apply hright.injective; simp_all [Subtype.val_inj]
    ext; simp; constructor
    . intro hx; use g ⟨ _, hx ⟩; simp [hleft _]
    rintro ⟨ _, rfl ⟩; aesop
  intro ⟨ f, hf ⟩
  have := Function.leftInverse_invFun (Function.Embedding.injective f)
  use (Function.invFun f) ∘ Subtype.val; split_ands
  . rintro ⟨ x, hx ⟩ ⟨ y, hy ⟩ h; grind
  intro n; use ⟨ f n, by aesop ⟩; grind

/-- Examples 8.1.3 -/
lemma Nat.countable : CountablyInfinite ℕ := by
  use fun n↦n
  constructor
  . intro i j hij
    simp at hij
    exact hij
  intro j
  use j

example : CountablyInfinite (.univ \ {0}: Set ℕ) := by
  use fun n↦n-1
  constructor
  . intro i j hij
    simp at hij
    grind
  intro j
  use ⟨j+1,by grind⟩
  simp

example : CountablyInfinite ((fun n:ℕ ↦ 2*n) '' .univ) := by
  use fun n↦n/2
  constructor
  . intro i j hij
    simp at hij
    grind
  intro j
  use ⟨j*2,by grind⟩
  simp


/-- Proposition 8.1.4 (Well ordering principle) / Exercise 8.1.2 -/
theorem Nat.exists_unique_min {X : Set ℕ} (hX : X.Nonempty) :
  ∃! m ∈ X, ∀ n ∈ X, m ≤ n := by
  have:∃m∈X,∀n∈X,m≤n:=by
    by_contra h
    simp at h
    choose x hx using hX
    exact Nat.strong_induction_on x (fun n ih (hn:n∈X)↦by
      choose m hm using h n hn
      exact ih m hm.2 hm.1
    ) hx
  choose m hm using this
  refine ⟨m,hm,?_⟩
  intro m' hm'
  exact le_antisymm (hm'.2 m hm.1) (hm.2 m' hm'.1)

def Int.exists_unique_min : Decidable (∀ (X : Set ℤ) (hX : X.Nonempty), ∃! m ∈ X, ∀ n ∈ X, m ≤ n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  simp
  use .univ
  constructor
  . simp
  simp
  intro h
  choose m hm _ using h
  specialize hm (m-1)
  simp at hm

def NNRat.exists_unique_min : Decidable (∀ (X : Set NNRat) (hX : X.Nonempty), ∃! m ∈ X, ∀ n ∈ X, m ≤ n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  simp
  use .univ\{0}
  constructor
  . use 1
    simp
  intro h
  choose m hm _ using h
  simp at hm
  have h0:(m:ℚ)≠0:=mod_cast hm.1
  have:=m.property
  simp only [NNRat.val_eq_cast,] at this
  choose q hq using exists_rat_btwn (show 0<(m:ℚ) by grind)
  simp at hq
  have:=hm.2 ⟨q,mod_cast hq.1.le⟩ (by
    intro h
    have:=congrArg Subtype.val h
    simp at this
    linarith
  )
  rw [←NNRat.coe_le_coe] at this
  simp at this
  linarith


open Classical in
noncomputable abbrev Nat.min (X : Set ℕ) : ℕ := if hX : X.Nonempty then (exists_unique_min hX).exists.choose else 0

theorem Nat.min_spec {X : Set ℕ} (hX : X.Nonempty) : min X ∈ X ∧ ∀ n ∈ X, min X ≤ n := by
  simp [hX, min]; exact (exists_unique_min hX).exists.choose_spec

theorem Nat.min_eq {X : Set ℕ} (hX : X.Nonempty) {a:ℕ} (ha : a ∈ X ∧ ∀ n ∈ X, a ≤ n) : min X = a :=
  (exists_unique_min hX).unique (min_spec hX) ha

@[simp]
theorem Nat.min_empty : min ∅ = 0 := by simp [Nat.min]

example : Nat.min ((fun n ↦ 2*n) '' (.Ici 1)) = 2 := by
  apply Nat.min_eq
  . use 2
    simp
  constructor
  . simp
  intro n hn
  simp at hn
  choose x hx hxn using hn
  rw [←hxn]
  simp [hx]

theorem Nat.min_eq_sInf {X : Set ℕ} (hX : X.Nonempty) : min X = sInf X := by
  apply Nat.min_eq
  . exact hX
  constructor
  . exact Nat.sInf_mem hX
  intro n hn
  exact Nat.sInf_le hn

open Classical in
/-- Equivalence with Mathlib's {name}`Nat.find` method -/
theorem Nat.min_eq_find {X : Set ℕ} (hX : X.Nonempty) : min X = Nat.find hX := by
  symm; rw [Nat.find_eq_iff]; have := min_spec hX; grind

lemma injective_of_strictMono {f: ℕ → ℕ} (hf: StrictMono f) : Function.Injective f := by
  intro a b hab
  rcases lt_trichotomy a b with h|h|h
  . have:=hf h
    linarith
  . exact h
  have:=hf h
  linarith

lemma strictMono_ge_n {f: ℕ → ℕ} (hf: StrictMono f) (n:ℕ) : f n ≥ n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    have:=hf (show n<n+1 by omega)
    omega

/-- Proposition 8.1.5 -/
theorem Nat.monotone_enum_of_infinite (X : Set ℕ) [Infinite X] : ∃! f : ℕ → X, Function.Bijective f ∧ StrictMono f := by
  -- This proof is written to follow the structure of the original text.
  let a : ℕ → ℕ := Nat.strongRec (fun n a ↦ min { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m h })
  have ha : ∀ n, a n = min { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := Nat.strongRec.eq_def _
  have ha_infinite (n:ℕ) : Infinite { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := by
    by_contra hX'
    set X':Set ℕ:={x|x∈X∧∀m<n,x≠a m}
    simp at hX'
    let f:Fin n→Set ℕ:=fun m↦{a m}
    let F:Set ℕ:=⋃m:Fin n,f m
    have hF:Finite F:=by
      apply Set.finite_iUnion
      intro i
      simp [f]
    have hX:X⊆X'∪F:=by
      intro x hx
      simp
      by_cases h:∀m<n,x≠a m
      . left
        simp [X']
        exact ⟨hx,h⟩
      simp at h
      choose m hm ham using h
      right
      rw [Set.mem_iUnion]
      use ⟨m,by simp [hm]⟩
      simp [f,ham]
    have:=Set.Finite.union hX' hF |>.subset hX
    exact Finite.false this.to_subtype
  have ha_nonempty (n:ℕ) : { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m }.Nonempty := Set.Nonempty.of_subtype
  have ha_mono : StrictMono a := by
    have hind:∀n,a n<a (n+1):=by
      intro n
      have han:=by
        specialize ha n
        specialize ha_nonempty n
        have:=min_spec ha_nonempty
        rw [←ha] at this
        exact this
      have han1:=by
        specialize ha (n+1)
        specialize ha_nonempty (n+1)
        have:=min_spec ha_nonempty
        rw [←ha] at this
        exact this
      simp at han1
      have:=han.2 (a (n+1)) (by
        simp
        simp [han1]
        intro m hm
        exact han1.1.2 m hm.le
      )
      rw [lt_iff_le_and_ne]
      simp [this]
      exact Ne.symm <|han1.1.2 n (by simp)
    intro i j hij
    have:∀n>0,a i<a (i+n):=by
      intro n
      induction n with
      | zero=>simp
      | succ n ih=>
        intro _
        by_cases hn:n>0
        . specialize ih hn
          apply lt_trans ih
          rw [←add_assoc]
          exact hind (i+n)
        simp at hn
        rw [hn]
        simp
        exact hind i
    specialize this (j-i) (by simp [hij])
    simp [hij.le] at this
    exact this
  have ha_injective : Function.Injective a := injective_of_strictMono ha_mono
  have haX (n:ℕ) : a n ∈ X := by
    specialize ha n
    specialize ha_nonempty n
    have:=min_spec ha_nonempty
    rw [←ha] at this
    simp at this
    exact this.1.1
  set f : ℕ → X := fun n ↦ ⟨ a n, haX n ⟩
  have hf_injective : Function.Injective f := by
    intro x y hxy; simp [f] at hxy; solve_by_elim
  have hf_surjective : Function.Surjective f := by
    intro ⟨ x, hx ⟩; simp [f]; by_contra
    have h1 (n:ℕ) : x ∈ { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := by
      simp at this
      simp [hx]
      intro m hm
      exact Ne.symm <| this m
    have h2 (n:ℕ) : x ≥ a n := by
      rw [ha n]; exact ge_iff_le.mpr ((min_spec (ha_nonempty n)).2 _ (h1 n))
    have h3 (n:ℕ) : a n ≥ n := strictMono_ge_n ha_mono _
    have h4 (n:ℕ) : x ≥ n := (h3 n).trans (h2 n)
    linarith [h4 (x+1)]
  apply ExistsUnique.intro _ ⟨ ⟨ hf_injective, hf_surjective ⟩, ha_mono ⟩
  intro g ⟨ hg_bijective, hg_mono ⟩; by_contra!
  replace : { n | g n ≠ f n }.Nonempty := by
    contrapose! this
    apply funext; simpa [Set.eq_empty_iff_forall_notMem] using this
  set m := min { n | g n ≠ f n }
  have hm : g m ≠ f m := (min_spec this).1
  have hm' {n:ℕ} (hn: n < m) : g n = f n := by by_contra hgfn; linarith [(min_spec this).2 n (by simp [hgfn])]
  have hgm : g m = min { x ∈ X | ∀ (n:ℕ) (h:n < m), x ≠ a n } := by
    specialize ha_nonempty m
    have hx:=min_spec ha_nonempty
    set x:=(min {x∈X|∀n<m,x≠a n})
    simp at hx
    have:=hx.2 (g m) (g m).property (by
      intro n hn
      specialize hm' hn
      simp [f] at hm'
      have:=congrArg Subtype.val hm'
      simp only at this
      rw [←this]
      intro h
      rw [Subtype.val_inj,] at h
      have:=hg_bijective.injective h
      linarith
    )
    rw [le_iff_eq_or_lt] at this
    rcases this with heq|hlt
    . exact heq.symm
    have:∀n,g n≠x:=by
      intro n
      rcases lt_trichotomy n m with h|h|h
      . specialize hm' h
        rw [hm']
        simp [f]
        exact Ne.symm <|hx.1.2 n h
      . rw [h]
        linarith
      specialize hg_mono h
      have:(g m).val<g n:=by simp [hg_mono]
      have:=lt_trans hlt this
      linarith
    choose n hn using hg_bijective.surjective ⟨x,hx.1.1⟩
    specialize this n
    exfalso
    apply this
    have:=congrArg Subtype.val hn
    simp only at this
    exact this
  rw [←ha m] at hgm; contrapose! hm; exact Subtype.val_injective hgm

theorem Nat.countable_of_infinite (X : Set ℕ) [Infinite X] : CountablyInfinite X := by
  have := (monotone_enum_of_infinite X).exists
  exact EqualCard.symm ⟨ this.choose, this.choose_spec.1 ⟩

/-- Corollary 8.1.6 -/
theorem Nat.atMostCountable_subset (X: Set ℕ) : AtMostCountable X := by
  obtain _ | _ := finite_or_infinite X
  . tauto
  simp [AtMostCountable, countable_of_infinite]

/-- Corollary 8.1.7 -/
theorem AtMostCountable.subset {X: Type} (hX : AtMostCountable X) (Y: Set X) : AtMostCountable Y := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ f, hf ⟩ | hX := hX
  . let f' : Y → f '' Y := fun y ↦ ⟨ f y, by aesop ⟩
    have hf' : Function.Bijective f' := by
      constructor
      . intro a b hab
        simp [f'] at hab
        apply hf.injective at hab
        grind
      intro b
      have hb:=b.property
      rw [Set.mem_image] at hb
      choose a ha hfa using hb
      use ⟨a,ha⟩
      simp [f']
      grind
    rw [equiv ⟨ _, hf' ⟩ ]; apply Nat.atMostCountable_subset
  simp [AtMostCountable, show Finite Y by infer_instance]

theorem AtMostCountable.subset' {A: Type} {X Y: Set A} (hX: AtMostCountable X) (hY: Y ⊆ X) : AtMostCountable Y := by
  refine' (equiv ⟨ fun y ↦ ⟨ ↑↑y, y.property ⟩, _, _ ⟩).mp (subset hX { x : X | ↑x ∈ Y })
  . intro ⟨ ⟨ _, _ ⟩, _ ⟩ ⟨ ⟨ _, _ ⟩, _ ⟩ _; simp_all
  intro ⟨ y, hy ⟩; use ⟨ ⟨ y, hY hy ⟩, by aesop ⟩

/-- Proposition 8.1.8 / Exercise 8.1.4 -/
theorem AtMostCountable.image_nat (Y: Type) (f: ℕ → Y) : AtMostCountable (f '' .univ) := by
  let X:={n|∀m<n,f n≠f m}
  have hX:=subset' (X:=.univ) (Y:=X) (by
    left
    use fun n↦n
    constructor
    . intro i j hij
      simp at hij
      grind
    intro j
    use ⟨j,by simp⟩
  ) (by
    intro x hx
    simp
  )
  apply equiv _ |>.mp hX
  use fun x↦⟨f x,by simp⟩
  constructor
  . intro x y hxy
    have hx:=x.property
    have hy:=y.property
    simp only [ne_eq,Set.mem_setOf_eq,X] at hx hy
    simp at hxy
    grind
  intro y
  have hy:=y.property
  simp at hy
  let N:={n|f n=y}
  have hN:Set.Nonempty N:=by
    choose n hn using hy
    use n
    simp [N]
    exact hn
  have hx:=Nat.min_spec hN
  set x:=Nat.min N
  use ⟨x,by
    simp [X]
    intro m hm h
    have:=hx.2 m (by
      simp [N] at hx ⊢
      rw [←hx.1]
      exact h.symm
    )
    linarith
  ⟩
  simp
  simp [N] at hx
  grind

/-- Corollary 8.1.9 / Exercise 8.1.5 -/
theorem AtMostCountable.image {X:Type} (hX: CountablyInfinite X) {Y: Type} (f: X → Y) : AtMostCountable (f '' .univ) := by
  choose g hg using hX
  have eq:=Equiv.ofBijective _ hg
  let f':=fun n↦f <|eq.symm n
  have hf':=image_nat _ f'
  apply equiv _ |>.mp hf'
  use fun y'↦⟨y',by
    have:=y'.property
    simp at this ⊢
    choose n hn using this
    use eq.symm n
  ⟩
  constructor
  . intro a b hab
    simp at hab
    grind
  intro y
  use ⟨y,by
    have:=y.property
    simp at this ⊢
    choose x hx using this
    use eq x
    simp [f']
    exact hx
  ⟩

/-- Proposition 8.1.10 / Exercise 8.1.7 -/
theorem CountablyInfinite.union {A:Type} {X Y: Set A} (hX: CountablyInfinite X) (hY: CountablyInfinite Y) :
  CountablyInfinite (X ∪ Y: Set A) := by
  have:=hX
  choose _ hf using this
  have f:=Equiv.ofBijective _ hf
  choose _ hg using hY
  have g:=Equiv.ofBijective _ hg
  let φ:ℕ→(X∪Y:Set A):=fun n↦
    if Even n then ⟨f.symm <|n/2,by simp⟩
    else ⟨g.symm <|n/2,by simp⟩
  have h:=AtMostCountable.image_nat _ φ
  rcases h with h|h
  . apply equiv _ |>.mp h
    use fun a↦⟨a,by simp⟩
    constructor
    . intro a b hab
      simp at hab
      grind
    intro b
    use ⟨b,by
      simp
      have hb:=b.property
      simp only [Set.mem_union] at hb
      rcases hb with hb|hb
      . use 2*(f ⟨b,hb⟩)
        simp [φ]
      let n:=g ⟨b,hb⟩
      use 2*n+1
      simp [φ,show (2*n+1)/2=n by omega,n]
    ⟩
  have:=Finite.of_injective (α:=X) (β:=φ '' Set.univ) (by
    intro x
    exact ⟨φ <|2*(f x),by simp⟩
  ) (by
    intro a b hab
    simp [φ] at hab
    grind
  )
  rw [CountablyInfinite.iff'] at hX
  exact hX.2.not_finite this |>.elim

/-- Corollary 8.1.11 -/
theorem Int.countablyInfinite : CountablyInfinite ℤ := by
  -- This proof is written to follow the structure of the original text.
  have h1 : CountablyInfinite {n:ℤ | n ≥ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ (↑·:ℕ → ℤ), by intro _ _ _; simp_all ⟩
    ext n; simp; refine ⟨ ?_, by aesop ⟩
    . intro h; use n.toNat; simp [h]
  have h2 : CountablyInfinite {n:ℤ | n ≤ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ (-↑·:ℕ → ℤ), by intro _ _ _; simp_all ⟩
    ext n; simp; refine ⟨ ?_, by aesop ⟩
    intro h; use (-n).toNat; simp [h]
  have : CountablyInfinite (.univ : Set ℤ) := by
    convert h1.union h2; ext; simp; omega
  rwa [←CountablyInfinite.equiv (.univ _)]

/-- Lemma 8.1.12 -/
theorem CountablyInfinite.lower_diag : CountablyInfinite { n : ℕ × ℕ | n.2 ≤ n.1 } := by
  -- This proof is written to follow the structure of the original text.
  let A := { n : ℕ × ℕ | n.2 ≤ n.1 }
  let a : ℕ → ℕ := fun n ↦ ∑ m ∈ .range (n+1), m
  have ha : StrictMono a := by
    intro i j hij
    have:∀n>0,a i<a (i+n):=by
      intro n
      induction n with
      | zero=>simp
      | succ n ih=>
        intro _
        by_cases hn:n>0
        . specialize ih hn
          apply lt_trans ih
          set an:=a (i+n)
          rw [←add_assoc]
          simp [a]
          rw [Finset.sum_range_succ]
          change an<an+_
          simp
        simp at hn
        rw [hn]
        simp
        set an:=a i
        simp [a]
        rw [Finset.sum_range_succ]
        change an<an+_
        simp
    specialize this (j-i) (by simp [hij])
    simp [hij.le] at this
    exact this
  let f : A → ℕ := fun ⟨ (n, m), _ ⟩ ↦ a n + m
  have hf : Function.Injective f := by
    rintro ⟨ ⟨ n, m ⟩, hnm ⟩ ⟨ ⟨ n',m'⟩, hnm' ⟩ h
    simp [A,f] at hnm hnm' ⊢ h
    obtain hnn' | rfl | hnn' := lt_trichotomy n n'
    . have : a n' + m' > a n + m := by calc
        _ ≥ a n' := by linarith
        _ ≥ a (n+1) := ha.monotone (by linarith)
        _ = a n + (n + 1) := Finset.sum_range_succ id _
        _ > a n + m := by linarith
      linarith
    . simpa using h
    have : a n + m > a n' + m' := by calc
        _ ≥ a n := by linarith
        _ ≥ a (n'+1) := ha.monotone (by linarith)
        _ = a n' + (n' + 1) := Finset.sum_range_succ id _
        _ > a n' + m' := by linarith
    linarith
  let f' : A → f '' .univ := fun p ↦ ⟨ f p, by aesop ⟩
  have hf' : Function.Bijective f' := by
    constructor
    . intro p q hpq; simp [f'] at hpq; solve_by_elim
    intro ⟨ l, hl ⟩; simp at hl
    obtain ⟨ n, m, q, rfl ⟩ := hl; use ⟨ (n, m), q ⟩
  have : AtMostCountable A := by rw [AtMostCountable.equiv ⟨ _, hf' ⟩]; apply Nat.atMostCountable_subset
  have hfin : ¬ Finite A := by
    intro hA
    have:=Finite.of_injective (α:=ℕ) (β:=A) (by
      intro n
      use (n,n)
      simp [A]
    ) (by
      intro i j hij
      simp at hij
      exact hij
    )
    exact Finite.false this
  simp [AtMostCountable] at this; tauto

/-- Corollary 8.1.13 -/
theorem CountablyInfinite.prod_nat : CountablyInfinite (ℕ × ℕ) := by
  have upper_diag : CountablyInfinite { n : ℕ × ℕ | n.1 ≤ n.2 } := by
    refine (equiv ⟨ fun ⟨ (n, m), _ ⟩ ↦ ⟨ (m, n), by aesop ⟩, ?_, ?_ ⟩).mp lower_diag
    . intro ⟨ (_, _), _ ⟩ ⟨ (_, _), _ ⟩ _; aesop
    intro ⟨ (n, m), _ ⟩; use ⟨ (m, n), by aesop ⟩
  have : CountablyInfinite (.univ : Set (ℕ × ℕ)) := by
    convert union lower_diag upper_diag; ext ⟨ n, m ⟩; simp; omega
  exact (equiv (.univ _)).mp this

/-- Corollary 8.1.14 / Exercise 8.1.8 -/
theorem CountablyInfinite.prod {X Y:Type} (hX: CountablyInfinite X) (hY: CountablyInfinite Y) :
  CountablyInfinite (X × Y) := by
  apply equiv _ |>.mpr prod_nat
  choose f hf using hX
  have f:=Equiv.ofBijective _ hf
  choose g hg using hY
  have g:=Equiv.ofBijective _ hg
  use fun (x,y)↦(f x,g y)
  constructor
  . intro a b hab
    simp at hab
    grind
  intro b
  use (f.symm b.1,g.symm b.2)
  simp

/-- Corollary 8.1.15 -/
theorem Rat.countablyInfinite : CountablyInfinite ℚ := by
  -- This proof is written to follow the structure of the original text.
  have : CountablyInfinite { n:ℤ | n ≠ 0 } := by
    apply CountablyInfinite.equiv _ |>.mpr Int.countablyInfinite
    use fun n↦
      if (n:ℤ)>0 then n-1
      else n
    constructor
    . intro i j hij
      simp at hij
      grind
    intro j
    by_cases hj:j<0
    . use ⟨j,by simp; omega⟩
      simp [hj.le]
    use ⟨j+1,by simp; omega⟩
    simp
    omega
  apply Int.countablyInfinite.prod at this
  let f : ℤ × { n:ℤ | n ≠ 0 } → ℚ := fun (a,b) ↦ (a/b:ℚ)
  replace := AtMostCountable.image this f
  have h : f '' .univ = .univ := by
    ext q
    simp
    refine ⟨q.num,q.den,by have:=q.den_pos; omega,?_⟩
    simp [f]
    exact Rat.num_div_den q
  rcases this with h1 | h2
  · have h1' : CountablyInfinite (Set.univ : Set ℚ) := h ▸ h1
    rwa [CountablyInfinite.equiv (EqualCard.univ _)] at h1'
  · have h2' : Finite (Set.univ : Set ℚ) := h ▸ h2
    rw [Set.finite_coe_iff, Set.finite_univ_iff] at h2'
    exact absurd h2' (not_finite_iff_infinite.mpr inferInstance)

/-- Exercise 8.1.1 -/
noncomputable def choice{X:Type} (hX:Infinite X) (x:X):ℕ→X
| 0=>x
| n+1=>by
  classical
  exact hX.exists_notMem_finset (Finset.image (fun i:Fin (n+1)↦choice hX x i) .univ) |>.choose

lemma choice_inj{X:Type} (hX:Infinite X) (x:X):Function.Injective <|choice hX x:=by
  intro i j hij
  cases i with
  | zero=>
    simp [choice] at hij
    cases j with
    | zero=>
      rfl
    | succ j=>
      rw [choice.eq_2] at hij
      set hj:=choice._proof_4 hX x j
      have:=hj.choose_spec
      set x':=hj.choose
      simp at this
      specialize this 0
      simp [choice] at this
      exact this hij |>.elim
  | succ i=>
    cases j with
    | zero=>
      rw [choice.eq_2] at hij
      set hi:=choice._proof_4 hX x i
      have:=hi.choose_spec
      set x':=hi.choose
      simp at this
      specialize this 0
      simp [choice] at hij this
      exact this hij.symm |>.elim
    | succ j=>
      rw [choice.eq_2,choice.eq_2] at hij
      set hi:=choice._proof_4 hX x i
      set hj:=choice._proof_4 hX x j
      have hxi:=hi.choose_spec
      set xi:=hi.choose
      simp at hxi
      have hxj:=hj.choose_spec
      set xj:=hj.choose
      simp at hxj
      rcases lt_trichotomy i j with h|h|h
      . specialize hxj ⟨i+1,by simp [h]⟩
        exfalso
        apply hxj
        rw [←hij]
        simp
        rw [choice.eq_2]
      . simp [h]
      specialize hxi ⟨j+1,by simp [h]⟩
      exfalso
      apply hxi
      rw [hij]
      simp
      rw [choice.eq_2]

example (X: Type) : Infinite X ↔ ∃ Y : Set X, Y ≠ .univ ∧ EqualCard Y X := by
  constructor
  . intro hX
    let x:=hX.nonempty.some
    use .univ\{x}
    simp
    apply EqualCard.symm
    classical
    use fun a↦
      if h:∃n:ℕ,choice hX x n=a then ⟨choice hX x (h.choose+1),by
        simp
        rw [choice.eq_2]
        set p:=choice._proof_4 hX x h.choose
        have hp:=p.choose_spec
        contrapose! hp
        rw [hp]
        simp
        use 0
        simp [choice]
      ⟩
      else ⟨a,by
        simp at h ⊢
        specialize h 0
        simp [choice] at h
        exact Ne.symm h
      ⟩
    constructor
    . intro a b hab
      simp at hab
      by_cases ha:∃n,choice hX x n=a
      . simp [ha] at hab
        by_cases hb:∃n,choice hX x n=b
        . simp [hb] at hab
          apply choice_inj at hab
          set ha':=of_eq_true (eq_true ha)
          set hb':=of_eq_true (eq_true hb)
          simp at hab
          rw [←ha'.choose_spec,←hb'.choose_spec,hab]
        simp [hb] at hab
        simp at hb
        specialize hb (ha.choose+1)
        exact hb hab |>.elim
      simp [ha] at hab
      by_cases hb:∃n,choice hX x n=b
      . simp [hb] at hab
        simp at ha
        specialize ha (hb.choose+1)
        exact ha hab.symm |>.elim
      simp [hb] at hab
      exact hab
    intro b
    by_cases hb:∃n,choice hX x n=b
    . choose n hn using hb
      have h0:n>0:=by
        by_contra
        simp at this
        simp [this,choice] at hn
        grind
      set p:=choice hX x (n-1)
      use p
      simp [p]
      apply Subtype.val_inj.mp
      simp only
      rw [←hn]
      congr
      set hp:=of_eq_true (exists_apply_eq_apply._simp_1 (choice hX x) (n - 1))
      have:=hp.choose_spec
      apply choice_inj hX x at this
      omega
    use b
    simp [hb]
  intro h
  choose Y hY hYX using h
  by_contra h
  simp at h
  choose f hf using hYX
  have f:=Equiv.ofBijective _ hf
  let g:X→X:=fun x↦f.symm x
  have:∃x:X,x∉Y:=by
    contrapose! hY
    ext x
    simp
    exact hY x
  choose x hx using this
  have hg:Function.Surjective g:=by
    have:Function.Injective g:=by
      intro a b hab
      simp [g,Subtype.val_inj] at hab
      exact hab
    exact Finite.injective_iff_surjective.mp this
  specialize hg x
  choose a ha using hg
  simp [g] at ha
  rw [←ha] at hx
  simp at hx

/-- Exercise 8.1.6 -/
theorem AtMostCountable.iff_inj (A: Type) : AtMostCountable A ↔ ∃ f : A → ℕ, Function.Injective f := by
  constructor
  . intro h
    rcases h with h|h
    . choose f hf using h
      use f
      exact hf.injective
    have f:=h.equivFin
    use fun a↦f a
    intro a b hab
    simp [Fin.val_inj] at hab
    exact hab
  intro h
  choose f hf using h
  by_cases hA:Nonempty A
  . have hinvf:=Function.invFun_surjective hf
    set invf:=Function.invFun f
    apply AtMostCountable.equiv _ |>.mp (AtMostCountable.image_nat _ invf)
    use fun a↦a
    constructor
    . intro a b hab
      simp at hab
      grind
    intro b
    use ⟨b,by
      simp
      exact hinvf b
    ⟩
  simp at hA
  right
  use fun a↦(hA.elim a:Fin 0)
  use fun n↦Fin.elim0 n
  . intro a
    exact hA.elim a
  intro n
  exact Fin.elim0 n

/-- Exercise 8.1.9 -/
theorem AtMostCountable.iUnion {I X:Type} (hI: AtMostCountable I) (A: I → Set X) (hA: ∀ i, AtMostCountable (A i)) :
  AtMostCountable (⋃ i, A i) := by
  apply AtMostCountable.iff_inj _ |>.mpr
  rw [AtMostCountable.iff_inj] at hI
  choose fi hfi using hI
  have hA:∀i,∃fa:A i→ℕ,Function.Injective fa:=by
    intro i
    specialize hA i
    exact AtMostCountable.iff_inj _ |>.mp hA
  choose fa hfa using hA
  classical
  let fA:I→X→ℕ:=fun i x↦
    if hx:x∈A i then fa i ⟨x,hx⟩
    else 0
  have hfA(i:I) {a b:X} (ha:a∈A i) (hb:b∈A i) (hab:fA i a=fA i b):a=b:=by
    simp [fA,ha,hb] at hab
    apply hfa i at hab
    simp at hab
    exact hab
  choose fn hfn using CountablyInfinite.prod_nat
  have hx:∀x:⋃i,A i,∃i,x.val∈A i:=by
    intro x
    have:=x.property
    simp only [Set.mem_iUnion] at this
    exact this
  use fun x↦
    let i:=hx x |>.choose
    fn (fi i,fA i x)
  intro a b hab
  simp at hab
  apply hfn.injective at hab
  simp at hab
  obtain ⟨hl,hr⟩:=hab
  apply hfi at hl
  rw [hl] at hr
  apply hfA _ (by
    rw [←hl]
    exact hx a |>.choose_spec
  ) (by
    exact hx b |>.choose_spec
  ) at hr
  grind

/-- Exercise 8.1.10.  Note the lack of the `noncomputable` keyword in the {lit}`abbrev`. -/
def calkin_wilf:ℕ→ℕ×ℕ
| 0=> (1,1)
| n+1=>
  let p:=calkin_wilf (n/2)
  if Even n then (p.1,p.1+p.2)
  else (p.1+p.2,p.2)

lemma calkin_wilf_spec(n:ℕ):(calkin_wilf n).1>0∧(calkin_wilf n).2>0∧Nat.Coprime (calkin_wilf n).1 (calkin_wilf n).2:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>
      simp [calkin_wilf]
    | succ n=>
      simp [calkin_wilf]
      specialize ih (n/2) (by omega)
      split_ands <;> try grind
      set p:=calkin_wilf (n/2)
      by_cases hn:Even n
      . simp [hn]
        exact ih.2.2
      simp [hn]
      exact ih.2.2

def calkin_wilf_inv:ℕ×ℕ→ℕ
| (x,y)=>
  if x=0∨y=0 then 0
  else if x=y then 0
  else if x<y then
    2*(calkin_wilf_inv (x,y-x))+1
  else
    2*(calkin_wilf_inv (x-y,y))+2

lemma calkin_wilf_leftInv:Function.LeftInverse calkin_wilf_inv calkin_wilf:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>
      simp [calkin_wilf,calkin_wilf_inv]
    | succ n=>
      simp [calkin_wilf]
      have hp:=calkin_wilf_spec (n/2)
      set p:=calkin_wilf (n/2)
      by_cases hn:Even n
      . simp [
          hn,
          calkin_wilf_inv,
          show p.1≠0 by omega,
          show p.2≠0 by omega,
          hp,
        ]
        specialize ih (n/2) (by omega)
        rw [ih]
        grind
      simp [
        hn,
        calkin_wilf_inv,
        show p.1≠0 by omega,
        show p.2≠0 by omega,
      ]
      specialize ih (n/2) (by omega)
      rw [ih]
      grind

lemma calkin_wilf_rightInv{p:ℕ×ℕ} (hp:p.1>0∧p.2>0∧Nat.Coprime p.1 p.2):calkin_wilf (calkin_wilf_inv p)=p:=by
  have:∀s,∀p:ℕ×ℕ,p.1>0∧p.2>0∧Nat.Coprime p.1 p.2→p.1+p.2=s→calkin_wilf (calkin_wilf_inv p)=p:=by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih=>
      intro p hp hs
      change calkin_wilf (calkin_wilf_inv (p.1,p.2))=p
      rw [calkin_wilf_inv.eq_1]
      simp [
        show ¬(p.1=0∨p.2=0) by omega,
      ]
      rcases lt_trichotomy p.1 p.2 with h|h|h
      . simp [
          show p.1≠p.2 by omega,
          h,
        ]
        specialize ih p.2 (by omega) (p.1,p.2-p.1) (by
          simp [h.le]
          split_ands <;> try grind
        ) (by simp [h.le])
        simp [calkin_wilf,ih,h.le]
      . simp [h,calkin_wilf]
        grind
      simp [
        show p.1≠p.2 by omega,
        show ¬(p.1<p.2) by omega,
      ]
      specialize ih p.1 (by omega) (p.1-p.2,p.2) (by
        simp [h.le]
        split_ands <;> try grind
      ) (by simp [h.le])
      simp [calkin_wilf]
      set i:=calkin_wilf_inv (p.1-p.2,p.2)
      simp [
        show (2*i+1)/2=i by omega,
        ih,
        h.le
      ]
  exact this (p.1+p.2) p hp rfl

abbrev explicit_bijection : ℕ → ℚ
| 0=>0
| n+1=>
  let p:=calkin_wilf (n/2)
  let q:ℚ:=p.1/p.2
  if Even n then q else -q

def explicit_bijection_inv:ℚ→ℕ:=fun q↦
  if q=0 then 0
  else
    let i:=calkin_wilf_inv (q.num.natAbs,q.den)
    if q>0 then 2*i+1 else 2*i+2

lemma explicit_bijection_leftInv:Function.LeftInverse explicit_bijection_inv explicit_bijection:=by
  intro n
  cases n with
  | zero=>
    simp [explicit_bijection,explicit_bijection_inv]
  | succ n=>
    simp [explicit_bijection]
    by_cases hn:Even n
    . simp [hn]
      have hp:=calkin_wilf_spec (n/2)
      set p:=calkin_wilf (n/2)
      simp [
        explicit_bijection_inv,
        show ¬(p.1=0∨p.2=0) by grind,
        show (0:ℚ)<p.1/p.2 by
          have:(p.2:ℚ)>0:=mod_cast hp.2.1
          field_simp
          simp [hp],
        show (p.1/p.2:ℚ).num.natAbs=p.1 by
          rw [Rat.natCast_div_eq_divInt]
          simp [
            Rat.num_mkRat,
            show p.2≠0 by omega,
            show p.2.gcd p.1=1 by
              rw [Nat.gcd_comm]
              omega,
          ],
        show (p.1/p.2:ℚ).den=p.2 by
          rw [Rat.natCast_div_eq_divInt]
          simp [
            Rat.den_mkRat,
            show p.2≠0 by omega,
            show p.2.gcd p.1=1 by
              rw [Nat.gcd_comm]
              omega,
          ],
      ]
      rw [calkin_wilf_leftInv]
      grind
    simp [hn]
    have hp:=calkin_wilf_spec (n/2)
    set p:=calkin_wilf (n/2)
    simp [
      explicit_bijection_inv,
      show ¬(p.1=0∨p.2=0) by grind,
      show ¬(p.1/p.2<(0:ℚ)) by
        simp
        have:(p.2:ℚ)>0:=mod_cast hp.2.1
        field_simp
        simp,
      show (p.1/p.2:ℚ).num.natAbs=p.1 by
        rw [Rat.natCast_div_eq_divInt]
        simp [
          Rat.num_mkRat,
          show p.2≠0 by omega,
          show p.2.gcd p.1=1 by
            rw [Nat.gcd_comm]
            omega,
        ],
      show (p.1/p.2:ℚ).den=p.2 by
        rw [Rat.natCast_div_eq_divInt]
        simp [
          Rat.den_mkRat,
          show p.2≠0 by omega,
          show p.2.gcd p.1=1 by
            rw [Nat.gcd_comm]
            omega,
        ],
    ]
    rw [calkin_wilf_leftInv]
    grind

theorem explicit_bijection_spec : Function.Bijective explicit_bijection := by
  constructor
  . intro a b hab
    have:=congrArg explicit_bijection_inv hab
    rw [explicit_bijection_leftInv _,explicit_bijection_leftInv _,] at this
    exact this
  intro q
  use explicit_bijection_inv q
  simp [explicit_bijection_inv]
  rcases lt_trichotomy q 0 with h|h|h
  . simp [
      show q≠0 by linarith,
      show ¬(0<q) by linarith,
      explicit_bijection,
    ]
    set i:=calkin_wilf_inv (q.num.natAbs,q.den)
    simp [
      show (2*i+1)/2=i by omega,
      i,
    ]
    set p:=(q.num.natAbs,q.den)
    have hp:p.1>0∧p.2>0∧Nat.Coprime p.1 p.2:=by
      dsimp [p]
      refine ⟨?_,Rat.pos q,q.reduced⟩
      simp
      linarith
    rw [calkin_wilf_rightInv hp]
    simp [p]
    rw [abs_of_nonpos (by simp [h.le]),neg_div,neg_neg]
    exact Rat.num_div_den _
  . simp [h]
  simp [
    show q≠0 by linarith,
    h,
    explicit_bijection,
  ]
  set p:=(q.num.natAbs,q.den)
  have hp:p.1>0∧p.2>0∧Nat.Coprime p.1 p.2:=by
    dsimp [p]
    refine ⟨?_,Rat.pos q,q.reduced⟩
    simp
    linarith
  rw [calkin_wilf_rightInv hp]
  simp [p]
  rw [abs_of_nonneg (by simp [h.le])]
  exact Rat.num_div_den _

end Chapter8
