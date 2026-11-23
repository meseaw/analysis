import Mathlib.Tactic
import Analysis.Section_3_3
import Analysis.Section_3_5
set_option diagnostics true
set_option maxHeartbeats 10000000

/-!
# Analysis I, Section 3.6: Cardinality of sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.


Main constructions and results of this section:

- Cardinality of a set
- Finite and infinite sets
- Connections with Mathlib equivalents

After this section, these notions will be deprecated in favor of their Mathlib equivalents.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

/-- Definition 3.6.1 (Equal cardinality) -/
abbrev SetTheory.Set.EqualCard (X Y:Set) : Prop := ∃ f : X → Y, Function.Bijective f

/-- Example 3.6.2 -/
theorem SetTheory.Set.Example_3_6_2 : EqualCard {0,1,2} {3,4,5} := by
  use open Classical in fun x ↦
    ⟨if x.val = 0 then 3 else if x.val = 1 then 4 else 5, by aesop⟩
  constructor
  · intro; aesop
  intro y
  have : y = (3: Object) ∨ y = (4: Object) ∨ y = (5: Object) := by
    have := y.property
    aesop
  rcases this with (_ | _ | _)
  · use ⟨0, by simp⟩; aesop
  · use ⟨1, by simp⟩; aesop
  · use ⟨2, by simp⟩; aesop

/-- Example 3.6.3 -/
theorem SetTheory.Set.Example_3_6_3 : EqualCard nat (nat.specify (fun x ↦ Even (x:ℕ))) := by
  use fun x↦
    let x2:=(nat_equiv.symm x)+(nat_equiv.symm x)
    ⟨x2,by
      simp
      constructor
      . exact (x2:nat).property
      unfold Even
      use nat_equiv.symm x
    ⟩
  constructor
  . intro x y hxy
    simp at hxy
    rw [←two_mul,←two_mul] at hxy
    have:0<2:=by simp
    have:=Nat.mul_left_cancel this hxy
    simp at this
    rw [this]
  intro x2
  have:=x2.property
  unfold Even at this
  simp at this
  obtain ⟨hx2,⟨r,hr⟩⟩:=this
  use (r:nat)
  simp
  rw [←coe_inj]
  simp
  rw [hr.symm]
  simp

@[refl]
theorem SetTheory.Set.EqualCard.refl (X:Set) : EqualCard X X := by
  use fun x↦x
  constructor
  . intro x y hxy
    simp at hxy
    rw [hxy]
  intro x
  use x

@[symm]
theorem SetTheory.Set.EqualCard.symm {X Y:Set} (h: EqualCard X Y) : EqualCard Y X := by
  obtain ⟨f,hf⟩:=h
  let invf:Y→X:=Function.surjInv hf.surjective
  use invf
  constructor
  . intro x y hxy
    have:=congrArg f hxy
    dsimp [invf] at this
    rw [
      Function.surjInv_eq hf.surjective,
      Function.surjInv_eq hf.surjective,
    ] at this
    rw [this]
  . intro x
    use f x
    dsimp [invf]
    apply hf.injective
    rw [
      Function.surjInv_eq hf.surjective
    ]

@[trans]
theorem SetTheory.Set.EqualCard.trans {X Y Z:Set} (h1: EqualCard X Y) (h2: EqualCard Y Z) : EqualCard X Z := by
  obtain ⟨fxy,hxy⟩:=h1
  obtain ⟨fyz,hyz⟩:=h2
  use fun x↦fyz (fxy x)
  constructor
  . intro x y h
    simp at h
    have:=hyz.injective h
    exact hxy.injective this
  intro z
  obtain ⟨y,hy⟩:=hyz.surjective z
  obtain ⟨x,hx⟩:=hxy.surjective y
  use x
  simp
  rw [hx,hy]

/-- Proposition 3.6.4 / Exercise 3.6.1 -/
instance SetTheory.Set.EqualCard.inst_setoid : Setoid SetTheory.Set := ⟨ EqualCard, {refl, symm, trans} ⟩

/-- Definition 3.6.5 -/
abbrev SetTheory.Set.has_card (X:Set) (n:ℕ) : Prop := X ≈ Fin n

theorem SetTheory.Set.has_card_iff (X:Set) (n:ℕ) :
    X.has_card n ↔ ∃ f: X → Fin n, Function.Bijective f := by
  simp [has_card, HasEquiv.Equiv, instHasEquivOfSetoid, Setoid.r, EqualCard]

/-- Remark 3.6.6 -/
lemma SetTheory.Set.specify_mem {X:Set} {P:X→Prop} (x:X.specify P):
    x.val∈X:=by
  have:=x.property
  simp at this
  obtain ⟨h,_⟩:=this
  exact h

lemma SetTheory.Set.Icc_1_n {n:ℕ} (x:nat.specify (fun x↦1≤(x:ℕ)∧(x:ℕ)≤n)):
    ∃k:ℕ,x.val=((k+1:ℕ):nat).val:=by
  have hx:=specify_mem x
  have:nat_equiv.symm ⟨x.val,hx⟩≠0:=by
    have:=x.property
    simp [hx] at this
    have:=this.1
    rw [Nat.one_le_iff_ne_zero] at this
    exact this
  have:=Nat.exists_eq_succ_of_ne_zero this
  obtain ⟨k,hk⟩:=this
  use k
  simp at hk
  rw [hk.symm]
  simp

theorem SetTheory.Set.Remark_3_6_6 (n:ℕ) :
    (nat.specify (fun x ↦ 1 ≤ (x:ℕ) ∧ (x:ℕ) ≤ n)).has_card n := by
  rw [has_card_iff]
  let f:(nat.specify (fun x ↦ 1 ≤ (x:ℕ) ∧ (x:ℕ) ≤ n))→Fin n:=fun x↦
    have hx:=specify_mem x
    have h:=Icc_1_n x
    let k:=h.choose
    have hk:(k:Object)∈Fin n:=by
      dsimp [Fin]
      simp
      refine ⟨(k:nat).property,?_⟩
      have hk:=h.choose_spec
      change ?_=((k+1:ℕ):nat).val at hk
      simp at hk
      have hk:⟨x,hx⟩=((k+1:ℕ):nat):=by
        rw [←coe_inj]
        simp
        exact hk
      have:nat_equiv.symm ⟨x,hx⟩≤n:=by
        have:=x.property
        simp [hx] at this
        exact this.2
      rw [hk] at this
      simp at this
      exact this
    ⟨k,hk⟩
  use f
  constructor
  . intro x y hxy
    dsimp [f] at hxy
    simp at hxy
    have hx:=(Icc_1_n x).choose_spec
    have hy:=(Icc_1_n y).choose_spec
    rw [hxy] at hx
    have:=hx.trans hy.symm
    rw [coe_inj] at this
    exact this
  intro k
  have hk:k.val∈nat:=specify_mem k
  let m:ℕ:=(nat_equiv.symm ⟨k.val,hk⟩)+1
  have hm:=(m:nat).property
  simp at hm
  have:(m:nat).val∈nat.specify (fun x↦1≤(x:ℕ)∧(x:ℕ)≤n):=by
    simp [hm]
    refine ⟨by
      dsimp [m]
      change 0+1≤?_
      rw [Nat.add_le_add_iff_right]
      exact Nat.zero_le _
    ,?_⟩
    have:=k.property
    simp [hk] at this
    have:=Nat.add_lt_add_right this 1
    change m<n+1 at this
    exact Nat.lt_succ_iff.mp this
  use ⟨(m:nat).val,this⟩
  dsimp [f]
  rw [←coe_inj]
  simp only
  have h:=Icc_1_n ⟨(m:nat).val,this⟩
  change ((h.choose):nat).val=k.val
  have:=h.choose_spec
  dsimp [m] at this
  rw [
    SetTheory.Object.natCast_inj,
  ] at this
  have:=Nat.add_right_cancel this
  rw [this.symm]
  simp

/-- Example 3.6.7 -/
theorem SetTheory.Set.Example_3_6_7a (a:Object) : ({a}:Set).has_card 1 := by
  rw [has_card_iff]
  use fun _ ↦ Fin_mk _ 0 (by simp)
  constructor
  · intro x1 x2 hf; aesop
  intro y
  use ⟨a, by simp⟩
  have := Fin.toNat_lt y
  simp_all

theorem SetTheory.Set.Example_3_6_7b {a b c d:Object} (hab: a ≠ b) (hac: a ≠ c) (had: a ≠ d)
    (hbc: b ≠ c) (hbd: b ≠ d) (hcd: c ≠ d) : ({a,b,c,d}:Set).has_card 4 := by
  rw [has_card_iff]
  use open Classical in fun x ↦ Fin_mk _ (
    if x.val = a then 0 else if x.val = b then 1 else if x.val = c then 2 else 3
  ) (by aesop)
  constructor
  · intro x1 x2 hf; aesop
  intro y
  have : y = (0:ℕ) ∨ y = (1:ℕ) ∨ y = (2:ℕ) ∨ y = (3:ℕ) := by
    have := Fin.toNat_lt y
    omega
  rcases this with (_ | _ | _ | _)
  · use ⟨a, by aesop⟩; aesop
  · use ⟨b, by aesop⟩; aesop
  · use ⟨c, by aesop⟩; aesop
  · use ⟨d, by aesop⟩; aesop

/-- Lemma 3.6.9 -/
theorem SetTheory.Set.pos_card_nonempty {n:ℕ} (h: n ≥ 1) {X:Set} (hX: X.has_card n) : X ≠ ∅ := by
  -- This proof is written to follow the structure of the original text.
  by_contra! this
  have hnon : Fin n ≠ ∅ := by
    apply nonempty_of_inhabited (x := 0); rw [mem_Fin]; use 0, (by omega); rfl
  rw [has_card_iff] at hX
  choose f hf using hX
  obtain ⟨k,hk⟩:=nonempty_def hnon
  have:=hf.surjective ⟨k,hk⟩
  obtain ⟨x,hx⟩:=this
  exact nonempty_of_inhabited x.property this
  -- obtain a contradiction from the fact that `f` is a bijection from the empty set to a
  -- non-empty set.

/-- Exercise 3.6.2a -/
lemma SetTheory.Set.empty_Fin_0:Fin 0=∅:=by
  ext x
  dsimp [Fin]
  simp

theorem SetTheory.Set.has_card_zero {X:Set} : X.has_card 0 ↔ X = ∅ := by
  constructor
  . intro h
    rw [has_card_iff] at h
    choose f hf using h
    by_contra h
    choose x hx using nonempty_def h
    let invf:=Function.surjInv hf.surjective
    have:Function.Surjective invf:=by
      intro x
      have:=Function.surjInv_eq hf.surjective
      use f x
      apply hf.injective
      exact this (f x)
    choose y hy using this ⟨x,hx⟩
    exact nonempty_of_inhabited y.property empty_Fin_0
  intro h
  rw [has_card_iff]
  let f:X→Fin 0:=fun x↦
    False.elim (by
      exact nonempty_of_inhabited x.property h
    )
  use f
  constructor
  . intro x y hxy
    exfalso
    exact nonempty_of_inhabited x.property h
  intro y
  exfalso
  exact nonempty_of_inhabited y.property empty_Fin_0

/-- Lemma 3.6.9 -/
theorem SetTheory.Set.card_erase {n:ℕ} (h: n ≥ 1) {X:Set} (hX: X.has_card n) (x:X) :
    (X \ {x.val}).has_card (n-1) := by
  -- This proof has been rewritten from the original text to try to make it friendlier to
  -- formalize in Lean.
  rw [has_card_iff] at hX; choose f hf using hX
  set X' : Set := X \ {x.val}
  set ι : X' → X := fun ⟨y, hy⟩ ↦ ⟨ y, by aesop ⟩
  observe hι : ∀ x:X', (ι x:Object) = x
  choose m₀ hm₀ hm₀f using (mem_Fin _ _).mp (f x).property
  set g : X' → Fin (n-1) := fun x' ↦
    let := Fin.toNat_lt (f (ι x'))
    let : (f (ι x'):ℕ) ≠ m₀ := by
      by_contra!; simp [←this, Subtype.val_inj, hf.1.eq_iff, ι] at hm₀f
      have := x'.property; aesop
    if h' : f (ι x') < m₀ then Fin_mk _ (f (ι x')) (by omega)
    else Fin_mk _ (f (ι x') - 1) (by omega)
  have hg_def (x':X') : if (f (ι x'):ℕ) < m₀ then (g x':ℕ) = f (ι x') else (g x':ℕ) = f (ι x') - 1 := by
    split_ifs with h' <;> simp [g,h']
  have hg : Function.Bijective g := by
    simp at hm₀f
    have ne_m₀:∀x':X',(f (ι x'):ℕ)≠m₀:=by
      intro x'
      by_contra hx
      rw [hm₀f.symm] at hx
      have hx:f (ι x')=f x:=by
        simp [hx]
      have hx:=hf.injective hx
      simp [ι,←coe_inj] at hx
      have:=x'.property
      simp [X'] at this
      tauto
    have f_ι_inj:∀x' y':X',(f (ι x'):ℕ)=(f (ι y'):ℕ)→x'=y':=by
      intro x' y' hxy
      have hxy:f (ι x')=f (ι y'):=by
        simp [hxy]
      have:=hf.injective hxy
      simp [ι,coe_inj] at this
      exact this
    constructor
    . intro x' y' hxy
      have hxy:(g x':ℕ)=(g y':ℕ):=by
        simp [hxy]
      by_cases hx:(f (ι x'):ℕ)<m₀
      . have:=hg_def x'
        simp [hx] at this
        rw [this] at hxy
        have:=hg_def y'
        by_cases hy:(f (ι y'):ℕ)<m₀
        . simp [hy] at this
          rw [this,] at hxy
          exact f_ι_inj x' y' hxy
        simp [hy] at this
        rw [this] at hxy
        rw [not_lt_iff_eq_or_lt] at hy
        rcases hy with hy|hy
        . exfalso; exact ne_m₀ y' hy
        omega
      have:=hg_def x'
      simp [hx] at this
      rw [this] at hxy
      have:=hg_def y'
      by_cases hy:(f (ι y'):ℕ)<m₀
      . simp [hy] at this
        rw [this] at hxy
        rw [not_lt_iff_eq_or_lt] at hx
        rcases hx with hx|hx
        . exfalso; exact ne_m₀ x' hx
        omega
      simp [hy] at this
      rw [this] at hxy
      simp at hx hy
      have:=ne_m₀ x'
      have:=ne_m₀ y'
      have hxy:(f (ι x'):ℕ)=(f (ι y'):ℕ):=by
        omega
      exact f_ι_inj x' y' hxy
    -- Function.Surjective g
    intro b
    by_cases h:(b:ℕ)<m₀
    . choose a ha using hf.surjective (Fin_mk n b (by
        have:=b.property
        rw [mem_Fin] at this
        choose m hm using this
        have:(b:ℕ)=m:=by
          simpa using hm.2
        rw [this]
        omega
      ))
      have:a.val∈X':=by
        simp [X']
        refine ⟨a.property,?_⟩
        by_contra
        simp [coe_inj] at this
        have:=congrArg f this
        rw [ha] at this
        simp [] at this
        rw [hm₀f] at this
        omega
      use ⟨a.val,this⟩
      have:ι ⟨a.val,this⟩=a:=by
        rw [←coe_inj,]
      simp [g,this,ha,h]
    simp [] at h
    have h:¬((b:ℕ)+1<m₀):=by omega
    let c:=Fin_mk n ((b:ℕ)+1) (by
      have:=b.property
      rw [mem_Fin] at this
      choose m hm using this
      have:=hm.2
      simp at this
      rw [this]
      omega
    )
    have:=hf.surjective c
    choose a ha using this
    have:a.val∈X':=by
      simp [X']
      refine ⟨a.property,?_⟩
      by_contra
      simp [coe_inj] at this
      have:=congrArg f this
      rw [ha] at this
      simp [] at this
      rw [hm₀f] at this
      omega
    use ⟨a.val,this⟩
    have:ι ⟨a.val,this⟩=a:=by
      rw [←coe_inj]
    simp [g,this,ha,h]
  use g

/-- Proposition 3.6.8 (Uniqueness of cardinality) -/
theorem SetTheory.Set.card_uniq {X:Set} {n m:ℕ} (h1: X.has_card n) (h2: X.has_card m) : n = m := by
  -- This proof is written to follow the structure of the original text.
  revert X m; induction' n with n hn
  . intro _ _ h1 h2; rw [has_card_zero] at h1; contrapose! h1
    apply pos_card_nonempty _ h2; omega
  intro X m h1 h2
  have : X ≠ ∅ := pos_card_nonempty (by omega) h1
  choose x hx using nonempty_def this
  have : m ≠ 0 := by contrapose! this; simpa [has_card_zero, this] using h2
  specialize hn (card_erase ?_ h1 ⟨ _, hx ⟩) (card_erase ?_ h2 ⟨ _, hx ⟩) <;> omega

lemma SetTheory.Set.Example_3_6_8_a: ({0,1,2}:Set).has_card 3 := by
  rw [has_card_iff]
  have : ({0, 1, 2}: Set) = SetTheory.Set.Fin 3 := by
    ext x
    simp only [mem_insert, mem_singleton, mem_Fin]
    constructor
    · aesop
    rintro ⟨x, ⟨_, rfl⟩⟩
    simp only [nat_coe_eq_iff]
    omega
  rw [this]
  use id
  exact Function.bijective_id

lemma SetTheory.Set.Example_3_6_8_b: ({3,4}:Set).has_card 2 := by
  rw [has_card_iff]
  use open Classical in fun x ↦ Fin_mk _ (if x = (3:Object) then 0 else 1) (by aesop)
  constructor
  · intro x1 x2
    aesop
  intro y
  have := Fin.toNat_lt y
  have : y = (0:ℕ) ∨ y = (1:ℕ) := by omega
  aesop

lemma SetTheory.Set.Example_3_6_8_c : ¬({0,1,2}:Set) ≈ ({3,4}:Set) := by
  by_contra h
  have h1 : Fin 3 ≈ Fin 2 := (Example_3_6_8_a.symm.trans h).trans Example_3_6_8_b
  have h2 : Fin 3 ≈ Fin 3 := by rfl
  have := card_uniq h1 h2
  contradiction

abbrev SetTheory.Set.finite (X:Set) : Prop := ∃ n:ℕ, X.has_card n

abbrev SetTheory.Set.infinite (X:Set) : Prop := ¬ finite X

/-- Exercise 3.6.3, phrased using Mathlib natural numbers -/
def max:ℕ→ℕ→ℕ:=fun x y↦
  if x<y then y
  else x

def SetTheory.Set.mx{n:ℕ}{f:Fin n→nat}:(i:ℕ)→i≤n→nat
| 0,_=>0
| i+1,ih=>max (mx (n:=n) (f:=f) i (by omega)) (f ⟨i,by
    have:=Nat.lt_iff_add_one_le.mpr ih
    rw [mem_Fin]
    use i
  ⟩)

theorem SetTheory.Set.bounded_on_finite {n:ℕ} (f: Fin n → nat) : ∃ M, ∀ i, (f i:ℕ) ≤ M := by
  let M:=mx (n:=n) (f:=f) n (by omega)
  use M
  intro i
  have him:∀(m:ℕ) (hm:m≤n),∀i:Fin m,
    ((f ⟨i.val,by
      have:=i.property
      rw [mem_Fin] at this
      choose m' hm' using this
      rw [mem_Fin]
      use m'
      refine ⟨?_,hm'.2⟩
      exact Nat.lt_of_lt_of_le hm'.1 hm
    ⟩):ℕ)≤mx (n:=n) (f:=f) m hm:=by
    intro m hm
    induction m with
    | zero=>
      intro i
      have:=i.property
      rw [mem_Fin] at this
      exfalso
      tauto
    | succ m ih=>
      intro i
      by_cases h:(i:ℕ)<m
      . have:=ih (by omega) ⟨i.val,by
          rw [mem_Fin]
          use (i:ℕ)
          simp [h]
        ⟩
        simp [] at this
        simp [mx,max]
        split_ifs with h
        . have:=Nat.le_trans this h.le
          exact this
        exact this
      rw [not_lt_iff_eq_or_lt] at h
      rcases h with heq|h
      . have:((i.val):Object)=(m:Object):=by
          simp [heq]
        simp [mx,max,this]
        split_ifs with h
        . tauto
        simp at h
        exact h
      have:=i.property
      rw [mem_Fin] at this
      choose m' hm' using this
      exfalso
      have:=hm'.2
      simp at this
      rw [this] at h
      omega
  simp [M]
  have:=him n (by omega) i
  simp at this
  exact this

/-- Theorem 3.6.12 -/
theorem SetTheory.Set.nat_infinite : infinite nat := by
  -- This proof is written to follow the structure of the original text.
  by_contra this; choose n hn using this
  simp [has_card] at hn; symm at hn; simp [HasEquiv.Equiv] at hn
  choose f hf using hn; choose M hM using bounded_on_finite f
  replace hf := hf.surjective ↑(M+1); contrapose! hf
  peel hM with hi; contrapose! hi
  apply_fun nat_equiv.symm at hi; simp_all

open Classical in
/-- It is convenient for Lean purposes to give infinite sets the "junk" cardinality of zero. -/
noncomputable def SetTheory.Set.card (X:Set) : ℕ := if h:X.finite then h.choose else 0

theorem SetTheory.Set.has_card_card {X:Set} (hX: X.finite) : X.has_card (SetTheory.Set.card X) := by
  simp [card, hX, hX.choose_spec]

theorem SetTheory.Set.has_card_to_card {X:Set} {n: ℕ}: X.has_card n → X.card = n := by
  intro h; simp [card, card_uniq (⟨ n, h ⟩:X.finite).choose_spec h]; aesop

theorem SetTheory.Set.card_to_has_card {X:Set} {n: ℕ} (hn: n ≠ 0): X.card = n → X.has_card n
  := by grind [card, has_card_card]

theorem SetTheory.Set.card_fin_eq (n:ℕ): (Fin n).has_card n := (has_card_iff _ _).mp ⟨ id, Function.bijective_id ⟩

theorem SetTheory.Set.Fin_card (n:ℕ): (Fin n).card = n := has_card_to_card (card_fin_eq n)

theorem SetTheory.Set.Fin_finite (n:ℕ): (Fin n).finite := ⟨n, card_fin_eq n⟩

theorem SetTheory.Set.EquivCard_to_has_card_eq {X Y:Set} {n: ℕ} (h: X ≈ Y): X.has_card n ↔ Y.has_card n := by
  choose f hf using h; let e := Equiv.ofBijective f hf
  constructor <;> (intro h'; rw [has_card_iff] at *; choose g hg using h')
  . use e.symm.trans (.ofBijective _ hg); apply Equiv.bijective
  . use e.trans (.ofBijective _ hg); apply Equiv.bijective

theorem SetTheory.Set.EquivCard_to_card_eq {X Y:Set} (h: X ≈ Y): X.card = Y.card := by
  by_cases hX: X.finite <;> by_cases hY: Y.finite <;> try rw [finite] at hX hY
  . choose nX hXn using hX; choose nY hYn using hY
    simp [has_card_to_card hXn, has_card_to_card hYn, EquivCard_to_has_card_eq h] at *
    solve_by_elim [card_uniq]
  . choose nX hXn using hX; rw [EquivCard_to_has_card_eq h] at hXn; tauto
  . choose nY hYn using hY; rw [←EquivCard_to_has_card_eq h] at hYn; tauto
  simp [card, hX, hY]

/-- Exercise 3.6.2 -/
theorem SetTheory.Set.empty_iff_card_eq_zero {X:Set} : X = ∅ ↔ X.finite ∧ X.card = 0 := by
  constructor
  . intro h
    have:X.has_card 0:=by
      simp [has_card_iff]
      use fun x↦
        False.elim (nonempty_of_inhabited x.property h)
      constructor
      . intro x y hxy
        exfalso
        exact nonempty_of_inhabited x.property h
      intro y
      exfalso
      have:=y.property
      rw [mem_Fin] at this
      tauto
    constructor
    . use 0
    exact has_card_to_card this
  intro h
  obtain ⟨hl,hr⟩:=h
  simp [finite] at hl
  choose n hn using hl
  have:n=0:=by
    by_contra
    have:=has_card_to_card hn
    rw [hr] at this
    tauto
  rw [this] at hn
  rw [has_card_zero] at hn
  exact hn

lemma SetTheory.Set.empty_of_card_eq_zero {X:Set} (hX : X.finite) : X.card = 0 → X = ∅ := by
  intro h
  rw [empty_iff_card_eq_zero]
  exact ⟨hX, h⟩

lemma SetTheory.Set.finite_of_empty {X:Set} : X = ∅ → X.finite := by
  intro h
  rw [empty_iff_card_eq_zero] at h
  exact h.1

lemma SetTheory.Set.card_eq_zero_of_empty {X:Set} : X = ∅ → X.card = 0 := by
  intro h
  rw [empty_iff_card_eq_zero] at h
  exact h.2

@[simp]
lemma SetTheory.Set.empty_finite : (∅: Set).finite := finite_of_empty rfl

@[simp]
lemma SetTheory.Set.empty_card_eq_zero : (∅: Set).card = 0 := card_eq_zero_of_empty rfl

/-- Proposition 3.6.14 (a) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_insert {X:Set} (hX: X.finite) {x:Object} (hx: x ∉ X) :
    (X ∪ {x}).finite ∧ (X ∪ {x}).card = X.card + 1 := by
  classical
  have:(X∪{x}).has_card (X.card+1):=by
    rw [has_card_iff]
    have:=has_card_card hX
    rw [has_card_iff] at this
    choose f hf using this
    use fun a↦
      if ha:a.val∈X then ⟨(f ⟨a,ha⟩).val,by
        rw [mem_Fin]
        have:=(f ⟨a,ha⟩).property
        rw [mem_Fin] at this
        choose m hm using this
        use m
        tauto
      ⟩else ⟨X.card,by
        rw [mem_Fin]
        use X.card
        tauto
      ⟩
    constructor
    . intro a b hab
      by_cases ha:a.val∈X
      . simp [ha] at hab
        by_cases hb:b.val∈X
        . simp [hb] at hab
          have:f ⟨a,ha⟩=f ⟨b,hb⟩:=by
            simp [hab]
          have:=hf.injective this
          simp [Subtype.mk.injEq,coe_inj] at this
          exact this
        simp [hb] at hab
        have:=(f ⟨a,ha⟩).property
        rw [mem_Fin] at this
        choose m hm using this
        have:=hm.2
        simp at this
        rw [hab] at this
        exfalso
        omega
      simp [ha] at hab
      by_cases hb:b.val∈X
      . simp [hb] at hab
        symm at hab
        simp at hab
        have:=(f ⟨b,hb⟩).property
        rw [mem_Fin] at this
        choose m hm using this
        have:=hm.2
        simp at this
        rw [hab] at this
        exfalso
        omega
      rw [←coe_inj]
      have:=a.property
      simp [mem_union,ha] at this
      rw [this]
      have:=b.property
      simp [mem_union,hb] at this
      rw [this]
    intro y
    by_cases h:(y:Nat)=X.card
    . use ⟨x,by rw [mem_union];simp⟩
      simp [hx]
      simp at h
      exact h.symm
    have:=y.property
    rw [mem_Fin] at this
    simp at h
    simp at this
    rw [le_iff_eq_or_lt] at this
    simp [h] at this
    have:=hf.surjective ⟨y.val,by
      rw [mem_Fin]
      simp [this]
    ⟩
    choose a ha using this
    use ⟨a.val,by rw [mem_union];simp [a.property]⟩
    simp [a.property,ha]
  constructor
  . use X.card+1
  exact has_card_to_card this


/-- Proposition 3.6.14 (b) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_union {X Y:Set} (hX: X.finite) (hY: Y.finite) :
    (X ∪ Y).finite ∧ (X ∪ Y).card ≤ X.card + Y.card := by
  classical
  have:=has_card_card hY
  have lem:∀n,∀Y:Set,Y.has_card n→(X∪Y).finite∧(X∪Y).card≤X.card+n:=by
    intro n
    induction n with
    | zero=>
      intro Y hY
      have:=empty_iff_card_eq_zero.mpr ⟨(by use 0),has_card_to_card hY⟩
      simp [this]
      exact hX
    | succ n ih=>
      intro Y hY
      have:Y≠∅:=by
        by_contra
        have hY:=has_card_to_card hY
        have:=card_eq_zero_of_empty this
        rw [this] at hY
        tauto
      choose y hy using nonempty_def this
      have:=card_erase (n:=n+1) (by omega) hY ⟨y,hy⟩
      simp at this
      have ih:=ih (Y\{y}) this
      choose m hm using ih.1
      have hm':=has_card_to_card hm
      have hmn:m≤X.card+n:=by rw [hm'] at ih;tauto
      choose f hf using hm
      by_cases hyx:y∈X
      . have:X∪Y=X∪(Y\{y}):=by
          ext a
          by_cases ha:a=y
          . simp [ha,hyx]
          simp [ha]
        rw [this]
        refine ⟨ih.1,?_⟩
        rw [←add_assoc]
        have:X.card+n≤X.card+n+1:=by omega
        exact le_trans ih.2 this
      have:y∉X∪(Y\{y}):=by simp [hyx]
      have h:=card_insert (X:=X∪(Y\{y})) ih.1 this
      have:(X∪(Y\{y}))∪{y}=X∪Y:=by
        ext a
        simp
        constructor
        . intro h
          rcases h with h|h
          . tauto
          rw [h.symm] at hy
          tauto
        intro h
        by_cases a=y
        . tauto
        tauto
      rw [this,hm'] at h
      simp [h.1,h.2,←add_assoc,hmn]
  exact lem Y.card Y this

/-- Proposition 3.6.14 (b') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_union_disjoint {X Y:Set} (hX: X.finite) (hY: Y.finite)
  (hdisj: Disjoint X Y) : (X ∪ Y).card = X.card + Y.card := by
  have:=has_card_card hY
  have lem:∀n,∀Y:Set,Disjoint X Y→Y.has_card n→(X∪Y).card=X.card+n:=by
    intro n
    induction n with
    | zero=>
      intro Y hxy hy
      have:=has_card_to_card hy
      have:=empty_iff_card_eq_zero.mpr ⟨(by
        simp [finite]
        use 0)
      ,this⟩
      simp [this]
    | succ n ih=>
      intro Y hxy hY
      have:Y≠∅:=by
        by_contra
        have:=empty_iff_card_eq_zero.mp this
        have hy:=has_card_to_card hY
        simp [this.2] at hy
      choose y hy using nonempty_def this
      have:=card_erase (n:=n+1) (by simp) hY ⟨y,hy⟩
      simp at this
      have hxy':Disjoint X (Y\{y}):=by
        simp [disjoint_iff]
        by_contra
        choose y' hy' using nonempty_def this
        simp [mem_inter] at hy'
        have:y'∈X∩Y:=by rw [mem_inter]; tauto
        have:X∩Y≠∅:=nonempty_of_inhabited this
        simp [disjoint_iff,this] at hxy
      have hY':=this
      have hn:=ih (Y\{y}) hxy' this
      have:y∉X:=by
        by_contra
        have:y∈X∩Y:=by rw [mem_inter]; tauto
        have:X∩Y≠∅:=nonempty_of_inhabited this
        simp [disjoint_iff,this] at hxy
      have:y∉(X∪(Y\{y})):=by
        simp [mem_union,this]
      have:=card_insert (X:=X∪(Y\{y})) (x:=y) (by
        simp [finite]
        use X.card+n
        by_cases h:X.card+n=0
        . rw [h] at hn
          have:X.card=0∧n=0:=by omega
          simp [this.2]
          rw [this.2] at hY'
          have:X=∅:=empty_iff_card_eq_zero.mpr ⟨hX,this.1⟩
          simp [this,hY']
        exact card_to_has_card h hn
      ) this
      have:=this.2
      rw [
        hn,
        Nat.add_assoc,
        show ((X∪(Y\{y}))∪{y})=X∪Y by
          ext a
          simp
          constructor
          . intro h
            rcases h with h|h
            . tauto
            rw [h.symm] at hy
            tauto
          intro h
          by_cases ha:a=y
          . tauto
          left
          tauto
        ,
      ] at this
      exact this
  exact lem Y.card Y hdisj this

/-- Proposition 3.6.14 (c) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_subset {X Y:Set} (hX: X.finite) (hY: Y ⊆ X) :
    Y.finite ∧ Y.card ≤ X.card := by
  have lem:∀n:ℕ,∀X:Set,X.has_card n→∀Y⊆X,Y.finite∧Y.card≤X.card:=by
    intro n
    induction n with
    | zero=>
      intro X hX Y hY
      have:=empty_iff_card_eq_zero.mpr ⟨(by use 0),has_card_to_card hX⟩
      have:Y=∅:=by
        by_contra h
        choose y hy using nonempty_def h
        have hyx:=hY y hy
        rw [this] at hyx
        have:=nonempty_of_inhabited hyx
        tauto
      simp [this]
    | succ n ih=>
      intro X hX Y hY
      have:=has_card_to_card hX
      rw [this]
      have:X≠∅:=by
        by_contra h
        have:=card_eq_zero_of_empty h
        have:=has_card_to_card hX
        omega
      choose x hx using nonempty_def this
      have:=card_erase (n:=n+1) (by simp) hX ⟨x,hx⟩
      simp at this
      have ih:=ih (X\{x}) this
      have:=has_card_to_card this
      rw [this] at ih
      by_cases hxy:x∈Y
      . have:Y\{x}⊆X\{x}:=by
          rw [subset_def]
          intro y hy
          simp
          simp at hy
          refine ⟨hY y hy.1,hy.2⟩
        have ih:=ih (Y\{x}) this
        have:x∉Y\{x}:=by simp
        have:=card_insert ih.1 this
        rw [
          show (Y\{x})∪{x}=Y by
            ext y
            simp
            constructor
            . intro h
              rcases h with h|h
              . tauto
              simp [h,hxy]
            intro h
            by_cases y=x
            . right
              tauto
            left
            tauto
        ] at this
        refine ⟨this.1,?_⟩
        simp [this.2,ih.2]
      have:Y⊆X\{x}:=by
        rw [subset_def]
        intro y hy
        rw [mem_sdiff]
        refine ⟨hY y hy,?_⟩
        by_contra
        have:y=x:=by simp [mem_singleton] at this;exact this
        rw [this.symm] at hxy
        tauto
      have ih:=ih Y this
      tauto
  exact lem X.card X (has_card_card hX) Y hY

/-- Proposition 3.6.14 (c') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_ssubset {X Y:Set} (hX: X.finite) (hY: Y ⊂ X) :
    Y.card < X.card := by
  have:=card_subset (Y:=Y) hX (by
    rw [subset_def]
    rw [ssubset_def] at hY
    intro y hy
    exact hY.1 y hy
  )
  rw [lt_iff_le_and_ne]
  refine ⟨this.2,?_⟩
  by_contra h
  by_cases hx:X.card=0
  . have:=empty_iff_card_eq_zero.mpr ⟨hX,hx⟩
    simp [this,ssubset_def] at hY
    have:Y=∅:=by
      by_contra
      choose y hy using nonempty_def this
      have:=hY.1 y hy
      have:=nonempty_of_inhabited this
      tauto
    tauto
  have:∃x:X,x.val∉Y:=by
    by_contra
    simp at this
    have:X⊆Y:=by simp [subset_def];exact this
    rw [ssubset_def] at hY
    have:=subset_antisymm X Y this hY.1
    tauto
  choose x hx using this
  have:=card_insert this.1 hx
  rw [h] at this
  have h:(Y∪{x.val})⊆X:=by
    rw [subset_def]
    intro y hy
    simp at hy
    rcases hy with hy|hy
    . rw [ssubset_def] at hY
      exact hY.1 y hy
    simp [hy,x.property]
  have:=card_subset hX h
  omega

/-- Proposition 3.6.14 (d) / Exercise 3.6.4 -/
lemma SetTheory.Set.card_nonempty {n:ℕ} {X:Set} (h:X.has_card (n+1)):X≠∅:=by
  by_contra
  have:=card_eq_zero_of_empty this
  have h:=has_card_to_card h
  rw [this] at h
  tauto

lemma SetTheory.Set.sdiff_union_singleton {X:Set} (hx:x∈X):(X\{x})∪{x}=X:=by
  ext a
  simp
  constructor
  . intro h
    rcases h with h|h
    . tauto
    rw [h]
    tauto
  intro h
  by_cases a=x
  . right
    tauto
  tauto

theorem SetTheory.Set.card_image {X Y:Set} (hX: X.finite) (f: X → Y) :
    (image f X).finite ∧ (image f X).card ≤ X.card := by
  have:∀n:ℕ,∀X'⊆X,X'.has_card n→(image f X').finite∧(image f X').card≤X'.card:=by
    intro n
    induction n with
    | zero=>
      intro X' hsub h0
      have:=empty_iff_card_eq_zero.mpr ⟨(by use 0),has_card_to_card h0⟩
      simp [this]
      have:(image f ∅)=∅:=by
        ext a
        rw [mem_image]
        constructor
        . intro h
          choose x hx using h
          have:=nonempty_of_inhabited hx.1
          tauto
        intro h
        have:=nonempty_of_inhabited h
        tauto
      simp [this]
    | succ n ih=>
      intro X' hsub hn
      have:=card_nonempty hn
      choose x hx using nonempty_def this
      have:=has_card_to_card hn
      rw [this]
      have:=card_erase (n:=n+1) (X:=X') (by simp) hn ⟨x,hx⟩
      simp at this
      have ih:=ih (X'\{x}) (by
        simp [subset_def,mem_sdiff]
        intro a ha _
        exact hsub a ha
      ) this
      have:=has_card_to_card this
      rw [this] at ih
      by_cases hin:(f ⟨x,hsub x hx⟩).val∈(image f (X'\{x}))
      . have:image f X'=image f (X'\{x}):=by
          have h:=image_of_union f (X'\{x}) {x}
          have:=sdiff_union_singleton hx
          simp [this] at h
          rw [h]
          have:image f {x}⊆image f (X'\{x}):=by
            rw [subset_def]
            intro a ha
            rw [mem_image] at ha
            choose x' hx' using ha
            have:x'.val=x:=(mem_singleton x'.val x).mp hx'.1
            have:x'=⟨x,hsub x hx⟩:=by simp [←coe_inj,this]
            rw [this.symm,hx'.2,] at hin
            exact hin
          have:=subset_union this
          simp [union_comm,this]
        simp [this,ih]
        omega
      have h:=card_insert ih.1 hin
      have:{(f ⟨x,hsub x hx⟩).val}=image f {x}:=by
        ext a
        rw [mem_image]
        constructor
        . intro h
          simp at h
          use ⟨x,hsub x hx⟩
          simp [h]
        intro h
        choose x' hx' using h
        have:=(mem_singleton x'.val x).mp hx'.1
        have:x'=⟨x,hsub x hx⟩:=by simp [←coe_inj,this]
        rw [this] at hx'
        simp [mem_singleton,hx']
      rw [this] at h
      have h':=image_of_union f (X'\{x}) {x}
      have:=sdiff_union_singleton hx
      rw [this] at h'
      simp [h'.symm] at h
      refine ⟨h.1,?_⟩
      simp [h.2,ih.2]
  exact this X.card X (by simp) (has_card_card hX)

/-- Proposition 3.6.14 (d') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_image_inj {X Y:Set} (hX: X.finite) {f: X → Y}
  (hf: Function.Injective f) : (image f X).card = X.card := by
  choose n hn using hX
  have:=has_card_to_card hn
  rw [this]
  choose g hg using hn
  have inv:∀y:(image f X),∃x:X,f x=⟨y.val,by
    have:=y.property
    simp [image_eq_specify] at this
    choose h _ using this
    exact h
  ⟩:=by
    intro y
    have:=y.property
    rw [mem_image] at this
    choose x hx using this
    have hx:=hx.2
    use x
    simp [←coe_inj,hx]
    -- intro a ha h
    -- simp [hx.symm,coe_inj] at h
    -- have:=hf h
    -- simp [←coe_inj] at this
    -- exact this
  have:(image f X).has_card n:=by
    use fun y↦
      g (inv y).choose
    constructor
    . intro a b h
      simp only at h
      have h:=hg.injective h
      have h:=congrArg f h
      have ha:=(inv a).choose_spec
      have hb:=(inv b).choose_spec
      simp [ha,hb,coe_inj] at h
      exact h
    intro i
    simp only
    choose x hx using hg.surjective i
    have:(f x).val∈(image f X):=by
      rw [mem_image]
      use x
      simp [x.property]
    use ⟨(f x).val,this⟩
    rw [hx.symm]
    have:(inv ⟨(f x).val,this⟩).choose=x:=by
      have:=(inv ⟨(f x).val,this⟩).choose_spec
      simp only at this
      apply hf
      simp [this]
    simp [this]
  exact has_card_to_card this

lemma SetTheory.Set.card_prod_singleton {X:Set} {y:Object} (hX:X.finite):
    (X×ˢ({y}:Set)).has_card X.card:=by
  let f:X×ˢ({y}:Set)→X:=fun p↦
    ⟨(fst p).val,by
      have:=p.property
      rw [mem_cartesian] at this
      obtain ⟨x,y,h⟩:=this
      have:=pair_eq_fst_snd p
      rw [this] at h
      simp at h
      rw [h.1]
      exact x.property
    ⟩
  have:Function.Bijective f:=by
    constructor
    . intro a b h
      simp [f] at h
      have:a.val=b.val:=by
        simp [pair_eq_fst_snd,h]
        have:=a.property
        rw [mem_cartesian] at this
        obtain ⟨x,y',h⟩:=this
        have:=(mem_singleton y'.val y).mp y'.property
        simp [this] at h
        have:=pair_eq_fst_snd a
        simp [this] at h
        simp [h.2]
        have:=b.property
        rw [mem_cartesian] at this
        obtain ⟨x,y',h⟩:=this
        have:=(mem_singleton y'.val y).mp y'.property
        simp [this] at h
        have:=pair_eq_fst_snd b
        simp [this] at h
        simp [h.2]
      simp [←coe_inj,this]
    intro x
    use mk_cartesian x ⟨y,by simp⟩
    simp [f]
  have:=has_card_card hX
  choose g hg using this
  use g∘f
  exact Function.Bijective.comp hg this

/-- Proposition 3.6.14 (e) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_prod {X Y:Set} (hX: X.finite) (hY: Y.finite) :
    (X ×ˢ Y).finite ∧ (X ×ˢ Y).card = X.card * Y.card := by
  have:∀n:ℕ,∀Y:Set,Y.has_card n→(X×ˢY).finite∧(X×ˢY).card=X.card*n:=by
    intro n
    induction n with
    | zero=>
      intro Y hY
      have:=has_card_zero.mp hY
      simp [this]
      have:X×ˢ(∅:Set)=∅:=by
        ext p
        rw [
          mem_cartesian,
          show (p∈∅)=False by simp
        ]
        simp
      simp [this]
    | succ n ih=>
      intro Y hn
      have:=card_nonempty hn
      choose y hy using nonempty_def this
      have:=card_erase (n:=n+1) (by simp) hn ⟨y,hy⟩
      simp at this
      have ih:=ih (Y\{y}) this
      simp [prod_diff] at ih
      have h:=card_prod_singleton (y:=y) hX
      have h:=has_card_to_card h
      have:=card_union_disjoint (Y:=X×ˢ{y}) ih.1 (by use X.card) (by
        rw [disjoint_iff]
        ext a
        simp
      )
      rw [
        h,
        ih.2,
        show X×ˢY\X×ˢ({y}:Set)∪X×ˢ({y}:Set)=X×ˢY by
          have:=sdiff_union_singleton hy
          rw [←prod_diff,←prod_union,this]
      ] at this
      constructor
      . use X.card*n+X.card
        by_cases h:X=∅
        . simp [h]
          rw [
            show ∅×ˢY=∅ by
              ext a
              simp [mem_cartesian]
          ]
          simp [has_card_zero]
        have hnz:X.card≠0:=by
          by_contra
          have:=empty_iff_card_eq_zero.mpr ⟨hX,this⟩
          tauto
        have hnz:X.card*n+X.card≠0:=by omega
        exact card_to_has_card hnz this
      simp [mul_add_one,this]
  exact this Y.card Y (has_card_card hY)

noncomputable def SetTheory.Set.pow_fun_equiv {A B : Set} : ↑(A ^ B) ≃ (B → A) where
  toFun p:=
    ((powerset_axiom p.val).mp p.property).choose
  invFun f:=
    ⟨f,by
      rw [powerset_axiom]
      use f
    ⟩
  left_inv :=by
    intro p
    have:=((powerset_axiom p.val).mp p.property).choose_spec
    simp [this]
  right_inv :=by
    intro f
    simp

lemma SetTheory.Set.pow_fun_eq_iff {A B : Set} (x y : ↑(A ^ B)) : x = y ↔ pow_fun_equiv x = pow_fun_equiv y := by
  rw [←pow_fun_equiv.apply_eq_iff_eq]

/-- Proposition 3.6.14 (f) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_pow {X Y:Set} (hY: Y.finite) (hX: X.finite) :
    (Y ^ X).finite ∧ (Y ^ X).card = Y.card ^ X.card := by
  have:∀n:ℕ,∀X:Set,X.has_card n→(Y^X).finite∧(Y^X).card=Y.card^n:=by
    intro n
    induction n with
    | zero=>
      intro X hX
      have:=has_card_zero.mp hX
      simp [this]
      have:(Y^(∅:Set)).has_card 1:=by
        use fun p↦
          (⟨(0:ℕ),by rw [mem_Fin];simp⟩:Fin 1)
        constructor
        . intro a b h
          rw [←coe_inj]
          have:=a.property
          simp at this
          choose fa hfa using this
          rw [hfa.symm]
          have:=b.property
          simp at this
          choose fb hfb using this
          simp [hfb.symm]
          ext x
          have:=nonempty_of_inhabited x.property
          tauto
        intro y
        have:IsEmpty (∅:Set).toSubtype:=by
          by_contra
          have:∃x,x∈(∅:Set):=by simpa
          choose x hx using this
          have:=nonempty_of_inhabited hx
          tauto
        simp
        have:=y.property
        rw [mem_Fin] at this
        choose m hm using this
        simp at hm
        simp [hm]
      refine ⟨(by use 1),has_card_to_card this⟩
    | succ n ih=>
      intro X hn
      have:=card_nonempty hn
      choose x hx using nonempty_def this
      have:=card_erase (n:=n+1) (by simp) hn ⟨x,hx⟩
      simp at this
      have ih:=ih (X\{x}) this
      have h:=card_prod ih.1 hY
      simp [ih.2,←Nat.pow_add_one] at h
      have:(Y^X).has_card ((Y.card)^(n+1)):=by
        have:=has_card_card h.1
        rw [h.2] at this
        choose f hf using this
        let g:(Y^X:Set)→((Y^(X\{x}))×ˢY):=by
          intro p
          let f':(X\{x}:Set)→Y:=fun x'↦
            pow_fun_equiv p ⟨x'.val,by have:=x'.property;simp at this;tauto⟩
          have:=pow_fun_equiv.symm f'
          exact ⟨(⟨pow_fun_equiv.symm f',pow_fun_equiv p ⟨x,hx⟩⟩:OrderedPair),by
            rw [mem_cartesian]
            refine ⟨pow_fun_equiv.symm f',pow_fun_equiv p ⟨x,hx⟩,?_⟩
            simp
          ⟩
        have:Function.Bijective g:=by
          constructor
          . intro a b h
            simp [g] at h
            rw [pow_fun_eq_iff]
            ext c
            by_cases hc:c.val=x
            . have:c=⟨x,hx⟩:=by simp [←coe_inj,hc]
              simp [this,h.2]
            have hc:c.val∈X\{x}:=by simp [c.property,hc]
            have:=h.1
            simp [coe_inj] at this
            have:=congrFun this ⟨c.val,hc⟩
            simp [this]
          intro p
          have:=p.property
          rw [mem_cartesian] at this
          obtain ⟨f',y',hp⟩:=this
          classical
          let g':X→Y:=fun x'↦
            if hx':x'.val=x then y'
            else pow_fun_equiv f' ⟨x'.val,by
              simp [x'.property,hx']
            ⟩
          use pow_fun_equiv.symm g'
          simp [g,←coe_inj,hp]
          constructor
          . simp [coe_inj,pow_fun_eq_iff]
            ext x'
            simp [coe_inj,g']
            have:=x'.property
            simp at this
            simp [this.2]
          simp [g']
        have:=Function.Bijective.comp hf this
        use f∘g
      constructor
      . use Y.card^(n+1)
      exact has_card_to_card this
  exact this X.card X (has_card_card hX)

/-- Exercise 3.6.5. You might find {name}`SetTheory.Set.prod_commutator` useful. -/
theorem SetTheory.Set.prod_EqualCard_prod (A B:Set) :
    EqualCard (A ×ˢ B) (B ×ˢ A) := by
  have eq:=prod_commutator A B
  use fun pab↦
    eq pab
  constructor
  . intro x y h
    simp at h
    simp [h]
  intro y
  use eq.symm y
  simp

noncomputable abbrev SetTheory.Set.pow_fun_equiv' (A B : Set) : ↑(A ^ B) ≃ (B → A) :=
  pow_fun_equiv (A:=A) (B:=B)

/-- Exercise 3.6.6. You may find {name}`SetTheory.Set.curry_equiv` useful. -/
noncomputable def SetTheory.Set.pow_pow_equiv {A B C: Set} : ↑((A ^ B) ^ C) ≃ (C → B → A) where
  toFun p:=by
    have p:=pow_fun_equiv p
    exact fun c↦
      pow_fun_equiv (p c)
  invFun q:=by
    exact pow_fun_equiv.symm (fun c↦
      pow_fun_equiv.symm (q c))
  left_inv :=by
    intro p
    simp
  right_inv :=by
    intro f
    simp

noncomputable def SetTheory.Set.pow_prod_equiv {A B C: Set} : ((C ×ˢ B) → A) ≃ ((B ×ˢ C) → A) where
  toFun p:=by
    exact fun q↦
      p (prod_commutator B C q)
  invFun q:=by
    exact fun p↦
      q ((prod_commutator B C).symm p)
  left_inv :=by
    intro p
    simp
  right_inv :=by
    intro q
    simp

theorem SetTheory.Set.pow_pow_EqualCard_pow_prod (A B C:Set) :
    EqualCard ((A ^ B) ^ C) (A ^ (B ×ˢ C)) := by
  have h:EqualCard ((A ^ B) ^ C) (A ^ (C ×ˢ B)) := by
    use fun p↦
      pow_fun_equiv.symm (curry_equiv (X:=C) (Y:=B) (Z:=A) (pow_pow_equiv p))
    constructor
    . intro x y h
      simp only at h
      have h:=congrArg pow_fun_equiv h
      simp only [Equiv.apply_symm_apply] at h
      apply curry_equiv.injective at h
      apply pow_pow_equiv.injective at h
      exact h
    intro p
    use pow_pow_equiv.symm (curry_equiv.symm (pow_fun_equiv p))
    simp
  have:EqualCard (A^(C×ˢB)) (A^(B×ˢC)):=by
    use fun p↦
      pow_fun_equiv.symm (pow_prod_equiv (pow_fun_equiv p))
    constructor
    . intro x y h
      simp at h
      exact h
    intro q
    use pow_fun_equiv.symm (pow_prod_equiv.symm (pow_fun_equiv q))
    simp
  exact h.trans this

theorem SetTheory.Set.pow_pow_eq_pow_mul (a b c:ℕ): (a^b)^c = a^(b*c) := by
  have:=pow_pow_EqualCard_pow_prod (Fin a) (Fin b) (Fin c)
  rw [EqualCard] at this
  choose f hf using this
  have:=card_pow (Fin_finite a) (Fin_finite b)
  have hab:=this
  have:=card_pow (this.1) (Fin_finite c)
  simp [hab,Fin_card] at this
  have h:=has_card_card this.1
  simp [this.2] at h
  have:=card_prod (Fin_finite b) (Fin_finite c)
  have hbc:=this
  have:=card_pow (Fin_finite a) (this.1)
  simp [hbc,Fin_card] at this
  have h':=has_card_card this.1
  simp [this.2] at h'
  choose g hg using h'
  have:=(has_card_iff (((Fin a)^(Fin b))^(Fin c)) (a^(b*c))).mpr (by
    use (g∘f)
    exact Function.Bijective.comp hg hf
  )
  have:=card_uniq h this
  simp [this]

theorem SetTheory.Set.pow_prod_pow_EqualCard_pow_union (A B C:Set) (hd: Disjoint B C) :
    EqualCard ((A ^ B) ×ˢ (A ^ C)) (A ^ (B ∪ C)) := by
  let f:((A ^ B) ×ˢ (A ^ C)) → (A ^ (B ∪ C)).toSubtype:=by
    intro p
    have fb:=pow_fun_equiv (fst p)
    have fc:=pow_fun_equiv (snd p)
    let g:(B∪C).toSubtype→A:=by
      intro q
      by_cases hq:q.val∈B
      . exact fb ⟨q.val,hq⟩
      have:=q.property
      simp [hq] at this
      exact fc ⟨q.val,this⟩
    exact pow_fun_equiv.symm g
  use f
  constructor
  . intro x y h
    simp [f] at h
    rw [←coe_inj]
    have:=pair_eq_fst_snd x
    rw [this]
    have:=pair_eq_fst_snd y
    rw [this]
    simp [coe_inj]
    have:pow_fun_equiv (fst x)=pow_fun_equiv (fst y):=by
      funext q
      let q':(B∪C).toSubtype:=⟨q.val,by rw [mem_union];simp [q.property]⟩
      have:=congrFun h q'
      simp [q',q.property] at this
      exact this
    apply pow_fun_equiv.injective at this
    simp [this]
    have:pow_fun_equiv (snd x)=pow_fun_equiv (snd y):=by
      funext q
      have hq:q.val∉B:=by
        by_contra h
        have:q.val∈B∩C:=by
          simp [h,q.property]
        have:=nonempty_of_inhabited this
        rw [disjoint_iff] at hd
        tauto
      let q':(B∪C).toSubtype:=⟨q.val,by rw [mem_union];simp [q.property]⟩
      have:=congrFun h q'
      simp [q',hq] at this
      exact this
    apply pow_fun_equiv.injective at this
    simp [this]
  intro q
  let g:=pow_fun_equiv q
  let fb:B→A:=fun b↦
    g ⟨b.val,by simp [b.property]⟩
  let fc:C→A:=fun c↦
    g ⟨c.val,by simp [c.property]⟩
  let p:=(⟨pow_fun_equiv.symm fb,pow_fun_equiv.symm fc⟩:OrderedPair)
  let p':((A ^ B) ×ˢ (A ^ C)).toSubtype:=⟨p,by
    rw [mem_cartesian]
    simp [p]
  ⟩
  have hp:=pair_eq_fst_snd p'
  rw [
    show p'.val=p by rfl,
  ] at hp
  simp [p,coe_inj] at hp
  use p'
  simp [f,pow_fun_equiv.symm_apply_eq]
  ext x
  by_cases hx:x.val∈B
  . simp [hx]
    rw [coe_inj]
    simp [hp.1.symm,fb,g]
  simp [hx]
  rw [coe_inj]
  simp [hp.2.symm,fc,g]

theorem SetTheory.Set.pow_mul_pow_eq_pow_add (a b c:ℕ): (a^b) * a^c = a^(b+c) := by
  have hd:Disjoint (Fin b) (Fin (b + c) \ Fin b):=by
    rw [disjoint_iff]
    ext x
    simp only [mem_inter,mem_sdiff]
    constructor
    . intro h
      exfalso
      tauto
    intro h
    exfalso
    exact nonempty_of_inhabited h rfl
  have h:=pow_prod_pow_EqualCard_pow_union (Fin a) (Fin b) (Fin (b+c)\Fin b) hd
  have hbc:=union_compl (A:=Fin b) (X:=Fin (b+c)) (by
    rw [subset_def]
    intro x
    simp only [mem_Fin]
    intro h
    choose m hm using h
    use m
    refine ⟨?_,hm.2⟩
    have:b≤b+c:=by omega
    exact lt_of_lt_of_le hm.1 this
  )
  simp [hbc] at h
  rw [EqualCard] at h
  choose f hf using h
  have h:=card_pow (X:=Fin (b+c)) (Y:=Fin a) (Fin_finite a) (Fin_finite (b+c))
  simp [Fin_card] at h
  have:=has_card_card h.1
  rw [h.2] at this
  choose g hg using this
  have:=has_card_iff ((Fin a^Fin b)×ˢ(Fin a^(Fin (b+c)\Fin b))) (a^(b+c))
  have:=this.mpr (by
    use g∘f
    exact Function.Bijective.comp hg hf
  )
  have h:=has_card_to_card this
  have hsub:Fin (b+c)\Fin b ⊆Fin (b+c):=by
    rw [subset_def]
    intro x
    simp only [mem_sdiff]
    tauto
  have:=card_union_disjoint (X:=Fin b) (Y:=Fin (b+c)\Fin b) (Fin_finite b) ((card_subset (Fin_finite (b+c)) hsub).1) hd
  simp [hbc,Fin_card] at this
  have hac:=card_pow (Fin_finite a) (card_subset (Fin_finite (b+c)) hsub).1
  simp [this.symm,Fin_card] at hac
  have hab:=card_pow (Fin_finite a) (Fin_finite b)
  simp [Fin_card] at hab
  have h':=card_prod hab.1 hac.1
  simp [hab,hac,h] at h'
  exact h'.2.symm

/-- Exercise 3.6.7 -/
theorem SetTheory.Set.injection_iff_card_le {A B:Set} (hA: A.finite) (hB: B.finite) :
    (∃ f:A → B, Function.Injective f) ↔ A.card ≤ B.card :=by
  constructor
  . intro h
    choose f hf using h
    have:=card_image_inj hA hf
    rw [this.symm]
    have:image f A⊆B:=by
      rw [subset_def]
      intro y hy
      rw [mem_image] at hy
      choose x hx using hy
      rw [hx.2.symm]
      exact (f x).property
    exact (card_subset hB this).2
  intro h
  have:=has_card_card hA
  choose fa hfa using this
  have:=has_card_card hB
  choose fb hfb using this
  have:Fin A.card⊆Fin B.card:=by
    rw [subset_def]
    intro x
    simp only [mem_Fin]
    intro h
    choose m hm using h
    use m
    refine ⟨?_,hm.2⟩
    exact lt_of_lt_of_le hm.1 h
  let ifb:=Function.surjInv hfb.surjective
  use fun a↦
    ifb ⟨(fa a).val,this (fa a).val (fa a).property⟩
  intro x y h
  simp [ifb] at h
  have h:=congrArg fb h
  have:=Function.surjInv_eq hfb.surjective
  simp [this] at h
  rw [coe_inj] at h
  apply hfa.injective at h
  exact h

/-- Exercise 3.6.8 -/
theorem SetTheory.Set.surjection_from_injection {A B:Set} (hA: A ≠ ∅) (f: A → B)
  (hf: Function.Injective f) : ∃ g:B → A, Function.Surjective g := by
  choose a0 ha0 using nonempty_def hA
  have h:∀b∈image f A,∃a:A,(f a).val=b:=by
    intro b hb
    rw [mem_image] at hb
    choose a ha using hb
    use a
    simp [ha]
  let g:B→A:=by
    intro b
    by_cases hb:b.val∈image f A
    . exact (h b hb).choose
    exact ⟨a0,ha0⟩
  use g
  intro a
  use f a
  have:(f a).val∈image f A:=by
    rw [mem_image]
    use a
    simp [a.property]
  simp [g,this]
  have:=(h (f a).val this).choose_spec
  rw [coe_inj] at this
  apply hf at this
  exact this

/-- Exercise 3.6.9 -/
theorem SetTheory.Set.card_union_add_card_inter {A B:Set} (hA: A.finite) (hB: B.finite) :
    A.card + B.card = (A ∪ B).card + (A ∩ B).card := by
  have:=card_union_disjoint (X:=A\B) (Y:=A∩B) (by
    exact (card_subset (X:=A) (Y:=A\B) hA (by
      rw [subset_def]
      simp
      tauto
    )).1
  ) (by
    exact (card_subset (X:=A) (Y:=A∩B) hA (by
      rw [subset_def]
      simp
      tauto
    )).1
  ) (by
    rw [disjoint_iff]
    ext x
    simp
    tauto
  )
  rw [
    show A\B∪A∩B=A by
      ext x
      simp
      tauto
  ] at this
  rw [
    this,
    Nat.add_assoc,
    Nat.add_comm (A∩B).card B.card,
    ←Nat.add_assoc,
  ]
  simp
  symm
  have:=card_union_disjoint (X:=A\B) (Y:=B) (by
    exact (card_subset (X:=A) (Y:=A\B) hA (by
      rw [subset_def]
      simp
      tauto
    )).1
  ) hB (by
    rw [disjoint_iff]
    ext x
    simp
  )
  rw [
    show A\B∪B=A∪B by
      ext x
      simp
      tauto
  ] at this
  exact this

/-- Exercise 3.6.10 -/
theorem SetTheory.Set.pigeonhole_principle {n:ℕ} {A: Fin n → Set}
  (hA: ∀ i, (A i).finite) (hAcard: (iUnion _ A).card > n) : ∃ i, (A i).card ≥ 2 := by
  by_contra h
  simp only [not_exists,not_le] at h
  have:∀n:ℕ,∀A:Fin n→Set,(∀i:Fin n,(A i).finite∧(A i).card<2)→
    ((Fin n).iUnion A).finite∧((Fin n).iUnion A).card≤n:=by
    intro n
    induction n with
    | zero=>
      intro A hA
      have:(Fin 0).iUnion A=∅:=by
        ext x
        rw [mem_iUnion]
        simp
      rw [this]
      simp
    | succ n ih=>
      intro A hA
      have hi:∀i:Fin n,i.val∈Fin (n+1):=by
        intro i
        rw [mem_Fin]
        have:=i.property
        rw [mem_Fin] at this
        simp at this
        simp
        omega
      let B:Fin n→Set:=fun i↦
        A ⟨i.val,hi i⟩
      have ih:=ih B (by
        intro i
        simp [B]
        exact hA ⟨i.val,hi i⟩
      )
      let N:Fin (n+1):=⟨n,by rw [mem_Fin];simp⟩
      have:(Fin (n+1)).iUnion A=(Fin n).iUnion B∪A N:=by
        ext a
        rw [mem_iUnion,mem_union,mem_iUnion]
        constructor
        . intro h
          choose i hi using h
          by_cases h:(i:ℕ)=n
          . right
            have:i=N:=by
              rw [←coe_inj]
              simp [N,h]
            rw [this] at hi
            exact hi
          left
          use ⟨i.val,by
            rw [mem_Fin]
            use i
            simp
            have:=i.property
            rw [mem_Fin] at this
            simp at this
            exact lt_iff_le_and_ne.mpr ⟨this,h⟩
          ⟩
        intro h
        rcases h with h|h
        . choose i hi using h
          simp [B] at hi
          use ⟨i.val,by
            rw [mem_Fin]
            have:=i.property
            rw [mem_Fin] at this
            simp at this
            simp [this.le]
          ⟩
        use ⟨n,by rw [mem_Fin];simp⟩
      rw [this]
      have:=card_union ih.1 (hA N).1
      refine ⟨this.1,?_⟩
      have:=this.2
      have hn:=(hA N).2
      omega
  have:=this n A (by
    intro i
    exact ⟨hA i,h i⟩
  )
  omega

/-- Exercise 3.6.11 -/
theorem SetTheory.Set.two_to_two_iff {X Y:Set} (f: X → Y): Function.Injective f ↔
    ∀ S ⊆ X, S.card = 2 → (image f S).card = 2 := by
  constructor
  . intro hf S hsub hS
    have hS:=card_to_has_card (n:=2) (by simp) hS
    choose g hg using hS
    have:(image f S).has_card 2:=by
      have hy:∀y:(image f S),∃x:X,x.val∈S∧(f x).val=y.val:=by
        intro y
        have:=y.property
        rw [mem_image] at this
        exact this
      use fun y↦
        g ⟨(hy y).choose,(hy y).choose_spec.1⟩
      constructor
      . intro a b h
        simp only at h
        apply hg.injective at h
        simp [coe_inj] at h
        have h:=congrArg f h
        rw [←coe_inj] at h
        have:=(hy a).choose_spec
        have:=this.2
        rw [this] at h
        have:=(hy b).choose_spec
        have:=this.2
        rw [this,coe_inj] at h
        exact h
      intro i
      let eqg:=Equiv.ofBijective g hg
      let x:=eqg.symm i
      let y:(image f S):=⟨(f ⟨x.val,hsub x.val x.property⟩),by
        rw [mem_image]
        use ⟨x.val,hsub x.val x.property⟩
        simp [x.property]
      ⟩
      use y
      simp only
      have:=(hy y).choose_spec
      have:=this.2
      rw [coe_inj] at this
      apply hf at this
      rw [←coe_inj] at this
      simp at this
      dsimp [x] at this
      have:⟨(hy y).choose.val,(hy y).choose_spec.1⟩=eqg.symm i:=by
        rw [←coe_inj]
        simp [this]
      have:=congrArg g this
      rw [this]
      dsimp [eqg]
      exact Equiv.ofBijective_apply_symm_apply g hg i
    exact has_card_to_card this
  intro h a b hf
  by_contra
  let S:Set:={a.val,b.val}
  have h:=h S (by
    dsimp [S]
    rw [subset_def]
    intro x
    simp
    intro hx
    rcases hx with hx|hx
    . rw [hx]
      exact a.property
    rw [hx]
    exact b.property
  ) (by
    have ha:=card_insert (empty_finite) (x:=a.val) (not_mem_empty a.val)
    simp at ha
    have:=card_insert (ha.1) (x:=b.val) (by
      by_contra
      simp at this
      rw [coe_inj] at this
      tauto
    )
    rw [
      ha.2,
      show ({a.val}:Set)∪{b.val}={a.val,b.val} by
        ext x
        simp
    ] at this
    simp at this
    exact this.2
  )
  have:image f S={(f a).val}:=by
    ext x
    dsimp [S]
    rw [mem_image]
    simp [hf,a.property,b.property]
    tauto
  rw [this] at h
  have:=card_insert (empty_finite) (x:=(f a).val) (not_mem_empty (f a).val)
  simp at this
  omega

/-- Exercise 3.6.12 -/
def SetTheory.Set.Permutations (n: ℕ): Set := (Fin n ^ Fin n).specify (fun F ↦
    Function.Bijective (pow_fun_equiv F))

/-- Exercise 3.6.12 (i), first part -/
theorem SetTheory.Set.Permutations_finite (n: ℕ): (Permutations n).finite := by
  have h:=card_pow (Fin_finite n) (Fin_finite n)
  exact (card_subset h.1 (Y:=Permutations n) (by
    dsimp [Permutations]
    exact specify_subset _
  )).1

/- To continue Exercise 3.6.12 (i), we'll first develop some theory about `Permutations` and `Fin`. -/

noncomputable def SetTheory.Set.Permutations_toFun {n: ℕ} (p: Permutations n) : (Fin n) → (Fin n) := by
  have := p.property
  simp only [Permutations, specification_axiom'', powerset_axiom] at this
  exact this.choose.choose

theorem SetTheory.Set.Permutations_bijective {n: ℕ} (p: Permutations n) :
    Function.Bijective (Permutations_toFun p) := by
  have:=p.property
  simp only [Permutations, specification_axiom'', powerset_axiom] at this
  have h:=this.choose_spec
  have hp:p.val∈(Fin n^Fin n):=by
    simp only [powerset_axiom]
    use this.choose.choose
    exact this.choose.choose_spec
  have:pow_fun_equiv ⟨p.val,hp⟩=this.choose.choose:=by
    have h:=this.choose.choose_spec
    have:(⟨p.val,hp⟩:(Fin n^Fin n).toSubtype)=(⟨this.choose.choose,by
      rw [powerset_axiom]
      use this.choose.choose
    ⟩:(Fin n^Fin n).toSubtype):=by
      rw [←coe_inj]
      simp [h]
    rw [this]
    simp [pow_fun_equiv]
  rw [this] at h
  simp only [Permutations_toFun]
  exact h

theorem SetTheory.Set.Permutations_inj {n: ℕ} (p1 p2: Permutations n) :
    Permutations_toFun p1 = Permutations_toFun p2 ↔ p1 = p2 := by
  constructor
  . intro h
    simp only [Permutations_toFun] at h
    have:=p1.property
    simp only [Permutations, specification_axiom'', powerset_axiom] at this
    have hp:p1.val∈(Fin n^Fin n):=by
      simp only [powerset_axiom]
      use this.choose.choose
      exact this.choose.choose_spec
    have:pow_fun_equiv ⟨p1.val,hp⟩=this.choose.choose:=by
      have h:=this.choose.choose_spec
      have:(⟨p1.val,hp⟩:(Fin n^Fin n).toSubtype)=(⟨this.choose.choose,by
        rw [powerset_axiom]
        use this.choose.choose
      ⟩:(Fin n^Fin n).toSubtype):=by
        rw [←coe_inj]
        simp [h]
      rw [this]
      simp [pow_fun_equiv]
    rw [this.symm] at h
    have:=p2.property
    simp only [Permutations, specification_axiom'', powerset_axiom] at this
    have hp:p2.val∈(Fin n^Fin n):=by
      simp only [powerset_axiom]
      use this.choose.choose
      exact this.choose.choose_spec
    have:pow_fun_equiv ⟨p2.val,hp⟩=this.choose.choose:=by
      have h:=this.choose.choose_spec
      have:(⟨p2.val,hp⟩:(Fin n^Fin n).toSubtype)=(⟨this.choose.choose,by
        rw [powerset_axiom]
        use this.choose.choose
      ⟩:(Fin n^Fin n).toSubtype):=by
        rw [←coe_inj]
        simp [h]
      rw [this]
      simp [pow_fun_equiv]
    rw [this.symm] at h
    apply pow_fun_equiv.injective at h
    rw [←coe_inj] at h
    simp at h
    rw [coe_inj] at h
    exact h
  intro h
  rw [h]

/-- This connects our concept of a permutation with Mathlib's {name}`Equiv` between {lean}`Fin n` and {lean}`Fin n`. -/
noncomputable def SetTheory.Set.perm_equiv_equiv {n : ℕ} : Permutations n ≃ (Fin n ≃ Fin n) := {
  toFun := fun p => Equiv.ofBijective (Permutations_toFun p) (Permutations_bijective p)
  invFun :=by
    intro eq
    let f:Fin n→Fin n:=fun i↦eq i
    have hf:(f:Object)∈Permutations n:=by
      simp only [Permutations,specification_axiom'',powerset_axiom]
      use (by use f)
      simp [pow_fun_equiv,f]
      constructor
      . intro i j h
        simp at h
        simp [h]
      intro j
      use eq.symm j
      simp
    exact ⟨f,hf⟩
  left_inv :=by
    intro p
    simp
    rw [←coe_inj]
    simp
    simp only [Permutations_toFun]
    have:=p.property
    simp only [Permutations,specification_axiom'',powerset_axiom] at this
    have h:=this.choose_spec
    have hp:p.val∈(Fin n^Fin n):=by
      simp only [powerset_axiom]
      use this.choose.choose
      exact this.choose.choose_spec
    have:pow_fun_equiv ⟨p.val,hp⟩=this.choose.choose:=by
      have h:=this.choose.choose_spec
      have:(⟨p.val,hp⟩:(Fin n^Fin n).toSubtype)=(⟨this.choose.choose,by
        rw [powerset_axiom]
        use this.choose.choose
      ⟩:(Fin n^Fin n).toSubtype):=by
        rw [←coe_inj]
        simp [h]
      rw [this]
      simp [pow_fun_equiv]
    rw [this.symm]
    have:(fun i↦pow_fun_equiv ⟨p.val,hp⟩ i)=pow_fun_equiv ⟨p.val,hp⟩:=by
      ext i
      rfl
    rw [this]
    simp [pow_fun_equiv]
    have:=(powerset_axiom p.val).mp hp
    change this.choose=p.val
    exact this.choose_spec
  right_inv :=by
    intro q
    simp [Permutations_toFun]
    ext i
    simp
}

/- Exercise 3.6.12 involves a lot of moving between `Fin n` and `Fin (n + 1)` so let's add some conveniences. -/

/-- Any {lean}`Fin n` can be cast to {lean}`Fin (n + 1)`. Compare to Mathlib {name}`Fin.castSucc`. -/
def SetTheory.Set.Fin.castSucc {n} (x : Fin n) : Fin (n + 1) :=
  Fin_embed _ _ (by omega) x

@[simp]
lemma SetTheory.Set.Fin.castSucc_inj {n} {x y : Fin n} : castSucc x = castSucc y ↔ x = y := by
  constructor
  . intro h
    simp [castSucc] at h
    have:(⟨x.val,x.property⟩:Fin n)=⟨y.val,y.property⟩:=by
      simp [h]
    have hx:x=⟨x.val,x.property⟩:=by rfl
    rw [hx]
    have hy:y=⟨y.val,y.property⟩:=by rfl
    rw [hy]
    exact this
  intro h
  rw [h]

@[simp]
theorem SetTheory.Set.Fin.castSucc_ne {n} (x : Fin n) : castSucc x ≠ n := by
  by_contra h
  simp [castSucc] at h
  have:=x.property
  rw [mem_Fin] at this
  simp at this
  omega

/-- Any {lean}`Fin (n + 1)` except {lean}`n` can be cast to {lean}`Fin n`. Compare to Mathlib {name}`Fin.castPred`. -/
noncomputable def SetTheory.Set.Fin.castPred {n} (x : Fin (n + 1)) (h : (x : ℕ) ≠ n) : Fin n :=
  Fin_mk _ (x : ℕ) (by have := Fin.toNat_lt x; omega)

@[simp]
theorem SetTheory.Set.Fin.castSucc_castPred {n} (x : Fin (n + 1)) (h : (x : ℕ) ≠ n) :
    castSucc (castPred x h) = x := by
  simp [castSucc,castPred]

@[simp]
theorem SetTheory.Set.Fin.castPred_castSucc {n} (x : Fin n) (h : ((castSucc x : Fin (n + 1)) : ℕ) ≠ n) :
    castPred (castSucc x) h = x := by
  simp [castPred,castSucc]

/-- Any natural {lean}`n` can be cast to {lean}`Fin (n + 1)`. Compare to Mathlib {name}`Fin.last`. -/
def SetTheory.Set.Fin.last (n : ℕ) : Fin (n + 1) := Fin_mk _ n (by omega)

/-- Now is a good time to prove this result, which will be useful for completing Exercise 3.6.12 (i). -/
theorem SetTheory.Set.card_iUnion_card_disjoint {n m: ℕ} {S : Fin n → Set}
    (hSc : ∀ i, (S i).has_card m)
    (hSd : Pairwise fun i j => Disjoint (S i) (S j)) :
    ((Fin n).iUnion S).finite ∧ ((Fin n).iUnion S).card = n * m := by
  have:∀i:ℕ,∀S:Fin i→Set,
    (hSc : ∀ j:Fin i, (S j).has_card m)→
    (hSd : Pairwise fun i j => Disjoint (S i) (S j))→
    ((Fin i).iUnion S).finite ∧ ((Fin i).iUnion S).card = i * m := by
    intro i
    induction i with
    | zero=>
      rw [empty_Fin_0]
      intro S hSc hSd
      have:=iUnion_of_empty S
      simp [this]
    | succ i ih=>
      intro S hSc hSd
      let S':Fin i→Set:=fun j↦
        S (Fin.castSucc j)
      let hS'c:∀ j:Fin i, (S' j).has_card m:=by
        intro j
        simp [S']
        exact hSc (Fin.castSucc j)
      let hS'd:Pairwise fun j k => Disjoint (S' j) (S' k):=by
        intro j k hjk
        have:Fin.castSucc j≠Fin.castSucc k:=by
          by_contra
          simp at this
          have:j=k:=by simp [this]
          tauto
        exact hSd this
      have ih:=ih S' hS'c hS'd
      let I:Fin (i+1):=⟨i,by rw [mem_Fin];simp⟩
      have:(Fin (i+1)).iUnion S=((Fin i).iUnion S')∪S I:=by
        ext x
        simp only [mem_union,mem_iUnion]
        constructor
        . intro h
          choose J hJ using h
          by_cases hj:J=I
          . right
            rw [hj] at hJ
            exact hJ
          have hj:J.val∈Fin i:=by
            rw [mem_Fin]
            simp
            by_contra
            rw [not_lt_iff_eq_or_lt] at this
            rcases this with h|h
            . have:J=I:=by
                simp [I,h]
              tauto
            have:=J.property
            rw [mem_Fin] at this
            simp at this
            omega
          left
          use ⟨J.val,hj⟩
          simp [S',Fin.castSucc]
          exact hJ
        intro h
        rcases h with h|h
        . choose J hJ using h
          use Fin.castSucc J
        use I
      simp [this]
      have hd:Disjoint ((Fin i).iUnion S') (S I):=by
        rw [disjoint_iff]
        ext x
        simp
        simp only [mem_iUnion]
        intro h
        choose J hJ using h
        simp [S'] at hJ
        by_contra
        have:x∈S (Fin.castSucc J)∩S I:=by
          simp [this,hJ]
        have:=nonempty_of_inhabited this
        have:Fin.castSucc J≠I:=by
          by_contra h
          simp [Fin.castSucc] at h
          have:=J.property
          rw [mem_Fin] at this
          simp at this
          omega
        have:=hSd this
        simp at this
        rw [disjoint_iff] at this
        tauto
      have:=card_union (Y:=S I) ih.1 (by use m;exact hSc I)
      refine ⟨this.1,?_⟩
      have:=card_union_disjoint (Y:=S I) ih.1 (by
        use m
        exact hSc I
      ) hd
      rw [this,ih.2]
      have:=has_card_to_card (hSc I)
      rw [this]
      linarith
  exact this n S hSc hSd

/- Finally, we'll set up a way to shrink `Fin (n + 1)` into `Fin n` (or expand the latter) by making a hole. -/

/--
  If some {lean}`x : Fin (n+1)` is never equal to {name}`i`, we can shrink it into {lean}`Fin n` by shifting all {lean}`(x : ℕ) > i` down by one.
  Compare to Mathlib {name}`Fin.predAbove`.
-/
noncomputable def SetTheory.Set.Fin.predAbove {n} (i : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if hx : (x:ℕ) < i then
    Fin_mk _ (x:ℕ) (by
      have:=i.property
      rw [mem_Fin] at this
      simp at this
      exact lt_of_lt_of_le hx this
    )
  else
    Fin_mk _ ((x:ℕ) - 1) (by
      have:=x.property
      rw [mem_Fin] at this
      simp at this
      by_cases h0:(x:ℕ)=0
      . rw [not_lt_iff_eq_or_lt] at hx
        have:(x:ℕ)≠(i:ℕ):=by
          by_contra
          rw [←coe_inj] at this
          tauto
        simp [this] at hx
        simp [h0] at hx
      omega
    )

/--
  We can expand {lean}`x : Fin n` into {lean}`Fin (n + 1)` by shifting all {lean}`(x : ℕ) ≥ i` up by one.
  The output is never {name}`i`, so it forms an inverse to the shrinking done by {name}`predAbove`.
  Compare to Mathlib {name}`Fin.succAbove`.
-/
noncomputable def SetTheory.Set.Fin.succAbove {n} (i : Fin (n + 1)) (x : Fin n) : Fin (n + 1) :=
  if (x:ℕ) < i then
    Fin_embed _ _ (by
      omega
    ) x
  else
    Fin_mk _ ((x:ℕ) + 1) (by
      have:=x.property
      rw [mem_Fin] at this
      simp at this
      simp [this]
    )

@[simp]
theorem SetTheory.Set.Fin.succAbove_ne {n} (i : Fin (n + 1)) (x : Fin n) : succAbove i x ≠ i := by
  intro h
  simp [succAbove] at h
  by_cases hx:(x:ℕ)<(i:ℕ)
  . simp [hx] at h
    omega
  simp [hx] at h
  omega

@[simp]
theorem SetTheory.Set.Fin.succAbove_predAbove {n} (i : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ i) :
    (succAbove i) (predAbove i x h) = x := by
  by_cases hx:(x:ℕ)<(i:ℕ)
  . simp [predAbove,hx,succAbove]
  simp [predAbove,hx,succAbove]
  rw [not_lt_iff_eq_or_lt] at hx
  have:(x:ℕ)≠(i:ℕ):=by
    intro h
    rw [←coe_inj] at h
    tauto
  simp [this] at hx
  have:¬((x:ℕ)-1<(i:ℕ)):=by
    intro h
    omega
  simp [this]
  have:(x:ℕ)≠0:=by
    intro h
    simp [h] at hx
  omega

@[simp]
theorem SetTheory.Set.Fin.predAbove_succAbove {n} (i : Fin (n + 1)) (x : Fin n) :
    (predAbove i) (succAbove i x) (succAbove_ne i x) = x := by
  by_cases hx:(x:ℕ)<(i:ℕ)
  . simp [predAbove,hx,succAbove]
  simp [predAbove,hx,succAbove]
  have hx:=Nat.ge_of_not_lt hx
  have:¬((x:ℕ)+1<(i:ℕ)):=by omega
  simp [this]

/-- Exercise 3.6.12 (i), second part -/
theorem SetTheory.Set.Permutations_ih (n: ℕ):
    (Permutations (n + 1)).card = (n + 1) * (Permutations n).card := by
  let S i := (Permutations (n + 1)).specify (fun p ↦ perm_equiv_equiv p (Fin.last n) = i)

  have hSe : ∀ i, S i ≈ Permutations n := by
    intro i
    let f:S i→Permutations n:=by
      intro p
      have h:=p.property
      simp only [S,specification_axiom''] at h
      choose hp h using h
      let fp:=perm_equiv_equiv ⟨p.val,hp⟩
      have hne:∀j:Fin n,fp (Fin.castSucc j)≠i:=by
        intro j hi
        simp only [fp] at hi
        have h:=h.trans hi.symm
        apply (perm_equiv_equiv ⟨p.val,hp⟩).injective at h
        symm at h
        simp [Fin.last,Fin.castSucc] at h
        have:=j.property
        rw [mem_Fin] at this
        simp at this
        rw [lt_iff_le_and_ne] at this
        tauto
      let eq:Fin n≃Fin n:={
        toFun:=by
          intro j
          exact ⟨Fin.predAbove i (fp (Fin.castSucc j)) (hne j),by
            exact (Fin.predAbove i (fp (Fin.castSucc j)) (hne j)).property
          ⟩
        invFun:=by
          intro j
          exact ⟨fp.symm (Fin.succAbove i j),by
            rw [mem_Fin]
            simp
            have:=(fp.symm (Fin.succAbove i j)).property
            rw [mem_Fin] at this
            simp at this
            rw [le_iff_eq_or_lt] at this
            rcases this with heq|hlt
            . have:fp.symm (Fin.succAbove i j)=Fin.last n:=by
                simp [Fin.last,heq]
              have:=congrArg fp this
              simp [fp] at this
              rw [←Fin.coe_inj,h] at this
              exfalso
              exact Fin.succAbove_ne i j this
            exact hlt
          ⟩
        left_inv:=by
          intro j
          simp [Fin.castSucc]
        right_inv:=by
          intro j
          simp [Fin.castSucc]
      }
      exact perm_equiv_equiv.symm eq

    let g:Permutations n→S i:=by
      intro p
      let fp:=perm_equiv_equiv p
      let eq:Fin (n+1)≃Fin (n+1):={
        toFun:=by
          intro j
          by_cases hj:(j:ℕ)<n
          . exact Fin.succAbove i (fp ⟨j.val,by rw [mem_Fin];simp [hj]⟩)
          exact i
        invFun:=by
          intro j
          by_cases hj:j=i
          . exact Fin.last n
          exact Fin.castSucc (fp.symm (Fin.predAbove i j hj))
        left_inv:=by
          intro j
          simp
          by_cases hj:(j:ℕ)=n
          . simp [hj,Fin.last]
          have hj:¬((j:ℕ)≥n):=by
            have:=j.property
            rw [mem_Fin] at this
            simp at this
            omega
          simp [hj]
          have hj:=lt_of_not_ge hj
          simp [hj,Fin.castSucc]
        right_inv:=by
          intro j
          simp
          by_cases hj:j=i
          . simp [hj,Fin.last]
          rw [Fin.coe_inj] at hj
          simp [hj,Fin.castSucc]
          rw [←Fin.coe_inj] at hj
          have:=(fp.symm (Fin.predAbove i j hj)).property
          rw [mem_Fin] at this
          simp at this
          simp [this]
      }
      exact ⟨perm_equiv_equiv.symm eq,by
        simp [S,specification_axiom'']
        refine ⟨(perm_equiv_equiv.symm eq).property,?_⟩
        simp [eq,Fin.last]
      ⟩

    -- Hint: you might find `perm_equiv_equiv`, `Fin.succAbove`, and `Fin.predAbove` useful.
    have equiv : S i ≃ Permutations n :=by
      refine {
        toFun:=f
        invFun:=g
        left_inv:=by
          intro p
          simp [g]
          apply Subtype.ext
          simp
          have:=p.property
          simp only [S,specification_axiom''] at this
          choose hp hi using this
          rw [
            show p.val=perm_equiv_equiv.symm (perm_equiv_equiv ⟨p.val,hp⟩) by simp,
            coe_inj
          ]
          apply perm_equiv_equiv.injective
          simp
          ext j
          by_cases hj:(j:ℕ)<n
          . simp [hj,f,Fin.castSucc]
          simp [hj]
          have:Fin.last n=j:=by
            simp [Fin.last]
            have:=j.property
            rw [mem_Fin] at this
            simp at this
            omega
          rw [this.symm,hi]
        right_inv:=by
          intro p
          simp [f]
          apply perm_equiv_equiv.injective
          simp
          ext j
          have:=j.property
          rw [mem_Fin] at this
          simp at this
          simp [g,Fin.castSucc,this]
      }
    use equiv, equiv.injective, equiv.surjective

  -- Hint: you might find `card_iUnion_card_disjoint` and `Permutations_finite` useful.
  have hn:=has_card_card (Permutations_finite n)
  have h:=card_iUnion_card_disjoint (n:=n+1) (m:=(Permutations n).card) (S:=S) (by
    intro i
    have:=hSe i
    exact (EquivCard_to_has_card_eq this).mpr hn
  ) (by
    intro i j hij
    rw [disjoint_iff]
    ext x
    simp only [mem_inter,S,specification_axiom'',(not_mem_empty x)]
    constructor
    . intro h
      obtain ⟨⟨_,hi⟩,⟨_,hj⟩⟩:=h
      have:=hi.symm.trans hj
      exact hij this
    intro h
    exfalso
    exact h
  )
  have:Permutations (n+1)=(Fin (n+1)).iUnion S:=by
    ext s
    simp only [mem_iUnion,Permutations,specification_axiom'',powerset_axiom]
    constructor
    . intro h
      let f:=h.choose.choose
      have hf:=h.choose.choose_spec
      change (f:Object)=s at hf
      use f (Fin.last n)
      simp [S]
      have hs:s∈Permutations (n+1):=by
        simp only [Permutations,specification_axiom'',powerset_axiom]
        use (by use f)
        exact h.choose_spec
      use hs
      simp [perm_equiv_equiv,Permutations_toFun]
    intro h
    choose i hi using h
    simp [S,specification_axiom'',Permutations,powerset_axiom] at hi
    use hi.choose.choose
    exact hi.choose.choose_spec
  rw [this,h.2]

/-- Exercise 3.6.12 (ii) -/
theorem SetTheory.Set.Permutations_card (n: ℕ):
    (Permutations n).card = n.factorial := by
  induction n with
  | zero=>
    simp
    have:(Permutations 0).has_card 1:=by
      use fun _↦Fin_mk 1 0 (by simp)
      constructor
      . intro x y h
        rw [←coe_inj]
        have:=x.property
        simp only [Permutations,specification_axiom'',powerset_axiom] at this
        have:=this.choose
        choose fx hfx using this
        rw [hfx.symm]
        have:=y.property
        simp only [Permutations,specification_axiom'',powerset_axiom] at this
        have:=this.choose
        choose fy hfy using this
        rw [hfy.symm]
        simp
        ext a
        have:=a.property
        rw [mem_Fin] at this
        simp at this
      intro y
      let f:Fin 0→Fin 0:=by
        intro x
        have:=x.property
        rw [mem_Fin] at this
        simp at this
      use ⟨f,by
        simp [Permutations,specification_axiom'',pow_fun_equiv]
        constructor
        . intro a b h
          have:=a.property
          rw [mem_Fin] at this
          simp at this
        intro a
        have:=a.property
        rw [mem_Fin] at this
        simp at this
      ⟩
      simp
      have:=y.property
      rw [mem_Fin] at this
      simp at this
      rw [this]
    exact has_card_to_card this
  | succ n ih=>
    rw [Permutations_ih,ih]
    rfl

/-- Connections with Mathlib's {name}`Finite` -/
theorem SetTheory.Set.finite_iff_finite {X:Set} : X.finite ↔ Finite X := by
  rw [finite_iff_exists_equiv_fin, finite]
  constructor
  · rintro ⟨n, hn⟩
    use n
    obtain ⟨f, hf⟩ := hn
    have eq := (Equiv.ofBijective f hf).trans (Fin.Fin_equiv_Fin n)
    exact ⟨eq⟩
  rintro ⟨n, hn⟩
  use n
  have eq := hn.some.trans (Fin.Fin_equiv_Fin n).symm
  exact ⟨eq, eq.bijective⟩

/-- Connections with Mathlib's {name}`Set.Finite` -/
theorem SetTheory.Set.finite_iff_set_finite {X:Set} :
    X.finite ↔ (X :_root_.Set Object).Finite := by
  rw [finite_iff_finite]
  rfl

/-- Connections with Mathlib's {name}`Nat.card` -/
theorem SetTheory.Set.card_eq_nat_card {X:Set} : X.card = Nat.card X := by
  by_cases hf : X.finite
  · by_cases hz : X.card = 0
    · rw [hz]; symm
      have : X = ∅ := empty_of_card_eq_zero hf hz
      rw [this, Nat.card_eq_zero, isEmpty_iff]
      aesop
    symm
    have hc := has_card_card hf
    obtain ⟨f, hf⟩ := hc
    apply Nat.card_eq_of_equiv_fin
    exact (Equiv.ofBijective f hf).trans (Fin.Fin_equiv_Fin X.card)
  simp only [card, hf, ↓reduceDIte]; symm
  rw [Nat.card_eq_zero, ←not_finite_iff_infinite]
  right
  rwa [finite_iff_set_finite] at hf

/-- Connections with Mathlib's {name}`Set.ncard` -/
theorem SetTheory.Set.card_eq_ncard {X:Set} : X.card = (X: _root_.Set Object).ncard := by
  rw [card_eq_nat_card]
  rfl

end Chapter3
