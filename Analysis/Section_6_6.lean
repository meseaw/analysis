import Mathlib.Tactic
import Analysis.Section_6_5

/-!
# Analysis I, Section 6.6: Subsequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of a subsequence.
-/

namespace Chapter6

/-- Definition 6.6.1 -/
abbrev Sequence.subseq (a b: ℕ → ℝ) : Prop := ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, b n = a (f n)

/-- Example 6.6.2 -/
example (a:ℕ → ℝ) : Sequence.subseq a (fun n ↦ a (2 * n)) := by
  use fun n↦2*n
  simp
  intro a b hab
  simp [hab]

lemma injective_of_strictMono {f: ℕ → ℕ} (hf: StrictMono f) : Function.Injective f := by
  intro a b hab
  rcases lt_trichotomy a b with h|h|h
  . have:=hf h
    linarith
  . exact h
  have:=hf h
  linarith

example :
    Sequence.subseq (fun n ↦ if Even n then 1 + (10:ℝ)^(-(n/2:ℤ)-1) else (10:ℝ)^(-(n/2:ℤ)-1))
    (fun n ↦ 1 + (10:ℝ)^(-(n:ℤ)-1)) := by
  use fun n↦2*n
  simp
  intro a b hab
  simp [hab]

example :
    Sequence.subseq (fun n ↦ if Even n then 1 + (10:ℝ)^(-(n/2:ℤ)-1) else (10:ℝ)^(-(n/2:ℤ)-1))
    (fun n ↦ (10:ℝ)^(-(n:ℤ)-1)) := by
  -- 0:1 1:3
  use fun n↦2*n+1
  simp
  constructor
  . intro a b hab
    simp [hab]
  intro n
  grind

/-- Lemma 6.6.4 (reflexivity) / Exercise 6.6.1 -/
theorem Sequence.subseq_self (a:ℕ → ℝ) : Sequence.subseq a a := by
  use fun n↦n
  simp
  intro a b hab
  simp [hab]

/-- Lemma 6.6.4 (transitivity) / Exercise 6.6.1 -/
theorem Sequence.subseq_trans {a b c:ℕ → ℝ} (hab: Sequence.subseq a b) (hbc: Sequence.subseq b c) :
    Sequence.subseq a c := by
  choose f hf hab using hab
  choose g hg hbc using hbc
  use f∘g
  constructor
  . intro a b h
    simp
    have:=hg h
    exact hf this
  intro n
  rw [hbc,hab]
  simp

lemma Sequence.strictMono_ge_n {f: ℕ → ℕ} (hf: StrictMono f) (n:ℕ) : f n ≥ n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    have:=hf (show n<n+1 by omega)
    omega

/-- Proposition 6.6.5 / Exercise 6.6.4 -/
theorem Sequence.convergent_iff_subseq (a:ℕ → ℝ) (L:ℝ) :
    (a:Sequence).TendsTo L ↔ ∀ b:ℕ → ℝ, Sequence.subseq a b → (b:Sequence).TendsTo L := by
  constructor
  . intro hL b hb ε hε
    choose f hf hb using hb
    specialize hL ε hε
    choose N hN hL using hL
    simp at hN
    lift N to ℕ using hN
    use f N
    simp
    intro n hn
    simp at hn
    lift n to ℕ using by omega
    simp at hn
    simp [hn,hb n]
    have hfn:N≤f n:=by
      apply le_trans (strictMono_ge_n hf N) _
      apply le_trans hn _
      exact strictMono_ge_n hf _
    specialize hL (f n) (by simp [hfn])
    simp [hfn] at hL
    exact hL
  intro h
  specialize h a <|subseq_self _
  exact h

lemma Sequence.succ_inv_pos(n:ℕ):1/(n+1:ℝ)>0:=by simp; linarith
lemma Sequence.succ_ge_am(a:ℕ→ℝ) (n:ℕ):n+1≥(a:Sequence).m:=by simp; linarith

noncomputable def Sequence.self{a:ℕ→ℝ} {L:ℝ} (ha:(a:Sequence).LimitPoint L):ℕ→ℕ
| 0=> 0
| n+1=>
  ha (1/(n+1)) (succ_inv_pos _) ((self ha n)+1) (succ_ge_am _ _) |>.choose.toNat

lemma Sequence.self_mono{a:ℕ→ℝ} {L:ℝ} (ha:(a:Sequence).LimitPoint L) (n:ℕ):
    self ha (n+1)>self ha n:=by
  set u:=ha (1/(n+1)) (succ_inv_pos _) ((self ha n)+1) (succ_ge_am _ _)
  change u.choose.toNat>self ha n
  have:=u.choose_spec.1
  set v:=u.choose
  simp at this
  simp [this]

lemma Sequence.self_strictMono{a:ℕ→ℝ} {L:ℝ} (ha:(a:Sequence).LimitPoint L) {n m:ℕ} (hnm:n<m):
    self ha n<self ha m:=by
  have:∀i>0,self ha n<self ha (n+i):=by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      intro _
      have:=self_mono ha (n+i)
      rw [←add_assoc]
      apply lt_of_le_of_lt _ this
      by_cases hi:i>0
      . exact ih hi |>.le
      simp at hi
      rw [hi]
      simp
  specialize this (m-n) (by simp [hnm])
  simp [hnm.le] at this
  exact this

/-- Proposition 6.6.6 / Exercise 6.6.5 -/
theorem Sequence.limit_point_iff_subseq (a:ℕ → ℝ) (L:ℝ) :
    (a:Sequence).LimitPoint L ↔ ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence).TendsTo L := by
  constructor
  . intro ha
    let b:ℕ→ℝ:=fun n↦
      a <|self ha n
    use b
    constructor
    . use fun n↦self ha n
      constructor
      . intro a b hab
        have:=self_strictMono ha hab
        simp only [this]
      intro n
      simp [b]
    intro ε hε
    choose n hn using exists_nat_gt (1/ε)
    use n
    have h0:0<n:=by by_contra; simp at this; rw [this] at hn; simp at hn; linarith
    simp
    intro m hm
    simp at hm
    lift m to ℕ using by omega
    simp at hm
    let m':=m-1
    have hm':m=m'+1:=by simp [m']; omega
    simp [hm,b]
    rw [hm']
    set u:=ha (1/(m'+1)) (succ_inv_pos _) ((self ha m')+1) (succ_ge_am _ _)
    change dist (a u.choose.toNat) L≤ε
    choose hv hL using u.choose_spec
    set v:=u.choose
    simp at hv
    simp [hv] at hL
    apply le_trans hL _
    field_simp
    rw [show (m'+1:ℝ)=(m'+1:ℕ) by simp,hm'.symm]
    apply le_trans _ (show n*ε≤m*ε by gcongr)
    field_simp at hn ⊢
    exact hn.le
  intro h
  choose b hb hL using h
  choose f hf hb using hb
  intro ε hε N hN
  simp at hN
  lift N to ℕ using hN
  specialize hL ε hε
  choose M hM hL using hL
  simp at hM
  lift M to ℕ using hM
  let n:=(max N M)
  have hMn:M≤n:=by simp [n]
  have hNn:N≤f n:=by
    apply le_trans _ (strictMono_ge_n hf _)
    simp [n]
  use f n
  simp [hNn,←hb _]
  specialize hL n (by simp [hMn])
  simp [hMn] at hL
  exact hL

/-- Theorem 6.6.8 (Bolzano-Weierstrass theorem) -/
theorem Sequence.convergent_of_subseq_of_bounded {a:ℕ→ ℝ} (ha: (a:Sequence).IsBounded) :
    ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence).Convergent := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ ⟨ L_plus, hL_plus ⟩, ⟨ _, _ ⟩ ⟩ := finite_limsup_liminf_of_bounded ha
  have := limit_point_of_limsup hL_plus
  rw [limit_point_iff_subseq] at this; peel 2 this; solve_by_elim

/-- Exercise 6.6.2 -/
def Sequence.exist_subseq_of_subseq :
  Decidable (∃ a b : ℕ → ℝ, a ≠ b ∧ Sequence.subseq a b ∧ Sequence.subseq b a) := by
    -- The first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isTrue
  use fun n↦(-1)^n
  use fun n↦(-1)^(n+1)
  constructor
  . intro h
    have:(fun n ↦ (-1:ℝ) ^ n) 0= (fun n ↦ (-1) ^ (n + 1)) 0:=by
      rw [h]
    simp at this
    linarith
  constructor
  . use fun n↦n+1
    constructor
    . intro a b hab
      simp [hab]
    intro n
    simp
  use fun n↦n+1
  constructor
  . intro a b hab
    simp [hab]
  intro n
  simp
  grind

/--
  Exercise 6.6.3.  You may find the API around Mathlib's {name}`Nat.find` to be useful
  (and {syntax command}`open Classical` to avoid any decidability issues)
-/
lemma Sequence.unbounded_ex{a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded) (n:ℕ):
    ∃m>n,|a m| >max (prefix_max a n) (n+1):=by
  by_contra h
  set M:=max (prefix_max a n) (n+1)
  simp at h
  apply ha
  use M
  constructor
  . simp [M]
    right
    linarith
  intro m
  by_cases hm:m<0
  . rw [vanish a m (by simp [hm])]
    simp [M]
    right
    linarith
  simp at hm
  lift m to ℕ using hm
  by_cases hm:n<m
  . exact h m hm
  simp at hm
  apply le_trans _ (show prefix_max a n≤M by simp [M])
  have:=prefix_max_ge a n m hm
  simp at this
  simp [this]

noncomputable def Sequence.grow_self{a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded):(n:ℕ)→ℕ
| 0=>0
| n+1=>
  (unbounded_ex ha (grow_self ha n)).choose

lemma Sequence.grow_self_mono{a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded) (n:ℕ):
  grow_self ha (n+1)>grow_self ha n:=by
  set u:=unbounded_ex ha (grow_self ha n)
  change u.choose>_
  have hv:=u.choose_spec
  set v:=u.choose
  exact hv.1

lemma Sequence.grow_self_strictMono{a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded):
  grow_self ha |>StrictMono:=by
  intro n m hnm
  have:∀i>0,grow_self ha n<grow_self ha (n+i):=by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      intro _
      rw [←add_assoc]
      apply lt_of_le_of_lt _ <|grow_self_mono ha (n+i)
      by_cases hi:i>0
      . exact ih hi |>.le
      simp at hi
      simp [hi]
  have:=this (m-n) (by simp [hnm])
  simp [hnm.le] at this
  exact this

theorem Sequence.subseq_of_unbounded {a:ℕ → ℝ} (ha: ¬ (a:Sequence).IsBounded) :
    ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence)⁻¹.TendsTo 0 := by
  use fun n↦a <|grow_self ha n
  constructor
  . use fun n↦grow_self ha n
    constructor
    . exact grow_self_strictMono ha
    intro n
    simp
  intro ε hε
  choose n hn using exists_nat_gt (1/ε)
  have:0<n:=by by_contra; simp at this; rw [this] at hn; simp at hn; linarith
  use n
  constructor
  . change _≥0
    simp
  intro m hm
  simp at hm
  have:m≥0:=by
    change 0≤m∧_ at hm
    exact hm.1
  simp [hm,this]
  lift m to ℕ using this
  simp at hm
  simp
  have:1≤m:=by omega
  let m':=m-1
  have hm':m=m'+1:=by simp [m',this]
  rw [hm']
  set u:=(unbounded_ex ha (grow_self ha m'))
  rw [show grow_self ha (m'+1)=u.choose by rfl]
  choose hv hav using u.choose_spec
  set v:=u.choose
  simp at hav
  have:=strictMono_ge_n (grow_self_strictMono ha) m'
  have:(grow_self ha m':ℝ)≥m':=mod_cast this
  have:(m'+1:ℕ)< |a v|:=by simp; linarith
  rw [hm'.symm] at this
  have:=lt_of_le_of_lt (show (n:ℝ)≤m by simp [hm]) this
  have:|a v| >0:=by linarith
  field_simp at hn ⊢
  nlinarith


end Chapter6
