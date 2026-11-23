import Mathlib.Tactic
import Analysis.Section_5_4
import Analysis.Section_4_4


/-!
# Analysis I, Section 5.5: The least upper bound property

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Upper bound and least upper bound on the real line

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/-- Definition 5.5.1 (upper bounds). Here we use the {name}`upperBounds` set defined in Mathlib. -/
theorem Real.upperBound_def (E: Set Real) (M: Real) : M ∈ upperBounds E ↔ ∀ x ∈ E, x ≤ M :=
  mem_upperBounds

theorem Real.lowerBound_def (E: Set Real) (M: Real) : M ∈ lowerBounds E ↔ ∀ x ∈ E, x ≥ M :=
  mem_lowerBounds

/-- API for Example 5.5.2 -/
theorem Real.Icc_def (x y:Real) : .Icc x y = { z | x ≤ z ∧ z ≤ y } := rfl

/-- API for Example 5.5.2 -/
theorem Real.mem_Icc (x y z:Real) : z ∈ Set.Icc x y ↔ x ≤ z ∧ z ≤ y := by simp [Real.Icc_def]

/-- Example 5.5.2 -/
example (M: Real) : M ∈ upperBounds (.Icc 0 1) ↔ M ≥ 1 := by
  rw [Real.upperBound_def]
  constructor
  . intro h
    exact h 1 (by simp)
  intro h x hx
  simp at hx
  linarith

/-- API for Example 5.5.3 -/
theorem Real.Ioi_def (x:Real) : .Ioi x = { z | z > x } := rfl

/-- Example 5.5.3 -/
example : ¬ ∃ M : Real, M ∈ upperBounds (.Ioi 0) := by
  intro h
  choose M hM using h
  simp [Real.upperBound_def] at hM
  have hM:=hM (max 1 (M+1))
  simp at hM
  linarith

/-- Example 5.5.4 -/
example : ∀ M, M ∈ upperBounds (∅ : Set Real) := by
  intro M
  rw [Real.upperBound_def]
  intro x hx
  exfalso
  exact Set.notMem_empty x hx

theorem Real.upperBound_upper {M M': Real} (h: M ≤ M') {E: Set Real} (hb: M ∈ upperBounds E) :
    M' ∈ upperBounds E := by
  rw [upperBound_def] at hb ⊢
  intro x hx
  have hb:=hb x hx
  linarith

/-- Definition 5.5.5 (least upper bound).  Here we use the {name}`IsLUB` predicate defined in Mathlib. -/
theorem Real.isLUB_def (E: Set Real) (M: Real) :
    IsLUB E M ↔ M ∈ upperBounds E ∧ ∀ M' ∈ upperBounds E, M' ≥ M := by rfl

theorem Real.isGLB_def (E: Set Real) (M: Real) :
    IsGLB E M ↔ M ∈ lowerBounds E ∧ ∀ M' ∈ lowerBounds E, M' ≤ M := by rfl

/-- Example 5.5.6 -/
example : IsLUB (.Icc 0 1) (1 : Real) := by
  constructor
  . rw [Real.upperBound_def]
    intro x hx
    simp at hx
    exact hx.2
  rw [Real.lowerBound_def]
  intro x hx
  rw [Real.upperBound_def] at hx
  by_contra h
  simp at h
  have:=hx 1 (by simp)
  linarith

/-- Example 5.5.7 -/
example : ¬∃ M, IsLUB (∅: Set Real) M := by
  intro h
  choose M hM using h
  have h:=hM.2
  rw [Real.lowerBound_def] at h
  have:=h (M-1) (by simp)
  linarith

/-- Proposition 5.5.8 (Uniqueness of least upper bound). -/
theorem Real.LUB_unique {E: Set Real} {M M': Real} (h1: IsLUB E M) (h2: IsLUB E M') : M = M' := by
  grind [Real.isLUB_def]

/-- Definition of "bounded above", using Mathlib notation -/
theorem Real.bddAbove_def (E: Set Real) : BddAbove E ↔ ∃ M, M ∈ upperBounds E := Set.nonempty_def

theorem Real.bddBelow_def (E: Set Real) : BddBelow E ↔ ∃ M, M ∈ lowerBounds E := Set.nonempty_def

/-- Exercise 5.5.2 -/
theorem Real.upperBound_between {E: Set Real} {n:ℕ} {L K:ℤ} (hLK: L < K)
  (hK: K*((1/(n+1):ℚ):Real) ∈ upperBounds E) (hL: L*((1/(n+1):ℚ):Real) ∉ upperBounds E) :
    ∃ m, L < m
    ∧ m ≤ K
    ∧ m*((1/(n+1):ℚ):Real) ∈ upperBounds E
    ∧ (m-1)*((1/(n+1):ℚ):Real) ∉ upperBounds E := by
  by_contra h
  rw [not_exists] at h
  simp at hK hL
  have:∀x:ℕ,((K-x:ℤ):Real)*((n:Real)+1)⁻¹∈upperBounds E:=by
    intro x
    induction x with
    | zero=>
      simp
      exact hK
    | succ x ih=>
      by_cases h':L<K-x
      . have h:=h (K-x)
        simp at ih
        simp [h',ih] at h
        norm_num
        ring_nf at h ⊢
        exact h
      rw [not_lt] at h'
      exfalso
      apply hL
      rw [upperBound_def] at ih ⊢
      intro a ha
      have ih:=ih a ha
      have:((n:Real)+1)⁻¹>0:=by simp; linarith
      have:((K-x:ℤ):Real)≤L:=mod_cast h'
      nlinarith
  have h:=this (K-L).toNat
  have:K-L>0:=by linarith
  have:=Int.toNat_of_nonneg this.le
  rw [this] at h
  simp at h
  exact hL h

/-- Exercise 5.5.3 -/
theorem Real.upperBound_discrete_unique {E: Set Real} {n:ℕ} {m m':ℤ}
  (hm1: (((m:ℚ) / (n+1):ℚ):Real) ∈ upperBounds E)
  (hm2: (((m:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∉ upperBounds E)
  (hm'1: (((m':ℚ) / (n+1):ℚ):Real) ∈ upperBounds E)
  (hm'2: (((m':ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∉ upperBounds E) :
    m = m' := by
  by_contra h
  by_cases hm:m<m'
  . have:((m/(n+1):ℚ):Real)≤(((m'-1)/(n+1):ℚ):Real):=by
      simp
      field_simp
      have:m≤m'-1:=by omega
      exact_mod_cast this
    have:=upperBound_upper this hm1
    ring_nf at this hm'2
    exact hm'2 this
  have hm:m'<m:=by omega
  have:((m'/(n+1):ℚ):Real)≤(((m-1)/(n+1):ℚ):Real):=by
    simp
    field_simp
    have:m'≤m-1:=by omega
    exact_mod_cast this
  have:=upperBound_upper this hm'1
  ring_nf at this hm2
  exact hm2 this

/-- Lemmas that can be helpful for proving 5.5.4 -/
theorem Sequence.IsCauchy.abs {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy):
  ((|a| : ℕ → ℚ) : Sequence).IsCauchy := by
  intro ε hε
  have ha:=ha ε hε
  choose N hN using ha
  simp at hN
  use N
  simp [hN]
  intro x hx y hy
  simp at hx hy
  simp [hx,hy,Rat.Close]
  have:=hN.2 x (by simp [hx]) y (by simp [hy])
  simp [hx,hy,Rat.Close] at this
  grind

theorem Real.LIM.abs_eq {a b:ℕ → ℚ} (ha: (a: Sequence).IsCauchy)
    (hb: (b: Sequence).IsCauchy) (h: LIM a = LIM b): LIM |a| = LIM |b| := by
  rw [LIM_eq_LIM ha hb,Sequence.equiv_iff] at h
  rw [LIM_eq_LIM (Sequence.IsCauchy.abs ha) (Sequence.IsCauchy.abs hb),Sequence.equiv_iff]
  intro ε hε
  have h:=h ε hε
  choose N hN using h
  use N
  intro n hn
  have:=hN n hn
  simp
  grind

theorem Real.LIM.abs_eq_pos {a: ℕ → ℚ} (h: LIM a > 0) (ha: (a:Sequence).IsCauchy):
    LIM a = LIM |a| := by
  rw [←isPos_iff] at h
  choose b hb using h
  rw [hb.2.2,LIM_eq_LIM hb.2.1 (Sequence.IsCauchy.abs ha),Sequence.equiv_iff]
  have:=hb.2.2
  rw [LIM_eq_LIM ha hb.2.1,Sequence.equiv_iff] at this
  intro ε hε
  have:=this ε hε
  choose N hN using this
  use N
  intro n hn
  have:=hN n hn
  simp
  grind

theorem Real.LIM_abs {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy): |LIM a| = LIM |a| := by
  by_cases h:LIM a>0
  . rw [abs_of_nonneg h.le]
    exact LIM.abs_eq_pos h ha
  rw [not_lt,le_iff] at h
  rcases h with h|h
  . rw [abs_of_nonpos h.le]
    have:LIM (-a)>0:=by rw [←neg_LIM ha]; simp [h]
    have:=LIM.abs_eq_pos this (Sequence.IsCauchy.neg ha)
    rw [abs_neg,←neg_LIM ha] at this
    exact this
  rw [h,abs_zero]
  symm
  have h:=LIM.abs_eq ha (Sequence.IsCauchy.const 0) (by simp [h])
  have:|fun (x:ℕ)↦(0:ℚ)|=fun x↦0:=by
    ext x
    simp
  rw [this,LIM.zero] at h
  exact h

theorem Real.LIM_of_le' {x:Real} {a:ℕ → ℚ} (hcauchy: (a:Sequence).IsCauchy)
    (h: ∃ N, ∀ n ≥ N, a n ≤ x) : LIM a ≤ x := by
  choose N hN using h
  by_contra
  simp at this
  have:=rat_between this
  choose q hq using this
  classical
  let b:ℕ→ℚ:=fun n↦
    if n≥N then q
    else a n
  have hb:(b:Sequence).IsCauchy:=by
    intro ε hε
    use N
    simp
    intro x hx y hy
    simp at hx hy
    have hx':0≤x:=by linarith
    have hy':0≤y:=by linarith
    simp [hx,hy,hx',hy',Rat.Close,b]
    exact hε.le
  have:=LIM_mono hcauchy hb (by
    intro n
    simp [b]
    by_cases h:N≤n
    . simp [h]
      have:=hN n h
      have:=le_trans this hq.1.le
      exact_mod_cast this
    simp [h]
  )
  have:=lt_of_lt_of_le hq.2 this
  have:LIM b=q:=by
    rw [ratCast_def,LIM_eq_LIM hb (Sequence.IsCauchy.const q),Sequence.equiv_iff]
    intro ε hε
    use N
    intro n hn
    simp [b,hn]
    exact hε.le
  linarith

/-- Exercise 5.5.4 -/
theorem Real.LIM_of_Cauchy {q:ℕ → ℚ} (hq: ∀ M, ∀ n ≥ M, ∀ n' ≥ M, |q n - q n'| ≤ 1 / (M+1)) :
    (q:Sequence).IsCauchy ∧ ∀ M, |q M - LIM q| ≤ 1 / (M+1) := by
  have hq':(q:Sequence).IsCauchy:=by
    intro ε hε
    use Int.ceil (ε⁻¹)
    have:ε⁻¹>0:=by simp [hε]
    have:=lt_of_lt_of_le this (Int.le_ceil ε⁻¹)
    have:0<Int.ceil (ε⁻¹):=mod_cast this
    simp [this.le]
    intro x hx y hy
    simp at hx hy
    lift x to ℕ using hx.1
    lift y to ℕ using hy.1
    simp at hx hy
    simp [hx,hy,Rat.Close]
    let N:=(Int.ceil (ε⁻¹)).toNat
    have hx:N≤x:=by
      simp [N,hx]
    have hy:N≤y:=by
      simp [N,hy]
    have hq:=hq N x hx y hy
    have:1/(N+1)≤ε:=by
      field_simp
      have:(N:ℚ)=Int.ceil (ε⁻¹):=by
        change ((N:ℤ):ℚ)=?_
        simp [N,this.le]
      rw [this]
      have:=Int.le_ceil (ε⁻¹)
      have:1≤(ε⁻¹+1)*ε:=by
        field_simp
        linarith
      nlinarith
    linarith
  refine ⟨hq',?_⟩
  intro M
  have hq:=hq M M (by simp)
  have:=LIM_of_le' (x:=q M+1/(M+1:ℚ)) hq' (by
    use M
    intro n hn
    have:=hq n hn
    rw [abs_le] at this
    have:q n≤q M+1/(M+1):=by linarith
    exact_mod_cast this
  )
  simp at this
  simp
  rw [abs_le]
  refine ⟨by linarith,?_⟩
  have:=LIM_of_le' (x:=1/(M+1:ℚ)-q M) (Sequence.IsCauchy.neg hq') (by
    use M
    intro n hn
    have hq:=hq n hn
    have:|q M-q n| = |(-q) n+q M|:=by simp; ring_nf
    rw [this,abs_le] at hq
    have:(-q) n≤1/(M+1:ℚ)-q M:=by linarith
    exact_mod_cast this
  )
  simp at this
  rw [←neg_LIM hq'] at this
  linarith

/--
The sequence m₁, m₂, … is well-defined.
This proof uses a different indexing convention than the text
-/
lemma Real.LUB_claim1 (n : ℕ) {E: Set Real} (hE: Set.Nonempty E) (hbound: BddAbove E)
:  ∃! m:ℤ,
      (((m:ℚ) / (n+1):ℚ):Real) ∈ upperBounds E
      ∧ ¬ (((m:ℚ) / (n+1) - 1 / (n+1):ℚ):Real) ∈ upperBounds E := by
  set x₀ := Set.Nonempty.some hE
  observe hx₀ : x₀ ∈ E
  set ε := ((1/(n+1):ℚ):Real)
  have hpos : ε.IsPos := by simp [isPos_iff, ε]; positivity
  apply existsUnique_of_exists_of_unique
  . rw [bddAbove_def] at hbound; obtain ⟨ M, hbound ⟩ := hbound
    choose K _ hK using le_mul hpos M
    choose L' _ hL using le_mul hpos (-x₀)
    set L := -(L':ℤ)
    have claim1_1 : L * ε < x₀ := by simp [L]; linarith
    have claim1_2 : L * ε ∉ upperBounds E := by grind [upperBound_def]
    have claim1_3 : (K:Real) > (L:Real) := by
      contrapose! claim1_2
      replace claim1_2 := mul_le_mul_left claim1_2 hpos
      simp_rw [mul_comm] at claim1_2
      replace claim1_2 : M ≤ L * ε := by order
      grind [upperBound_upper]
    have claim1_4 : ∃ m:ℤ, L < m ∧ m ≤ K ∧ m*ε ∈ upperBounds E ∧ (m-1)*ε ∉ upperBounds E := by
      convert Real.upperBound_between (n := n) _ _ claim1_2
      . qify; rwa [←gt_iff_lt, gt_of_coe]
      simp [ε] at *; apply upperBound_upper _ hbound; order
    choose m _ _ hm hm' using claim1_4; use m
    have : (m/(n+1):ℚ) = m*ε := by simp [ε]; field_simp
    exact ⟨ by convert hm, by convert hm'; simp [this, sub_mul, ε] ⟩
  grind [upperBound_discrete_unique]

lemma Real.LUB_claim2 {E : Set Real} (N:ℕ) {a b: ℕ → ℚ}
  (hb : ∀ n, b n = 1 / (↑n + 1))
  (hm1 : ∀ (n : ℕ), ↑(a n) ∈ upperBounds E)
  (hm2 : ∀ (n : ℕ), ↑((a - b) n) ∉ upperBounds E)
: ∀ n ≥ N, ∀ n' ≥ N, |a n - a n'| ≤ 1 / (N+1) := by
    intro n hn n' hn'
    rw [abs_le]
    split_ands
    . specialize hm1 n; specialize hm2 n'
      have bound1 : ((a-b) n') < a n := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
      have bound3 : 1/((n':ℚ)+1) ≤ 1/(N+1) := by gcongr
      rw [←neg_le_neg_iff] at bound3; rw [Pi.sub_apply] at bound1; grind
    specialize hm1 n'; specialize hm2 n
    have bound1 : ((a-b) n) < a n' := by rw [lt_of_coe]; contrapose! hm2; grind [upperBound_upper]
    have bound2 : ((a-b) n) = a n - 1 / (n+1) := by simp [hb n]
    have bound3 : 1/((n+1):ℚ) ≤ 1/(N+1) := by gcongr
    linarith

/-- Theorem 5.5.9 (Existence of least upper bound). -/
theorem Real.LUB_exist {E: Set Real} (hE: Set.Nonempty E) (hbound: BddAbove E): ∃ S, IsLUB E S := by
  -- This proof is written to follow the structure of the original text.
  set x₀ := hE.some
  have hx₀ : x₀ ∈ E := hE.some_mem
  set m : ℕ → ℤ := fun n ↦ (LUB_claim1 n hE hbound).exists.choose
  set a : ℕ → ℚ := fun n ↦ (m n:ℚ) / (n+1)
  set b : ℕ → ℚ := fun n ↦ 1 / (n+1)
  have claim1 (n: ℕ) := LUB_claim1 n hE hbound
  have hb : (b:Sequence).IsCauchy := .harmonic'
  have hm1 (n:ℕ) := (claim1 n).exists.choose_spec.1
  have hm2 (n:ℕ) : ¬((a - b) n: Real) ∈ upperBounds E := (claim1 n).exists.choose_spec.2
  have claim2 (N:ℕ) := LUB_claim2 N (by aesop) hm1 hm2
  have claim3 : (a:Sequence).IsCauchy := (LIM_of_Cauchy claim2).1
  set S := LIM a; use S
  have claim4 : S = LIM (a - b) := by
    have : LIM b = 0 := LIM.harmonic
    simp [←LIM_sub claim3 hb, S, this]
  rw [isLUB_def, upperBound_def]
  split_ands
  . intro x hx; apply LIM_of_ge claim3; intro n
    exact (upperBound_def E (a n)).mp (hm1 n) x hx
  intro y hy
  have claim5 (n:ℕ) : y ≥ (a-b) n := by contrapose! hm2; use n; apply upperBound_upper _ hy; order
  rw [claim4]; apply LIM_of_le _ claim5; solve_by_elim [Sequence.IsCauchy.sub]

/-- A bare-bones extended real class to define supremum. -/
inductive ExtendedReal where
| neg_infty : ExtendedReal
| real (x:Real) : ExtendedReal
| infty : ExtendedReal

/-- Mathlib prefers {syntax term}`⊤` to denote the +∞ element. -/
instance ExtendedReal.inst_Top : Top ExtendedReal where
  top := infty

/-- Mathlib prefers {syntax term}`⊥` to denote the -∞ element. -/
instance ExtendedReal.inst_Bot: Bot ExtendedReal where
  bot := neg_infty

instance ExtendedReal.coe_real : Coe Real ExtendedReal where
  coe x := ExtendedReal.real x

instance ExtendedReal.real_coe : Coe ExtendedReal Real where
  coe X := match X with
  | neg_infty => 0
  | real x => x
  | infty => 0

abbrev ExtendedReal.IsFinite (X : ExtendedReal) : Prop := match X with
  | neg_infty => False
  | real _ => True
  | infty => False

theorem ExtendedReal.finite_eq_coe {X: ExtendedReal} (hX: X.IsFinite) :
    X = ((X:Real):ExtendedReal) := by
  cases X <;> try simp [IsFinite] at hX
  simp

open Classical in
/-- Definition 5.5.10 (Supremum). -/
noncomputable abbrev ExtendedReal.sup (E: Set Real) : ExtendedReal :=
  if h1:E.Nonempty then (if h2:BddAbove E then ((Real.LUB_exist h1 h2).choose:Real) else ⊤) else ⊥

/-- Definition 5.5.10 (Supremum of empty set). -/
theorem ExtendedReal.sup_of_empty : sup ∅ = ⊥ := by simp [sup]

/-- Definition 5.5.10 (Supremum of unbounded set). -/
theorem ExtendedReal.sup_of_unbounded {E: Set Real} (hb: ¬ BddAbove E) : sup E = ⊤ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [sup, hE, hb]

/-- Definition 5.5.10 (Supremum of bounded set). -/
theorem ExtendedReal.sup_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    IsLUB E (sup E) := by
  simp [hnon, hb, sup]; exact (Real.LUB_exist hnon hb).choose_spec

theorem ExtendedReal.sup_of_bounded_finite {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    (sup E).IsFinite := by simp [sup, hnon, hb, IsFinite]

/-- Proposition 5.5.12 -/
theorem Real.exist_sqrt_two : ∃ x:Real, x^2 = 2 := by
  -- This proof is written to follow the structure of the original text.
  set E := { y:Real | y ≥ 0 ∧ y^2 < 2 }
  have claim1: 2 ∈ upperBounds E := by
    rw [upperBound_def]
    intro y hy; simp [E] at hy; contrapose! hy
    intro hpos
    calc
      _ ≤ 2 * 2 := by norm_num
      _ ≤ y * y := by gcongr
      _ = y^2 := by ring
  have claim1' : BddAbove E := by rw [bddAbove_def]; use 2
  have claim2: 1 ∈ E := by simp [E]
  observe claim2': E.Nonempty
  set x := ((ExtendedReal.sup E):Real)
  have claim3 : IsLUB E x := by grind [ExtendedReal.sup_of_bounded]
  have claim4 : x ≥ 1 := by grind [isLUB_def, upperBound_def]
  have claim5 : x ≤ 2 := by grind [isLUB_def]
  have claim6 : x.IsPos := by rw [isPos_iff]; linarith
  use x; obtain h | h | h := trichotomous' (x^2) 2
  . have claim11: ∃ ε, 0 < ε ∧ ε < 1 ∧ x^2 - 4*ε > 2 := by
      set ε := min (1/2) ((x^2-2)/8)
      have hx : x^2 - 2 > 0 := by linarith
      have hε : 0 < ε := by positivity
      observe hε1: ε ≤ 1/2
      observe hε2: ε ≤ (x^2-2)/8
      refine' ⟨ ε, hε, _, _ ⟩ <;> linarith
    choose ε hε1 hε2 hε3 using claim11
    have claim12: (x-ε)^2 > 2 := calc
      _ = x^2 - 2 * ε * x + ε * ε := by ring
      _ ≥ x^2 - 2 * ε * 2 + 0 * 0 := by gcongr
      _ = x^2 - 4 * ε := by ring
      _ > 2 := hε3
    have why (y:Real) (hy: y ∈ E) : x - ε ≥ y := by
      simp [E] at hy
      have:(x-ε)^2>y^2:=by linarith
      nlinarith
    have claim13: x-ε ∈ upperBounds E := by rwa [upperBound_def]
    have claim14: x ≤ x-ε := by grind [isLUB_def]
    linarith
  . have claim7 : ∃ ε, 0 < ε ∧ ε < 1 ∧ x^2 + 5*ε < 2 := by
      set ε := min (1/2) ((2-x^2)/10)
      have hx : 2 - x^2 > 0 := by linarith
      have hε: 0 < ε := by positivity
      have hε1: ε ≤ 1/2 := min_le_left _ _
      have hε2: ε ≤ (2 - x^2)/10 := min_le_right _ _
      refine ⟨ ε, hε, ?_, ?_ ⟩ <;> linarith
    choose ε hε1 hε2 hε3 using claim7
    have claim8 : (x+ε)^2 < 2 := calc
      _ = x^2 + (2*x)*ε + ε*ε := by ring
      _ ≤ x^2 + (2*2)*ε + 1*ε := by gcongr
      _ = x^2 + 5*ε := by ring
      _ < 2 := hε3
    have claim9 : x + ε ∈ E := by simp [E, claim8]; linarith
    have claim10 : x + ε ≤ x := by grind [isLUB_def, upperBound_def]
    linarith
  assumption

/-- Remark 5.5.13 -/
theorem Real.exist_irrational : ∃ x:Real, ¬ ∃ q:ℚ, x = (q:Real) := by
  choose x hx using exist_sqrt_two
  use x
  by_contra h
  choose q hq using h
  have hq:q^2=2:=by
    rw [hq] at hx
    exact_mod_cast hx
  simp at hq
  have:=Rat.not_exist_sqrt_two
  simp at this
  have:=this q
  exact this hq

/-- Helper lemma for Exercise 5.5.1. -/
theorem Real.mem_neg (E: Set Real) (x:Real) : x ∈ -E ↔ -x ∈ E := Set.mem_neg

/-- Exercise 5.5.1 -/
theorem Real.inf_neg {E: Set Real} {M:Real} (h: IsLUB E M) : IsGLB (-E) (-M) := by
  rw [isGLB_def,lowerBound_def]
  rw [isLUB_def,upperBound_def] at h
  constructor
  . intro x hx
    rw [mem_neg] at hx
    have:=h.1 (-x) hx
    linarith
  intro M' hM'
  rw [lowerBound_def] at hM'
  have:=h.2 (-M') (by
    rw [upperBound_def]
    intro x hx
    have:=hM' (-x) (by rw [mem_neg]; simp [hx])
    linarith
  )
  linarith

theorem Real.GLB_exist {E: Set Real} (hE: Set.Nonempty E) (hbound: BddBelow E): ∃ S, IsGLB E S := by
  have:=LUB_exist (E:=-E) (by simp [hE]) (by simp [hbound])
  choose S hS using this
  use -S
  have:=inf_neg hS
  simp at this
  exact this

open Classical in
noncomputable abbrev ExtendedReal.inf (E: Set Real) : ExtendedReal :=
  if h1:E.Nonempty then (if h2:BddBelow E then ((Real.GLB_exist h1 h2).choose:Real) else ⊥) else ⊤

theorem ExtendedReal.inf_of_empty : inf ∅ = ⊤ := by simp [inf]

theorem ExtendedReal.inf_of_unbounded {E: Set Real} (hb: ¬ BddBelow E) : inf E = ⊥ := by
  have hE : E.Nonempty := by contrapose! hb; simp [hb]
  simp [inf, hE, hb]

theorem ExtendedReal.inf_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddBelow E) :
    IsGLB E (inf E) := by simp [hnon, hb, inf]; exact (Real.GLB_exist hnon hb).choose_spec

theorem ExtendedReal.inf_of_bounded_finite {E: Set Real} (hnon: E.Nonempty) (hb: BddBelow E) :
    (inf E).IsFinite := by simp [inf, hnon, hb, IsFinite]

/-- Exercise 5.5.5 -/
theorem Real.irrat_between {x y:Real} (hxy: x < y) :
    ∃ z, x < z ∧ z < y ∧ ¬ ∃ q:ℚ, z = (q:Real) := by
  choose sq hsq using exist_sqrt_two
  have:sq≠0:=by
    by_contra
    rw [this] at hsq
    simp at hsq
  wlog h:sq>0
  . have h:sq<0:=by
      simp [le_iff] at h
      tauto
    have:=this hxy (-sq) (by simp [hsq]) (by linarith) (by linarith)
    exact this
  by_cases h':x<0∧y>0
  . have hxy:x/sq<0:=by field_simp; simp; exact h'.1
    choose q hq using rat_between hxy
    field_simp at hq
    use sq*q
    simp [hq]
    refine ⟨by nlinarith,?_⟩
    intro p hp
    have:(q:Real)≠0:=by nlinarith
    have:sq=(p/q:ℚ):=by simp; field_simp; exact hp
    rw [this] at hsq
    have hsq:(p/q)^2=2:=mod_cast hsq
    have:=Rat.not_exist_sqrt_two
    simp at this
    have:=this (p/q)
    exact this hsq
  by_cases hx:x<0
  . simp [hx] at h'
    have hxy:x/sq<y/sq:=by field_simp; exact hxy
    choose q hq using rat_between hxy
    field_simp at hq
    use sq*q
    simp [hq]
    intro p hp
    have:(q:Real)≠0:=by nlinarith
    have:sq=(p/q:ℚ):=by simp; field_simp; exact hp
    rw [this] at hsq
    have hsq:(p/q)^2=2:=mod_cast hsq
    have:=Rat.not_exist_sqrt_two
    simp at this
    have:=this (p/q)
    exact this hsq
  simp at hx
  have hy:y>0:=by linarith
  simp [hy] at h'
  have hxy:x/sq<y/sq:=by field_simp; exact hxy
  choose q hq using rat_between hxy
  field_simp at hq
  use sq*q
  simp [hq]
  intro p hp
  have:(q:Real)≠0:=by nlinarith
  have:sq=(p/q:ℚ):=by simp; field_simp; exact hp
  rw [this] at hsq
  have hsq:(p/q)^2=2:=mod_cast hsq
  have:=Rat.not_exist_sqrt_two
  simp at this
  have:=this (p/q)
  exact this hsq

/- Use the notion of supremum in this section to define a Mathlib `sSup` operation -/
noncomputable instance Real.inst_SupSet : SupSet Real where
  sSup E := ((ExtendedReal.sup E):Real)

/-- Use the {name}`sSup` operation to build a conditionally complete lattice structure on {name}`Real`. -/
noncomputable instance Real.inst_conditionallyCompleteLattice :
    ConditionallyCompleteLattice Real :=
  conditionallyCompleteLatticeOfLatticeOfsSup Real
  (by intros; solve_by_elim [ExtendedReal.sup_of_bounded])

theorem ExtendedReal.sSup_of_bounded {E: Set Real} (hnon: E.Nonempty) (hb: BddAbove E) :
    IsLUB E (sSup E) := sup_of_bounded hnon hb

end Chapter5
