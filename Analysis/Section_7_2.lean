import Mathlib.Tactic
import Mathlib.Algebra.Field.Power

/-!
# Analysis I, Section 7.2: Infinite series

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Formal series and their limits.
- Absolute convergence; basic series laws.

-/

namespace Chapter7

open BigOperators

/--
  Definition 7.2.1 (Formal infinite series). This is similar to Chapter 6 sequence, but is
  manipulated differently. As with Chapter 5, we will start series from 0 by default.
-/
@[ext]
structure Series where
  m : ℤ
  seq : ℤ → ℝ
  vanish : ∀ n < m, seq n = 0

/-- Functions from ℕ to ℝ can be thought of as series. -/
instance Series.instCoe : Coe (ℕ → ℝ) Series where
  coe := fun a ↦ {
    m := 0
    seq n := if n ≥ 0 then a n.toNat else 0
    vanish := by grind
  }

@[simp]
theorem Series.eval_coe (a: ℕ → ℝ) (n: ℕ) : (a: Series).seq n = a n := by simp

abbrev Series.mk' {m:ℤ} (a: { n // n ≥ m } → ℝ) : Series where
  m := m
  seq n := if h : n ≥ m then a ⟨n, h⟩ else 0
  vanish := by grind

theorem Series.eval_mk' {m:ℤ} (a : { n // n ≥ m } → ℝ) {n : ℤ} (h:n ≥ m) :
    (Series.mk' a).seq n = a ⟨ n, h ⟩ := by simp [h]

/-- Definition 7.2.2 (Convergence of series) -/
noncomputable abbrev Series.partial (s : Series) (N:ℤ) : ℝ := ∑ n ∈ Finset.Icc s.m N, s.seq n

theorem Series.partial_succ (s : Series) {N:ℤ} (h: N ≥ s.m-1) : s.partial (N+1) = s.partial N + s.seq (N+1) := by
  unfold Series.partial
  rw [add_comm (s.partial N) _]
  convert Finset.sum_insert (show N+1 ∉ Finset.Icc s.m N by simp)
  symm; apply Finset.insert_Icc_right_eq_Icc_add_one; linarith

theorem Series.partial_of_lt {s : Series} {N:ℤ} (h: N < s.m) : s.partial N = 0 := by
  unfold Series.partial
  rw [Finset.sum_eq_zero]
  intro n hn; simp at hn; grind

abbrev Series.convergesTo (s : Series) (L:ℝ) : Prop := Filter.atTop.Tendsto (s.partial) (nhds L)

abbrev Series.converges (s : Series) : Prop := ∃ L, s.convergesTo L

abbrev Series.diverges (s : Series) : Prop := ¬s.converges

open Classical in
noncomputable abbrev Series.sum (s : Series) : ℝ := if h : s.converges then h.choose else 0

theorem Series.converges_of_convergesTo {s : Series} {L:ℝ} (h: s.convergesTo L) :
    s.converges := by use L

/-- Remark 7.2.3 -/
theorem Series.sum_of_converges {s : Series} {L:ℝ} (h: s.convergesTo L) : s.sum = L := by
  simp [sum, converges_of_convergesTo h]
  exact tendsto_nhds_unique ((converges_of_convergesTo h).choose_spec) h

theorem Series.convergesTo_uniq {s : Series} {L L':ℝ} (h: s.convergesTo L) (h': s.convergesTo L') :
    L = L' := tendsto_nhds_unique h h'

theorem Series.convergesTo_sum {s : Series} (h: s.converges) : s.convergesTo s.sum := by
  simp [sum, h]; exact h.choose_spec

/-- Example 7.2.4 -/
noncomputable abbrev Series.example_7_2_4 := mk' (m := 1) (fun n ↦ (2:ℝ)^(-n:ℤ))

theorem Series.example_7_2_4a {N:ℤ} (hN: N ≥ 1) : example_7_2_4.partial N = 1 - (2:ℝ)^(-N) := by
  lift N to ℕ using by omega
  induction N with
  | zero=>omega
  | succ N ih=>
    by_cases hN:N=0
    . rw [hN]
      simp [Series.partial]
      norm_num
    simp
    specialize ih (by omega)
    rw [
      partial_succ _ (by simp),
      ih,
    ]
    simp only [ge_iff_le, le_add_iff_nonneg_left, Nat.cast_nonneg,
      ↓reduceDIte, neg_add_rev, Int.reduceNeg]
    rw [zpow_add₀ (by simp)]
    ring

theorem Series.example_7_2_4b : example_7_2_4.convergesTo 1 := by
  unfold convergesTo
  rw [Metric.tendsto_atTop]
  intro ε hε
  --2^N>1+N
  choose N hN using exists_nat_gt (1/ε)
  use N
  intro n hn
  lift n to ℕ using by omega
  have:(N:ℝ)≤n:=mod_cast hn
  have hn:=lt_of_lt_of_le hN this
  rw [example_7_2_4a (by
    by_contra h
    simp at h
    rw [h] at hn
    simp at hn
    linarith
  )]
  simp
  field_simp at hn ⊢
  apply lt_of_lt_of_le hn _
  field_simp
  exact mod_cast Nat.lt_two_pow_self.le

theorem Series.example_7_2_4c : example_7_2_4.sum = 1 := by
  exact sum_of_converges example_7_2_4b

noncomputable abbrev Series.example_7_2_4' := mk' (m := 1) (fun n ↦ (2:ℝ)^(n:ℤ))

theorem Series.example_7_2_4'a {N:ℤ} (hN: N ≥ 1) : example_7_2_4'.partial N = (2:ℝ)^(N+1) - 2 := by
  lift N to ℕ using by omega
  induction N with
  | zero=>omega
  | succ N ih=>
    by_cases hN:N=0
    . rw [hN]
      simp [Series.partial]
      norm_num
    specialize ih (by omega)
    simp
    rw [partial_succ _ (by simp),ih,zpow_add₀ (by simp) (N+1)]
    simp
    ring

theorem Series.example_7_2_4'b : example_7_2_4'.diverges := by
  intro h
  choose L hL using h
  unfold convergesTo at hL
  rw [Metric.tendsto_atTop] at hL
  specialize hL 1 (by simp)
  choose N hN using hL
  choose n hn using exists_nat_gt (max 0 (L+2))
  simp at hn
  specialize hN (max N n) (by simp)
  rw [
    example_7_2_4'a (by
      by_contra h
      simp at h
      simp [h.2] at hn
    ),Real.dist_eq,abs_lt
  ] at hN
  set m:=max N n +1
  have hnm:n<m:=by simp [m]
  have:(2:ℝ)^m=2^(m.toNat:ℤ):=by
    simp
    omega
  rw [zpow_natCast] at this
  rw [this] at hN
  have:2^n<(2:ℝ)^m.toNat:=by
    gcongr
    . simp
    omega
  have:=lt_of_le_of_lt (one_add_mul_sub_le_pow (show -1≤(2:ℝ) by linarith) n) this
  norm_num at this
  linarith

/-- Proposition 7.2.5 / Exercise 7.2.2 -/
theorem Series.converges_iff_tail_decay (s:Series) :
    s.converges ↔ ∀ ε > 0, ∃ N ≥ s.m, ∀ p ≥ N, ∀ q ≥ N, |∑ n ∈ Finset.Icc p q, s.seq n| ≤ ε := by
  constructor
  . intro h
    choose L hL using h
    unfold convergesTo at hL
    rw [Metric.tendsto_atTop] at hL
    intro ε hε
    specialize hL (ε/2) (by simp [hε])
    choose N hN using hL
    use max s.m (N+1)
    simp
    intro n hsn hn m hsm hm
    have hn:=hN (n-1) (by simp [hn])
    have hm:=hN m hm.le
    rw [Real.dist_eq] at hn hm
    by_cases hnm:m<n
    . simp [hnm,hε.le]
    simp at hnm
    rw [
      show ∑ n∈Finset.Icc n m,s.seq n=s.partial m-s.partial (n-1) by
        simp [Series.partial]
        rw [
          eq_sub_iff_add_eq,add_comm,
          ←Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro a hl hr
            simp at hl hr
            linarith
          ),
          show Finset.Icc s.m (n-1)∪Finset.Icc n m=Finset.Icc s.m m by
            ext a
            simp
            omega,
        ]
    ]
    grind
  intro htail
  let a:ℕ→ℝ:=fun i↦s.partial (s.m+i)
  have ha:CauchySeq a:=by
    rw [←isCauSeq_iff_cauchySeq]
    intro ε hε
    specialize htail (ε/2) (by simp [hε])
    choose N hN htail using htail
    specialize htail (N+1) (by simp)
    use (N-s.m).toNat
    intro j hj
    simp at hj
    specialize htail (s.m+j) (by omega)
    rw [
      show a j-a (N-s.m).toNat=∑ n∈Finset.Icc (N+1) (s.m+j),s.seq n by
        simp [a,Series.partial,show max (N-s.m) 0=N-s.m by omega]
        rw [
          sub_eq_iff_eq_add,
          ←Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro a har hal
            simp at har hal
            linarith
          ),
          show Finset.Icc (N+1) (s.m+j)∪Finset.Icc s.m N=Finset.Icc s.m (s.m+j) by
            ext a
            simp
            omega,
        ],
    ]
    rw [Real.norm_eq_abs]
    linarith
  choose L hL using cauchySeq_tendsto_of_complete ha
  use L
  simp [convergesTo]
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL ε hε
  choose N hN using hL
  use (N+s.m)
  intro n hn
  specialize hN (n-s.m).toNat (by omega)
  simp [a,show max (n-s.m) 0=n-s.m by omega] at hN
  exact hN

/-- Corollary 7.2.6 (Zero test) / Exercise 7.2.3 -/
theorem Series.decay_of_converges {s:Series} (h: s.converges) :
    Filter.atTop.Tendsto s.seq (nhds 0) := by
  rw [Metric.tendsto_atTop]
  rw [converges_iff_tail_decay] at h
  intro ε hε
  specialize h (ε/2) (by simp [hε])
  choose N hN h using h
  use N
  intro n hn
  simp
  specialize h n hn n hn
  simp at h
  linarith

theorem Series.diverges_of_nodecay {s:Series} (h: ¬ Filter.atTop.Tendsto s.seq (nhds 0)) :
    s.diverges := by
  intro hc
  exact h <|decay_of_converges hc

/-- Example 7.2.7 -/
theorem Series.example_7_2_7 : ((fun _:ℕ ↦ (1:ℝ)):Series).diverges := by
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  specialize h 0.1 (by linarith)
  choose N hN using h
  specialize hN (max 0 N) (by simp)
  simp at hN
  norm_num at hN

theorem Series.example_7_2_7' : ((fun n:ℕ ↦ (-1:ℝ)^n):Series).diverges := by
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  specialize h 0.1 (by linarith)
  choose N hN using h
  specialize hN (max 0 N) (by simp)
  simp at hN
  norm_num at hN

/-- Definition 7.2.8 (Absolute convergence) -/
abbrev Series.abs (s:Series) : Series := mk' (m:=s.m) (fun n ↦ |s.seq n|)

abbrev Series.absConverges (s:Series) : Prop := s.abs.converges

abbrev Series.condConverges (s:Series) : Prop := s.converges ∧ ¬ s.absConverges

/-- Proposition 7.2.9 (Absolute convergence test) / Exercise 7.2.4 -/
theorem Series.converges_of_absConverges {s:Series} (h : s.absConverges) : s.converges := by
  simp [absConverges] at h
  rw [converges_iff_tail_decay] at h ⊢
  intro ε hε
  specialize h ε hε
  choose N hN h using h
  simp at hN
  refine ⟨N,hN,?_⟩
  intro p hp q hq
  specialize h p hp q hq
  simp at h
  rw [
    show ∑ x∈Finset.Icc p q,(if s.m≤x then |s.seq x| else 0)=∑ x∈Finset.Icc p q,|s.seq x| by
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      have:s.m≤x:=by omega
      simp [this],
    abs_le
  ] at h
  exact Finset.abs_sum_le_sum_abs _ _ |>.trans h.2

theorem Series.abs_le {s:Series} (h : s.absConverges) : |s.sum| ≤ s.abs.sum := by
  have hs:=converges_of_absConverges h
  simp [absConverges] at h
  set t:=s.abs
  choose S hS using hs
  choose T hT using h
  rw [sum_of_converges hS,sum_of_converges hT,_root_.abs_le]
  constructor
  . let nt:=mk' (m:=s.m) (fun n↦-t.seq n)
    have hntp(n:ℤ):nt.partial n=-t.partial n:=by
      simp [Series.partial,nt]
      rw [←neg_one_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      simp [hx]
    have hnt:nt.convergesTo (-T):=by
      simp [convergesTo] at hT ⊢
      rw [Metric.tendsto_atTop] at hT ⊢
      intro ε hε
      specialize hT ε hε
      choose N hN using hT
      use N
      intro n hn
      specialize hN n hn
      simp [Real.dist_eq] at hN ⊢
      rw [
        hntp,
        show -t.partial n+T=-(t.partial n-T) by ring,
        abs_neg
      ]
      exact hN
    exact tendsto_le_of_eventuallyLE hnt hS (by
      apply Filter.Eventually.of_forall _
      intro n
      simp [hntp,Series.partial,t]
      rw [
        show ∑ x∈Finset.Icc s.m n,(if s.m≤x then |s.seq x| else 0)=∑ x∈Finset.Icc s.m n,|s.seq x| by
          apply Finset.sum_congr rfl
          intro x hx
          simp at hx
          simp [hx],
        ←neg_le_neg_iff,
        neg_neg
      ]
      apply le_trans _ <|Finset.abs_sum_le_sum_abs _ _
      exact neg_le_abs _
    )
  exact tendsto_le_of_eventuallyLE hS hT (by
    apply Filter.Eventually.of_forall _
    intro n
    simp [Series.partial,t]
    rw [
      show ∑ x∈Finset.Icc s.m n,(if s.m≤x then |s.seq x| else 0)=∑ x∈Finset.Icc s.m n,|s.seq x| by
        apply Finset.sum_congr rfl
        intro x hx
        simp at hx
        simp [hx],
    ]
    apply le_trans _ <|Finset.abs_sum_le_sum_abs _ _
    exact le_abs_self _
  )

/-- Proposition 7.2.12 (Alternating series test) -/
theorem Series.converges_of_alternating {m:ℤ} {a: { n // n ≥ m} → ℝ} (ha: ∀ n, a n ≥ 0)
  (ha': Antitone a) :
    ((mk' (fun n ↦ (-1)^(n:ℤ) * a n)).converges ↔ Filter.atTop.Tendsto a (nhds 0)) := by
  -- This proof is written to follow the structure of the original text.
  constructor
  . intro h; apply decay_of_converges at h
    rw [tendsto_iff_dist_tendsto_zero] at h ⊢
    rw [←Filter.tendsto_comp_val_Ici_atTop (a := m)] at h
    refine h.congr (fun n => ?_)
    simp [n.property]
  intro h
  unfold converges convergesTo
  set b := mk' fun n ↦ (-1) ^ (n:ℤ) * a n
  set S := b.partial
  have claim0 {N:ℤ} (hN: N ≥ m) : S (N+1) = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ := by
    convert b.partial_succ ?_; simp [b, show N+1 ≥ m by grind]; linarith
  have claim1 {N:ℤ} (hN: N ≥ m) : S (N+2) = S N + (-1)^(N+1) * (a ⟨ N+1, by grind ⟩ - a ⟨ N+2, by grind ⟩) := calc
      S (N+2) = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ + (-1)^(N+2) * a ⟨ N+2, by grind ⟩ := by
        simp_rw [←claim0 hN, show N+2=N+1+1 by abel]; apply claim0; linarith
      _ = S N + (-1)^(N+1) * a ⟨ N+1, by grind ⟩ + (-1) * (-1)^(N+1) * a ⟨ N+2, by grind ⟩ := by
        congr; rw [←zpow_one_add₀] <;> grind
      _ = _ := by ring
  have claim2 {N:ℤ} (hN: N ≥ m) (h': Odd N) : S (N+2) ≥ S N := by
    simp [claim1 hN, h'.add_one.neg_one_zpow]; apply ha'; simp
  have claim3 {N:ℤ} (hN: N ≥ m) (h': Even N) : S (N+2) ≤ S N := by
    simp [claim1 hN, h'.add_one.neg_one_zpow]; apply ha'; simp
  have why1 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k) ≤ S N := by
    induction k with
    | zero=>simp
    | succ k ih=>
      simp
      rw [mul_add,←add_assoc,mul_one]
      apply le_trans _ ih
      exact claim3 (show N+2*(k:ℤ)≥m by omega) (by
        choose j hj using h'
        use j+k
        rw [hj]
        ring
      )
  have why2 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k+1) ≥ S N - a ⟨ N+1, by grind ⟩ := by
    specialize claim0 hN
    simp [neg_one_zpow_eq_ite,Int.not_odd_iff_even.mpr h',←sub_eq_add_neg] at claim0
    rw [←claim0,show N+2*k+1=N+1+2*k by ring]
    have hN':=h'.add_one
    set N':=N+1
    induction k with
    | zero=>simp
    | succ k ih=>
      simp
      rw [mul_add,←add_assoc,mul_one]
      apply le_trans ih _
      exact claim2 (show N'+2*k≥m by omega) (by
        choose j hj using hN'
        use j+k
        rw [hj]
        ring
      )
  have why3 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S (N+2*k+1) ≤ S (N+2*k) := by
    simp [S]
    rw [partial_succ _ (by simp [b]; omega)]
    simp [b,show m≤N+2*k+1 by omega,neg_one_zpow_eq_ite,show ¬Odd (N+2*k) by
      simp
      choose j hj using h'
      use j+k
      rw [hj]
      ring
    ]
    exact ha _
  have claim4 {N:ℤ} (hN: N ≥ m) (h': Even N) (k:ℕ) : S N -
 a ⟨ N+1, by grind ⟩ ≤ S (N + 2*k + 1) ∧ S (N + 2*k + 1) ≤ S (N + 2*k) ∧ S (N + 2*k) ≤ S N := ⟨ ge_iff_le.mp (why2 hN h' k), why3 hN h' k, why1 hN h' k ⟩
  have why4 {N n:ℤ} (hN: N ≥ m) (h': Even N) (hn: n ≥ N) : S N - a ⟨ N+1, by grind ⟩ ≤ S n ∧ S n ≤ S N := by
    by_cases h:Even n
    . have:=h'
      choose i hi using this
      choose j hj using h
      have hij:i≤j:=by omega
      rw [show n=N+2*(j-i) by rw [hi,hj]; ring]
      specialize claim4 hN h' (j-i).toNat
      simp [hij] at claim4
      simp [claim4]
      linarith
    simp at h
    have:=h'
    choose i hi using this
    choose j hj using h
    have hij:i≤j:=by omega
    rw [show n=N+2*(j-i)+1 by rw [hi,hj]; ring]
    specialize claim4 hN h' (j-i).toNat
    simp [hij] at claim4
    simp [claim4]
    linarith
  have why5 {ε:ℝ} (hε: ε > 0) : ∃ N, ∀ n ≥ N, ∀ m ≥ N, |S n - S m| ≤ ε := by
    have:Nonempty { n // n ≥ m }:=by
      use m
    rw [Metric.tendsto_atTop] at h
    specialize h ε hε
    choose N hN using h
    have hN':∃ N':ℤ,Even N'∧N'≥N:=by
      by_cases hN:Even N.val
      . use N
      simp at hN
      use N+1
      simp [hN]
    choose N' hN' hNN' using hN'
    use N'
    intro i hi j hj
    have hsi:=why4 (show N'≥m by omega) hN' hi
    have hsj:=why4 (show N'≥m by omega) hN' hj
    apply le_trans (show |S i-S j|≤a ⟨N'+1,by grind⟩ by
      rw [_root_.abs_le]
      constructor
      . linarith
      linarith
    ) _
    specialize hN ⟨N'+1,by grind⟩ (by
      change N≤N'+1
      omega
    )
    simp at hN
    apply le_trans _ hN.le
    exact le_abs_self _
  have : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε; choose N hN using why5 (half_pos hε); use N
    intro n hn; rw [Real.dist_eq]; linarith [hN n hn N (by simp)]
  exact cauchySeq_tendsto_of_complete this

/-- Example 7.2.13 -/
noncomputable abbrev Series.example_7_2_13 : Series := (mk' (m:=1) (fun n ↦ (-1:ℝ)^(n:ℤ) / (n:ℤ)))

theorem Series.example_7_2_13a : example_7_2_13.converges := by
  have:=converges_of_alternating (m:=1) (a:=fun n↦(1:ℝ)/n) (by
    intro n
    simp
    omega
  ) (by
    intro a b hab
    have ha:=a.property
    have hb:=b.property
    simp
    field_simp
    simp [hab]
  ) |>.mpr (by
    have:Nonempty { n:ℤ // n ≥ 1 }:=by
      use 1
    rw [Metric.tendsto_atTop]
    intro ε hε
    choose N hN using exists_nat_gt (1/ε)
    have h1:N≥1:=by
      by_contra
      simp at this
      rw [this] at hN
      simp at hN
      linarith
    use ⟨N,by simp [h1]⟩
    intro n hn
    change (n:ℤ)≥N at hn
    simp
    rw [abs_of_nonneg (by
      simp
      omega
    )]
    have:((n:ℤ):ℝ)>0:=by simp; omega
    field_simp at hN ⊢
    have:(N:ℝ)≤n:=mod_cast hn
    nlinarith
  )
  rw [
    show (mk' fun n↦(-1:ℝ)^(n:ℤ)*(1/n))=example_7_2_13 by
      simp
      congr
  ] at this
  exact this

lemma harmonic_subsubarry(n:ℕ):∑ i∈Finset.Icc (2^n:ℤ) (2^(n+1)-1),(1:ℝ)/i>1/2:=by
  set L:=2^n
  set R:=2^(n+1)
  have hL1:1≤L:=by simp [L]; exact Nat.one_le_two_pow
  have hR1:1≤R:=by simp [R]; exact Nat.one_le_two_pow
  have hRL:R-L=L:=by simp [R,L]; omega
  have hR:R=2*L:=by simp [R,L]; omega
  rw [
    show (1/2:ℝ)=∑ i∈Finset.Icc (L:ℤ) (R-1),(1:ℝ)/R by
      simp [hRL]
      field_simp
      exact_mod_cast hR,
  ]
  apply Finset.sum_lt_sum
  . intro n hn
    simp at hn
    have:0<n:=by omega
    field_simp
    exact_mod_cast hn.2.le
  use L
  simp
  constructor
  . omega
  field_simp
  simp
  omega

lemma Series.harmonic_partial(n:ℕ):(mk' (m:=1) fun n↦(1:ℝ)/n).partial (2^(n+1)-1)>(n+1)/2:=by
  set a:=(mk' (m:=1) fun n↦(1:ℝ)/n)
  induction n with
  | zero=>
    simp [Series.partial,a]
    norm_num
  | succ n ih=>
    simp
    rw [
      show a.partial (2^(n+1+1)-1)=a.partial (2^(n+1)-1)+∑ i∈Finset.Icc (2^(n+1):ℤ) (2^(n+1+1)-1),(1:ℝ)/i by
        simp [Series.partial]
        rw [
          show Finset.Icc a.m (2^(n+1+1)-1)=Finset.Icc a.m (2^(n+1)-1)∪Finset.Icc (2^(n+1)) (2^(n+1+1)-1) by
            ext x
            simp [a]
            omega,
          Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro x hxl hxr
            simp at hxl hxr
            omega
          ),
        ]
        simp
        apply Finset.sum_congr rfl
        intro x hx
        simp at hx
        simp [a]
        have:(2:ℤ)^0<2^(n+1):=by gcongr <;> simp
        simp at this
        omega,
    ]
    have:=harmonic_subsubarry (n+1)
    nlinarith

lemma Series.partial_mono{a:Series} (ha:∀n≥a.m,a.seq n≥0) {n m:ℤ} (hn:a.m≤n) (hnm:n≤m):a.partial n≤a.partial m:=by
  rw [
    show a.partial m=a.partial n+∑ i∈Finset.Icc (n+1) m,a.seq i by
      simp [Series.partial]
      rw [
        show Finset.Icc a.m m=Finset.Icc a.m n∪Finset.Icc (n+1) m by
          ext x
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro x hxl hxr
          simp at hxl hxr
          omega
        )
      ],
  ]
  simp
  apply Finset.sum_nonneg
  intro i hi
  simp at hi
  exact ha _ (by omega)

theorem Series.example_7_2_13b : ¬ example_7_2_13.absConverges := by
  intro h
  simp [absConverges] at h
  rw [
    show example_7_2_13.abs=mk' (m:=1) fun n↦(1:ℝ)/n by
      simp [example_7_2_13]
      ext n
      by_cases hn:1≤n
      . simp [hn]
        rw [neg_one_zpow_eq_ite]
        by_cases h:Even n
        . simp [h]
          omega
        simp [h]
        rw [abs_of_nonpos (by field_simp; simp)]
        field_simp
      simp [hn],
  ] at h
  choose L hL using h
  simp [convergesTo] at hL
  rw [Metric.tendsto_atTop] at hL
  specialize hL 1 (by simp)
  choose N hN using hL
  --n>2*(L+1)
  choose n hn using exists_nat_gt (2*(L+1))
  specialize hN (max N (2^(n+1)-1)) (by simp)
  simp [dist,abs_lt] at hN
  have:=lt_of_lt_of_le (harmonic_partial n) (partial_mono (by
    intro n hn
    simp at hn
    simp [hn]
    omega
  ) (by
    simp
    have:(2:ℤ)^0<2^(n+1):=by gcongr <;> simp
    simp at this
    exact this
  ) (show 2^(n+1)-1≤max N (2^(n+1)-1) by simp))
  simp at this
  have:(n+1)/2<L+1:=by linarith
  field_simp at this
  linarith

theorem Series.example_7_2_13c :  example_7_2_13.condConverges := by
  exact ⟨example_7_2_13a,example_7_2_13b⟩

instance Series.inst_add : Add Series where
  add a b := {
    m := min a.m b.m
    seq n := a.seq n + b.seq n
    vanish n hn := by simp [a.vanish n (by omega), b.vanish n (by omega)]
  }

theorem Series.add_coe (a b: ℕ → ℝ) : (a:Series) + (b:Series) = (fun n ↦ a n + b n) := by
  ext n; rfl
  change (a:Series).seq n + (b:Series).seq n = _
  by_cases h:n ≥ 0 <;> simp [h]

/-- Proposition 7.2.14 (a) (Series laws) / Exercise 7.2.5.  The {name}`convergesTo` form can be more convenient for applications. -/
theorem Series.convergesTo.add {s t:Series} {L M: ℝ} (hs: s.convergesTo L) (ht: t.convergesTo M) :
    (s + t).convergesTo (L + M) := by
  simp [convergesTo] at hs ht ⊢
  rw [Metric.tendsto_atTop] at hs ht ⊢
  intro ε hε
  specialize hs (ε/2) (by simp [hε])
  choose Ns hNs using hs
  specialize ht (ε/2) (by simp [hε])
  choose Nt hNt using ht
  use max (max s.m Ns) (max t.m Nt)
  intro n hn
  simp at hn
  specialize hNs n (by simp [hn])
  specialize hNt n (by simp [hn])
  simp [dist] at hNs hNt ⊢
  rw [
    show (s+t).partial n=s.partial n+t.partial n by
      simp [Series.partial]
      let m:=min s.m t.m
      rw [
        show (s+t).m=m by rfl,
        show ∑ i∈Finset.Icc s.m n,s.seq i=∑ i∈Finset.Icc m n,s.seq i by
          rw [
            show Finset.Icc m n=Finset.Icc m (s.m-1)∪Finset.Icc s.m n by
              ext a
              simp
              omega,
            Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro a hal har
              simp at hal har
              omega
            ),
          ]
          simp
          apply Finset.sum_eq_zero
          intro i hi
          simp at hi
          rw [vanish _ _ hi.2],
        show ∑ i∈Finset.Icc t.m n,t.seq i=∑ i∈Finset.Icc m n,t.seq i by
          rw [
            show Finset.Icc m n=Finset.Icc m (t.m-1)∪Finset.Icc t.m n by
              ext a
              simp
              omega,
            Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro a hal har
              simp at hal har
              omega
            ),
          ]
          simp
          apply Finset.sum_eq_zero
          intro i hi
          simp at hi
          rw [vanish _ _ hi.2],
        ←Finset.sum_add_distrib,
      ]
      apply Finset.sum_congr rfl
      intro i hi
      rfl,
  ]
  have:=abs_add_le (s.partial n-L) (t.partial n-M)
  ring_nf at this ⊢
  linarith

theorem Series.add {s t:Series} (hs: s.converges) (ht: t.converges) :
    (s + t).converges ∧ (s+t).sum = s.sum + t.sum := by
  choose L hL using hs
  have:=sum_of_converges hL
  rw [this]
  choose M hM using ht
  have:=sum_of_converges hM
  rw [this]
  have:=hL.add hM
  constructor
  . use L+M
  exact sum_of_converges this

instance Series.inst.smul : SMul ℝ Series where
  smul c s := {
    m := s.m
    seq n := if n ≥ s.m then c * s.seq n else 0
    vanish := by grind
  }

theorem Series.smul_coe (a: ℕ → ℝ) (c: ℝ) : (c • a:Series) = (fun n ↦ c * a n) := by
  ext n; rfl
  by_cases h:n ≥ 0 <;> simp [h, HSMul.hSMul, SMul.smul]

/-- Proposition 7.2.14 (b) (Series laws) / Exercise 7.2.5.  The {name}`convergesTo` form can be more convenient for applications. -/
theorem Series.convergesTo.smul {s:Series} {L c: ℝ} (hs: s.convergesTo L) :
    (c • s).convergesTo (c * L) := by
  simp [convergesTo] at hs ⊢
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  specialize hs (ε/(|c|+1)) (by simp [hε]; have:=abs_nonneg c; linarith)
  choose Ns hNs using hs
  use (max s.m Ns)
  intro n hn
  simp at hn
  specialize hNs n (by simp [hn])
  simp [dist] at hNs ⊢
  rw [
    show (c•s).partial n=c•s.partial n by
      simp only [Series.partial]
      rw [
        show (c•s).m=s.m by rfl,
        Finset.smul_sum,
      ]
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      change (if i≥s.m then c*s.seq i else 0)=_
      simp [hi],
    smul_eq_mul,
    ←mul_sub,
    abs_mul
  ]
  field_simp at hNs ⊢
  apply lt_of_le_of_lt _ hNs
  have:=abs_nonneg (s.partial n-L)
  linarith

theorem Series.smul {c:ℝ} {s:Series} (hs: s.converges) :
    (c • s).converges ∧ (c • s).sum = c * s.sum := by
  choose L hL using hs
  rw [sum_of_converges hL]
  have:=hL.smul (c:=c)
  constructor
  . use c*L
  exact sum_of_converges this

/-- The corresponding API for subtraction was not in the textbook, but is useful in later sections, so is included here. -/
instance Series.inst_sub : Sub Series where
  sub a b := {
    m := min a.m b.m
    seq n := a.seq n - b.seq n
    vanish n hn := by simp [a.vanish n (by omega), b.vanish n (by omega)]
  }

theorem Series.sub_coe (a b: ℕ → ℝ) : (a:Series) - (b:Series) = (fun n ↦ a n - b n) := by
  ext n; rfl
  change (a:Series).seq n - (b:Series).seq n = _
  by_cases h:n ≥ 0 <;> simp [h]

theorem Series.convergesTo.sub {s t:Series} {L M: ℝ} (hs: s.convergesTo L) (ht: t.convergesTo M) :
    (s - t).convergesTo (L - M) := by
  simp [convergesTo] at hs ht ⊢
  rw [Metric.tendsto_atTop] at hs ht ⊢
  intro ε hε
  specialize hs (ε/2) (by simp [hε])
  choose Ns hNs using hs
  specialize ht (ε/2) (by simp [hε])
  choose Nt hNt using ht
  use max (max s.m Ns) (max t.m Nt)
  intro n hn
  simp at hn
  specialize hNs n (by simp [hn])
  specialize hNt n (by simp [hn])
  simp [dist] at hNs hNt ⊢
  rw [
    show (s-t).partial n=s.partial n-t.partial n by
      simp [Series.partial]
      let m:=min s.m t.m
      rw [
        show (s-t).m=m by rfl,
        show ∑ i∈Finset.Icc s.m n,s.seq i=∑ i∈Finset.Icc m n,s.seq i by
          rw [
            show Finset.Icc m n=Finset.Icc m (s.m-1)∪Finset.Icc s.m n by
              ext a
              simp
              omega,
            Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro a hal har
              simp at hal har
              omega
            ),
          ]
          simp
          apply Finset.sum_eq_zero
          intro i hi
          simp at hi
          rw [vanish _ _ hi.2],
        show ∑ i∈Finset.Icc t.m n,t.seq i=∑ i∈Finset.Icc m n,t.seq i by
          rw [
            show Finset.Icc m n=Finset.Icc m (t.m-1)∪Finset.Icc t.m n by
              ext a
              simp
              omega,
            Finset.sum_union (by
              rw [Finset.disjoint_left]
              intro a hal har
              simp at hal har
              omega
            ),
          ]
          simp
          apply Finset.sum_eq_zero
          intro i hi
          simp at hi
          rw [vanish _ _ hi.2],
        eq_sub_iff_add_eq,
        ←Finset.sum_add_distrib,
      ]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←eq_sub_iff_add_eq]
      rfl,
  ]
  have:=abs_add_le (s.partial n-L) (M-t.partial n)
  ring_nf at this ⊢
  rw [abs_sub_comm] at hNt
  linarith

theorem Series.sub {s t:Series} (hs: s.converges) (ht: t.converges) :
    (s - t).converges ∧ (s-t).sum = s.sum - t.sum := by
  choose L hL using hs
  have:=sum_of_converges hL
  rw [this]
  choose M hM using ht
  have:=sum_of_converges hM
  rw [this]
  have:=hL.sub hM
  constructor
  . use L-M
  exact sum_of_converges this

abbrev Series.from (s:Series) (m₁:ℤ) : Series := mk' (m := max s.m m₁) (fun n ↦ s.seq (n:ℤ))

/-- Proposition 7.2.14 (c) (Series laws) / Exercise 7.2.5 -/
theorem Series.converges_from (s:Series) (k:ℕ) : s.converges ↔ (s.from (s.m+k)).converges := by
  constructor
  . intro h
    choose L hL using h
    use L-s.partial (s.m+k-1)
    simp [convergesTo] at hL ⊢
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    specialize hL ε hε
    choose N hN using hL
    use max (s.m+k) N
    intro n hn
    simp at hn
    specialize hN n hn.2
    simp [dist] at hN ⊢
    rw [
      sub_eq_add_neg,
      neg_sub,
      add_sub,
      show (s.from (s.m+k)).partial n+s.partial (s.m+k-1)=s.partial n by
        simp [Series.partial]
        rw [
          show Finset.Icc s.m n=Finset.Icc s.m (s.m+k-1)∪Finset.Icc (s.m+k) n by
            ext a
            simp
            omega,
          Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro a hal har
            simp at hal har
            omega
          ),
          add_comm,
        ]
        simp
        apply Finset.sum_congr rfl
        intro x hx
        simp at hx
        simp [hx],
    ]
    exact hN
  intro h
  choose L hL using h
  use L+s.partial (s.m+k-1)
  simp [convergesTo] at hL ⊢
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL ε hε
  choose N hN using hL
  use max (s.m+k) N
  intro n hn
  simp at hn
  specialize hN n hn.2
  simp [dist] at hN ⊢
  rw [
    show s.partial n-(L+s.partial (s.m+k-1))=s.partial n-s.partial (s.m+k-1)-L by ring,
    show s.partial n-s.partial (s.m+k-1)=(s.from (s.m+k)).partial n by
      simp [Series.partial]
      rw [
        show Finset.Icc s.m n=Finset.Icc s.m (s.m+k-1)∪Finset.Icc (s.m+k) n by
          ext a
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro a hal har
          simp at hal har
          omega
        ),
        add_comm,
      ]
      simp
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      simp [hx],
  ]
  exact hN

theorem Series.sum_from {s:Series} (k:ℕ) (h: s.converges) :
    s.sum = ∑ n ∈ Finset.Ico s.m (s.m+k), s.seq n + (s.from (s.m+k)).sum := by
  choose L hL using h
  rw [sum_of_converges hL,add_comm,←sub_eq_iff_eq_add]
  symm
  apply sum_of_converges
  simp [convergesTo] at hL ⊢
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  specialize hL ε hε
  choose N hN using hL
  use max (s.m+k) N
  intro n hn
  simp at hn
  specialize hN n hn.2
  simp [dist] at hN ⊢
  rw [
    sub_eq_add_neg,
    neg_sub,
    add_sub,
    show (s.from (s.m+k)).partial n+∑ n∈Finset.Ico s.m (s.m+k),s.seq n=s.partial n by
      simp [Series.partial]
      rw [
        show Finset.Icc s.m n=Finset.Ico s.m (s.m+k)∪Finset.Icc (s.m+k) n by
          ext a
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro a hal har
          simp at hal har
          omega
        ),
        add_comm,
      ]
      simp
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      simp [hx],
  ]
  exact hN

/-- Proposition 7.2.14 (d) (Series laws) / Exercise 7.2.5 -/
theorem Series.shift {s:Series} {x:ℝ} (h: s.convergesTo x) (L:ℤ) :
    (mk' (m := s.m + L) (fun n ↦ s.seq (n - L))).convergesTo x := by
  set t:=(mk' (m := s.m + L) (fun n ↦ s.seq (n - L)))
  have ht:∀n:ℕ,t.partial (s.m+L+n)=s.partial (s.m+n):=by
    intro n
    simp [t,Series.partial]
    induction n with
    | zero=>simp
    | succ n ih=>
      simp
      rw [
        ←add_assoc,
        show Finset.Icc (s.m+L) (s.m+L+n+1)=Finset.Icc (s.m+L) (s.m+L+n)∪Finset.Icc (s.m+L+n+1) (s.m+L+n+1) by
          ext a
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro a hal har
          simp at hal har
          omega
        ),
        ih,
        ←add_assoc,
        show Finset.Icc s.m (s.m+n+1)=Finset.Icc s.m (s.m+n)∪Finset.Icc (s.m+n+1) (s.m+n+1) by
          ext a
          simp
          omega,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro a hal har
          simp at hal har
          omega
        ),
      ]
      simp [show s.m+L≤s.m+L+n+1 by omega]
      ring_nf
  simp [convergesTo] at h ⊢
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  specialize h ε hε
  choose N hN using h
  use (max s.m N)+L
  intro n hn
  simp at hn
  specialize hN (n-L) (by omega)
  simp [dist] at hN ⊢
  have:=ht (n-s.m-L).toNat
  simp [show max (n-s.m-L) 0=n-s.m-L by omega] at this
  ring_nf at this
  rw [this]
  exact hN

/-- Lemma 7.2.15 (telescoping series) / Exercise 7.2.6 -/
theorem Series.telescope {a:ℕ → ℝ} (ha: Filter.atTop.Tendsto a (nhds 0)) :
    ((fun n:ℕ ↦ a n - a (n+1)):Series).convergesTo (a 0) := by
  set b:ℕ→ℝ:=(fun n:ℕ ↦ a n - a (n+1))
  have:∀n:ℕ,(b:Series).partial n=a 0-a (n+1):=by
    intro n
    induction n with
    | zero=>
      simp [Series.partial,b]
    | succ n ih=>
      simp
      rw [partial_succ,ih]
      simp [show 0≤(n+1:ℤ) by omega]
      simp [b]
      change _≥0-1
      omega
  simp [convergesTo]
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  specialize ha ε hε
  choose N hN using ha
  use N
  intro n hn
  lift n to ℕ using by omega
  simp [this]
  specialize hN (n+1) (by omega)
  simp at hN
  exact hN

/-- Exercise 7.2.1 -/
def Series.exercise_7_2_1_convergent :
  Decidable ( (mk' (m := 1) (fun n ↦ (-1:ℝ)^(n:ℤ))).converges ) := by
  -- The first line of this proof should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  specialize h 0.1 (by linarith)
  choose N hN using h
  specialize hN (max 1 N) (by simp)
  simp at hN
  norm_num at hN


end Chapter7
