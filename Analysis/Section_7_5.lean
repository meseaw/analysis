import Mathlib.Tactic
import Analysis.Section_6_4
import Analysis.Section_7_4
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analysis I, Section 7.5: The root and ratio tests

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- The root and ratio tests/

A point that is only implicitly stated in the text is that for the root and ratio tests, the lim inf and lim sup should be interpreted within the extended reals.  The Lean formalizations below make this point more explicit.

-/

namespace Chapter7

open Filter Real EReal

/-- Theorem 7.5.1(a) (Root test).  A technical condition is needed to ensure the limsup is finite. -/
theorem Series.root_test_pos {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) < 1) : s.absConverges := by
    -- This proof is written to follow the structure of the original text.
    set α':EReal := atTop.limsup (fun n ↦ ↑(|s.seq n|^(1/(n:ℝ)):ℝ))
    have hpos : 0 ≤ α' := by
      apply le_limsup_of_frequently_le (Frequently.of_forall _) (by isBoundedDefault)
      intros; positivity
    set α := α'.toReal
    have hαα' : α' = α := by
      symm; apply coe_toReal
      . contrapose! h; simp [h]; exact le_top
      contrapose! hpos; simp [hpos]
    rw [hαα'] at h hpos; norm_cast at h hpos
    set ε := (1-α)/2
    have hε : 0 < ε := by simp [ε]; linarith
    have hε' : α' < (α+ε:ℝ) := by rw [hαα', EReal.coe_lt_coe_iff]; linarith
    have hα : α + ε < 1 := by simp [ε]; linarith
    have hα' : 0 < α + ε := by linarith
    have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
    rw [eventually_atTop] at this
    choose N' hN using this; set N := max N' (max s.m 1)
    have (n:ℤ) (hn: n ≥ N) : |s.seq n| ≤ (α + ε)^n := by
      have : n ≥ N' := by omega
      have npos : 0 < n := by omega
      specialize hN n this
      rw [EReal.coe_lt_coe_iff] at hN
      calc
        _ = (|s.seq n|^(1/(n:ℝ)))^n := by
          rw [←rpow_intCast, ←rpow_mul (by positivity)]
          symm; convert rpow_one _; field_simp
        _ ≤ _ := by
          convert pow_le_pow_left₀ (by positivity) (le_of_lt hN) n.toNat
          all_goals convert zpow_natCast _ _; omega
    set k := (N - s.m).toNat
    have hNk : N = s.m + k := by omega
    have hgeom : (fun n ↦ (α+ε) ^ n : Series).converges := by
      simp [converges_geom_iff, abs_of_pos hα', hα]
    rw [converges_from _ N.toNat] at hgeom
    have : (s.from N).absConverges := by
      apply (converges_of_le _ _ hgeom).1
      . simp; omega
      intro n hn; simp at hn
      have hn' : n ≥ 0 := by omega
      simp [hn.1, hn.2, hn']
      convert this n hn.2; symm; convert zpow_natCast _ _; omega
    unfold absConverges at this ⊢
    rw [converges_from _ k]; convert this; simp; refine ⟨ by omega, ?_ ⟩
    ext n
    by_cases hnm : n ≥ s.m <;> simp [hnm]
    by_cases hn: n ≥ N <;> simp [hn] <;> grind


/-- Theorem 7.5.1(b) (Root test) -/
theorem Series.root_test_neg {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) > 1) : s.diverges := by
    -- This proof is written to follow the structure of the original text.
    apply frequently_lt_of_lt_limsup (by isBoundedDefault) at h
    apply diverges_of_nodecay
    by_contra this; rw [LinearOrderedAddCommGroup.tendsto_nhds] at this; specialize this 1 (by positivity)
    choose n hn hs hs' using (h.and_eventually this).forall_exists_of_atTop 1
    simp at hs'; replace hs' := rpow_lt_one ?_ hs' (?_:0 < 1/(n:ℝ)) <;> try positivity
    rw [show (1:EReal) = (1:ℝ) by simp, EReal.coe_lt_coe_iff] at hs
    linarith

/-- Theorem 7.5.1(c) (Root test) / Exercise 7.5.3 -/
theorem Series.root_test_inconclusive: ∃ s:Series,
  atTop.Tendsto (fun n ↦ |s.seq n|^(1/(n:ℝ))) (nhds 1) ∧ s.diverges := by
  let a:ℕ→ℝ:=fun n↦1
  use a
  constructor
  . rw [Metric.tendsto_atTop]
    intro ε hε
    use 0
    intro n hn
    lift n to ℕ using hn
    simp [a,hε]
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  specialize h 1 (by simp)
  choose N hN using h
  specialize hN (max 0 N) (by simp)
  simp [a] at hN

/-- Lemma 7.5.2 / Exercise 7.5.1 -/
theorem Series.ratio_ineq {c:ℤ → ℝ} (m:ℤ) (hpos: ∀ n ≥ m, c n > 0) :
  atTop.liminf (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) ≤
    atTop.liminf (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.liminf (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.limsup (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑(c (n+1) / c n:ℝ))
    := by
  -- This proof is written to follow the structure of the original text.
  refine ⟨ ?_, liminf_le_limsup ?_ ?_, ?_ ⟩ <;> try isBoundedDefault
  . set L':=liminf (fun n↦((c (n+1)/c n:ℝ):EReal)) .atTop
    by_cases hbot:L'=⊥; . rw [hbot]; simp
    have hL'pos:0≤L':=by
      apply le_liminf_iff (by isBoundedDefault) (by isBoundedDefault) |>.mpr
      intro y hy
      rw [eventually_atTop]
      use m
      intro b hb
      have hpos1 := hpos b hb
      have hpos2 := hpos (b+1) (by omega)
      apply lt_of_lt_of_le hy
      simp
      field_simp
      linarith
    by_cases htop:L'=⊤
    . rw [htop]
      apply top_le_iff.mpr
      simp [L'] at htop
      have:=liminf_le_limsup (f:=atTop) (u:=fun n↦((c (n+1)/c n:ℝ):EReal))
      rw [htop] at this
      have:=top_le_iff.mp this
      have:=tendsto_of_liminf_eq_limsup htop this
      apply Tendsto.liminf_eq
      apply tendsto_nhds_top_iff_real.mpr
      intro M
      rw [tendsto_nhds_top_iff_real] at this
      specialize this (2*M)
      rw [eventually_atTop] at this ⊢
      by_cases hM0:M≤0
      . use m
        intro n hn
        simp
        apply lt_of_le_of_lt hM0
        exact rpow_pos_of_pos (hpos n hn) _
      simp at hM0
      choose m₀ hm₀ using this
      let m':=max m₀ m
      have hm':∀n:ℕ,c (m'+n)≥(2*M)^n*c m':=by
        intro n
        induction n with
        | zero=>simp
        | succ n ih=>
          simp
          rw [←add_assoc,pow_succ]
          specialize hm₀ (m'+n) (by omega)
          specialize hpos (m'+n) (by omega)
          rw [EReal.coe_lt_coe_iff] at hm₀
          field_simp at hm₀
          apply le_trans _ hm₀.le
          field_simp
          exact ih
      -- cn>M^n
      -- cn>2^(n-m)*M^(n-m)*cm>M^n
      -- 2^n>1+n>(2M)^m/cm
      choose n₀ hn₀ using exists_nat_gt ((2*M)^m'/(c m'))
      have:n₀>0:=by
        by_contra
        simp at this
        rw [this] at hn₀
        specialize hpos m' (by simp [m'])
        field_simp at hn₀
        simp at hn₀
        rw [lt_iff_not_ge] at hn₀
        apply hn₀
        exact zpow_nonneg (by simp [hM0.le]) _
      use max m' n₀
      intro n hn
      lift n to ℕ using by omega
      simp at hn
      have:n>0:=by omega
      simp
      have:M^(n:ℝ)<c n:=by
        have:=one_add_mul_sub_le_pow (a:=(2:ℝ)) (by linarith) n
        norm_num at this
        have:n≤(2:ℝ)^n:=by linarith
        have:=(show (n₀:ℝ)≤n by exact_mod_cast hn.2).trans this
        have:=lt_of_lt_of_le hn₀ this
        specialize hpos m' (by simp [m'])
        field_simp at this
        specialize hm' (n-m').toNat
        simp [hn.1,show (2*M)^(n-m').toNat=(2*M)^((n-m').toNat:ℤ) by rw [zpow_natCast],] at hm'
        apply lt_of_lt_of_le _ hm'
        rw [zpow_sub₀ (by linarith)]
        field_simp
        rw [mul_zpow 2 M n,mul_comm (2^(n:ℤ)),mul_assoc]
        simp
        apply mul_lt_mul_iff_right₀ (a:=M^n) (pow_pos hM0 _) |>.mpr
        rw [mul_comm (2^n)]
        exact this
      have:(M^(n:ℝ))^(n:ℝ)⁻¹<(c n)^(n:ℝ)⁻¹:=by gcongr
      rw [←rpow_mul hM0.le,show (n:ℝ)*(n:ℝ)⁻¹=1 by field_simp,rpow_one] at this
      exact this
    set L:=L'.toReal
    have hL':L'=L:=(coe_toReal htop hbot).symm
    have hLpos:0≤L:=by rw [hL'] at hL'pos; norm_cast at hL'pos
    apply le_of_forall_gt_imp_ge_of_dense
    intro y hy
    by_cases hy':y=⊤; . simp [hy']; exact le_top
    have:y=y.toReal:=by symm; apply coe_toReal hy'; contrapose! hy; simp [hy]
    rw [hL',this,EReal.coe_le_coe_iff]
    by_contra h
    simp at h
    set ε:=L-y.toReal
    have hε:0<ε:=by simp [ε,h]
    have hy0:0<y:=by
      by_contra
      simp at this
      have:=lt_of_lt_of_le hy this
      have:=frequently_lt_of_liminf_lt (by isBoundedDefault) this
      choose n hcn hnm using (this.and_eventually (
        show ∀ᶠn:ℤ in atTop,n≥m by
          exact eventually_atTop.mpr ⟨m,fun n hn↦by omega⟩
      )).exists
      simp at hcn
      specialize hpos n hnm
      have:=rpow_pos_of_pos hpos (n:ℝ)⁻¹
      linarith
    replace this:y=(L-ε:ℝ):=by convert this; simp [ε]
    rw [this] at hy hy0
    rw [lt_iff_not_ge] at hy
    apply hy
    rw [show (0:EReal)=(0:ℝ) by simp,EReal.coe_lt_coe_iff] at hy0
    have hε':(L-ε:ℝ)<L':=by rw [hL',EReal.coe_lt_coe_iff]; linarith
    have:=eventually_lt_of_lt_liminf hε'
    rw [eventually_atTop] at this; choose N' hN using this
    set N:=max N' (max m 1)
    have (n:ℤ) (hn:n≥N):c (n+1)/c n>L-ε:=by
      specialize hN n (by omega)
      norm_cast at hN
    set A:=(c N)*(L-ε)^(-N)
    have hA:0<A:=by specialize hpos N (by omega); simp [A,hpos]; exact zpow_pos hy0 _
    have hind(n:ℤ) (hn:n≥N):c n≥A*(L-ε)^n:=by
      have:∀n:ℕ,c (N+n)≥A*(L-ε)^(N+n):=by
        intro n
        induction n with
        | zero=>
          simp [A]
          field_simp
          simp
        | succ n ih=>
          simp
          rw [←add_assoc,zpow_add_one₀ (by linarith)]
          specialize this (N+n) (by simp)
          specialize hpos (N+n) (by omega)
          field_simp at this
          apply le_trans _ this.le
          field_simp
          exact ih
      specialize this (n-N).toNat
      simp [hn] at this
      exact this
    have hroot(n:ℤ) (hn:n≥N):(((c n)^(1/(n:ℝ)):ℝ):EReal)≥(A^(1/(n:ℝ))*(L-ε):ℝ):=by
      rw [ge_iff_le,EReal.coe_le_coe_iff]
      specialize hind n hn
      have:n>0:=by omega
      have:(c n)^(1/n:ℝ)≥(A*(L-ε)^n)^(1/n:ℝ):=by gcongr
      apply le_of_eq_of_le _ this
      symm
      rw [mul_rpow hA.le (zpow_nonneg hy0.le _)]
      field_simp
      rw [
        show (L-ε)^n=(L-ε)^(n:ℝ) by simp,
        ←rpow_mul hy0.le
      ]
      field_simp
      simp
    have:atTop.liminf (fun n:ℤ↦((A^(1/(n:ℝ))*(L-ε):ℝ):EReal))≤atTop.liminf (fun n:ℤ↦(((c n)^(1/(n:ℝ)):ℝ):EReal)):=by
      apply liminf_le_liminf <;> try isBoundedDefault
      rw [eventually_atTop]
      use N
    apply le_trans _ this
    have:=EReal.le_liminf_mul
      (u:=fun n:ℤ↦((A^(1/(n:ℝ)):ℝ):EReal))
      (v:=fun n:ℤ↦(((L-ε):ℝ):EReal))
      (f:=atTop) (by
        apply Eventually.of_forall
        intro n
        simp
        exact rpow_nonneg hA.le _
      ) (by
        apply Eventually.of_forall
        intro n
        simp only [Pi.zero_apply]
        exact_mod_cast hy0.le
      )
    rw [
      show ((fun n ↦ ↑(A ^ (1 / n:ℝ))) * fun n ↦ ((L - ε:ℝ):EReal))=fun n:ℤ↦((A^(1/(n:ℝ))*(L-ε):ℝ):EReal) by
        ext n
        simp,
    ] at this
    apply le_of_eq_of_le _ this
    simp
    symm
    convert one_mul _
    apply Tendsto.liminf_eq
    convert Tendsto.comp (f := fun n:ℤ ↦ (A ^ (n:ℝ)⁻¹)) (g := fun x:ℝ ↦ (x:EReal)) (y := nhds 1) _ _
    . apply continuous_coe_real_ereal.tendsto'; norm_num
    convert Tendsto.comp (f := fun n:ℤ ↦ (n:ℝ)⁻¹) (g := fun x:ℝ ↦ A^x) (y := nhds 0) _ _
    . apply (continuous_const_rpow (by positivity)).tendsto'; simp
    exact tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  set L' := limsup (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) .atTop
  by_cases hL : L' = ⊤; · rw [hL]; exact le_top
  have hL'pos : 0 ≤ L' := by
    apply le_limsup_of_frequently_le'
    rw [frequently_atTop]
    intro N; use max N m, by omega
    have hpos1 := hpos (max N m) (by omega)
    have hpos2 := hpos ((max N m)+1) (by omega)
    positivity
  have why : L' ≠ ⊥ := by
    intro h
    have:L'<0:=by rw [h]; simp
    have:=eventually_lt_of_limsup_lt this
    choose N hN using eventually_atTop.mp this
    specialize hN (max N m) (by simp)
    simp at hN
    have:=hpos (max N m) (by simp)
    have:=hpos (max N m +1) (by omega)
    field_simp at hN
    linarith
  set L := L'.toReal
  have hL' : L' = L := (coe_toReal hL why).symm
  have hLpos : 0 ≤ L := by rw [hL'] at hL'pos; norm_cast at hL'pos
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy' : y = ⊤; · simp [hy']; exact le_top
  have : y = y.toReal := by symm; apply coe_toReal hy'; contrapose! hy; simp [hy]
  rw [this, hL', EReal.coe_lt_coe_iff] at hy
  set ε := y.toReal - L
  have hε : 0 < ε := by grind
  replace this : y = (L+ε:ℝ) := by convert this; simp [ε]
  rw [this]
  have hε' : L' < (L+ε:ℝ) := by rw [hL', EReal.coe_lt_coe_iff]; linarith
  have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
  rw [eventually_atTop] at this; choose N' hN using this
  set N := max N' (max m 1)
  have (n:ℤ) (hn: n ≥ N) : c (n+1) / c n ≤ (L + ε) := by
    have : n ≥ N' := by omega
    have npos : 0 < n := by omega
    specialize hN n this; norm_cast at hN; order
  set A := c N * (L+ε)^(-N)
  have hA : 0 < A := by specialize hpos N (by omega); positivity
  have why2 (n:ℤ) (hn: n ≥ N) : c n ≤ A * (L+ε)^n := by
    have:∀n:ℕ,c (N+n)≤A*(L+ε)^(N+n):=by
      intro n
      induction n with
      | zero=>
        simp [A]
        field_simp
        simp
      | succ n ih=>
        simp
        rw [←add_assoc,zpow_add_one₀ (by linarith)]
        specialize this (N+n) (by simp)
        specialize hpos (N+n) (by omega)
        field_simp at this
        apply this.trans
        field_simp
        exact ih
    specialize this (n-N).toNat
    simp [hn] at this
    exact this
  have why2_root (n:ℤ) (hn: n ≥ N) : (((c n)^(1/(n:ℝ)):ℝ):EReal) ≤ (A^(1/(n:ℝ)) * (L+ε):ℝ) := by
    rw [EReal.coe_le_coe_iff]
    have hn' : n > 0 := by omega
    calc
      _ ≤ (A * (L+ε)^n)^(1/(n:ℝ)) := by
        apply_rules [rpow_le_rpow, le_of_lt (hpos n _)]; omega; positivity
      _ = A^(1/(n:ℝ)) * ((L+ε)^n)^(1/(n:ℝ)) := mul_rpow (by positivity) (by positivity)
      _ = _ := by
        congr
        rw [←rpow_intCast, ←rpow_mul (by positivity)]
        convert rpow_one _
        field_simp
  calc
    _ ≤ atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)) * (L+ε):ℝ):EReal)) := by
      apply limsup_le_limsup <;> try isBoundedDefault
      unfold EventuallyLE; rw [eventually_atTop]
      use N
    _ ≤ (atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)):ℝ):EReal))) * (atTop.limsup (fun n:ℤ ↦ ((L+ε:ℝ):EReal))) := by
      convert EReal.limsup_mul_le _ _ _ _ with n
      . rfl
      . apply Frequently.of_forall; intros; positivity
      . apply Eventually.of_forall; simp; positivity
      . simp [-coe_add]
      simp [-coe_add]; grind
    _ = (L+ε:ℝ) := by
      simp; convert one_mul _
      apply Tendsto.limsup_eq
      convert Tendsto.comp (f := fun n:ℤ ↦ (A ^ (n:ℝ)⁻¹)) (g := fun x:ℝ ↦ (x:EReal)) (y := nhds 1) _ _
      . apply continuous_coe_real_ereal.tendsto'; norm_num
      convert Tendsto.comp (f := fun n:ℤ ↦ (n:ℝ)⁻¹) (g := fun x:ℝ ↦ A^x) (y := nhds 0) _ _
      . apply (continuous_const_rpow (by positivity)).tendsto'; simp
      exact tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop

/-- Corollary 7.5.3 (Ratio test, convergence). -/
theorem Series.ratio_test_pos {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.limsup (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) < 1) : s.absConverges := by
    apply Series.root_test_pos (lt_of_le_of_lt _ h)
    convert (ratio_ineq s.m _).2.2
    convert hnon using 1 with n
    simp

/-- Corollary 7.5.3 (Ratio test, divergence). -/
theorem Series.ratio_test_neg {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.liminf (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) > 1) : s.diverges := by
    apply Series.root_test_neg (lt_of_lt_of_le h _)
    convert (ratio_ineq s.m _).1.trans (ratio_ineq s.m _).2.1 with n; rfl
    all_goals convert hnon using 1 with n; simp

/-- Corollary 7.5.3(i) (Ratio test inconclusive, diverges) / Exercise 7.5.3 -/
theorem Series.ratio_test_inconclusive: ∃ s:Series, (∀ n ≥ s.m, s.seq n ≠ 0) ∧
  atTop.Tendsto (fun n ↦ |s.seq (n+1)| / |s.seq n|) (nhds 1) ∧ s.diverges := by
  let a:ℕ→ℝ:=fun n↦1
  use a
  constructor
  . intro n hn
    simp at hn
    lift n to ℕ using hn
    simp [a]
  constructor
  . rw [Metric.tendsto_atTop]
    intro ε hε
    use 0
    intro n hn
    lift n to ℕ using hn
    simp [a,show 0≤(n+1:ℤ) by omega,hε]
  apply diverges_of_nodecay
  intro h
  rw [Metric.tendsto_atTop] at h
  specialize h 1 (by simp)
  choose N hN using h
  specialize hN (max 0 N) (by simp)
  simp [a] at hN

/-- Corollary 7.5.3(ii) (Ratio test inconclusive, absConverges) / Exercise 7.5.3 -/
theorem Series.ratio_test_inconclusive' : ∃ s:Series, (∀ n ≥ s.m, s.seq n ≠ 0) ∧
  atTop.Tendsto (fun n ↦ |s.seq (n+1)| / |s.seq n|) (nhds 1) ∧ s.absConverges := by
  have ha:=zeta_2_converges
  set a:ℕ→ℝ:=fun n↦1/(n+1)^2
  use a
  simp [absConverges]
  rw [
    show (a:Series).abs=a by
      ext n
      . rfl
      by_cases hn:0≤n
      . lift n to ℕ using hn
        simp [a]
      simp [hn],
  ]
  constructor
  . intro n hn
    lift n to ℕ using hn
    simp [a]
    linarith
  refine ⟨?_,ha⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  --(n/(n+1))^2≥1-2*(1/(n+1))>1-ε 2*(1/(n+1))<ε n+1>2/ε
  choose N hN using exists_nat_gt (2/ε)
  use N
  intro n hn
  lift n to ℕ using by omega
  simp [show 0≤(n+1:ℤ) by omega,a,dist,abs_lt]
  constructor
  . field_simp
    have:=one_add_mul_sub_le_pow (show (-1:ℝ)≤(n+1)/(n+1+1) by field_simp; linarith) 2
    rw [
      show (n+1:ℝ)/(n+1+1)-1=-1/(n+1+1) by field_simp; ring,
    ] at this
    simp at this
    field_simp at this ⊢
    rw [show (n+1+1+-2:ℝ)=n by ring] at this
    rw [add_comm ((n+1+1:ℝ)^2*ε),←sub_lt_iff_lt_add]
    apply lt_of_lt_of_le _ this
    rw [
      show (n+1+1:ℝ)^2-(n+1+1:ℝ)^2*ε=(n+1+1:ℝ)*(n+1+1)*(1-ε) by ring,
    ]
    field_simp
    have:1-ε<(n/(n+1+1):ℝ):=by
      rw [sub_lt_iff_lt_add,add_comm,←sub_lt_iff_lt_add,
        show 1-(n/(n+1+1):ℝ)=2/(n+1+1) by field_simp; ring,
      ]
      field_simp at hN ⊢
      apply lt_of_lt_of_le hN _
      field_simp
      have:(N:ℝ)≤n:=mod_cast hn
      linarith
    field_simp at this ⊢
    exact this
  rw [sub_lt_iff_lt_add]
  apply lt_of_le_of_lt _ (show 1<ε+1 by linarith)
  field_simp
  gcongr
  linarith

/-- Proposition 7.5.4 -/
theorem Series.root_self_converges : atTop.Tendsto (fun (n:ℕ) ↦ (n:ℝ)^(1 / (n:ℝ))) (nhds 1) := by
  set a:ℤ→ℝ:=fun n↦n
  have ha:=ratio_ineq (c:=a) 1 (by
    intro n hn
    lift n to ℕ using by omega
    simp [a]
    omega
  )
  have:atTop.Tendsto (fun n↦(a (n+1))/(a n)) (nhds 1):=by
    rw [Metric.tendsto_atTop]
    intro ε hε
    choose N hN using exists_nat_gt (1/ε)
    have h0:N>0:=by
      by_contra
      simp at this
      rw [this] at hN
      field_simp at hN
      simp at hN
      linarith
    use N
    intro n hn
    have:n>0:=by omega
    lift n to ℕ using this.le
    have:(n:ℝ)>0:=mod_cast this
    simp [dist,a]
    rw [show (n+1:ℝ)/n-1=1/n by field_simp; ring,abs_of_nonneg (by positivity)]
    field_simp at hN ⊢
    apply lt_of_lt_of_le hN
    field_simp
    simp at hn
    simp [hn]
  have:=EReal.tendsto_coe.mpr this
  simp at this
  rw [
    this.liminf_eq,
    this.limsup_eq,
  ] at ha
  have hinf:=le_antisymm (ha.2.1.trans ha.2.2) ha.1
  have hsup:=le_antisymm ha.2.2 (ha.1.trans ha.2.1)
  apply EReal.tendsto_coe.mp
  simp only [coe_one]
  have:=tendsto_of_liminf_eq_limsup hinf hsup
  simpa [Series.seq] using
    this.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop atTop)

/-- Exercise 7.5.2 -/
theorem Series.poly_mul_geom_converges {x:ℝ} (hx: |x|<1) (q:ℝ) : (fun n:ℕ ↦ (n:ℝ)^q * x^n : Series).converges
  ∧ atTop.Tendsto (fun n:ℕ ↦ (n:ℝ)^q * x^n) (nhds 0) := by
  set a:=(fun n:ℕ ↦ (n:ℝ)^q * x^n)
  have ha:=root_test_pos (s:=a) (by
    have:|x|<(1:EReal):=mod_cast hx
    apply lt_of_eq_of_lt _ this
    apply Tendsto.limsup_eq
    apply tendsto_coe.mpr
    have:=root_self_converges.rpow_const (p:=q) (by simp)
    have:=this.mul_const |x|
    simp at this
    rw [Metric.tendsto_atTop] at this ⊢
    intro ε hε
    specialize this ε hε
    choose N hN using this
    use max 1 N
    intro n hn
    lift n to ℕ using by omega
    simp at hn
    have:n>0:=by omega
    have:(n:ℝ)>0:=mod_cast this
    specialize hN n hn.2
    simp [a]
    rw [
      show ((|↑n ^ q| * |x| ^ n) ^ (↑n:ℝ)⁻¹)=((↑n ^ (↑n:ℝ)⁻¹) ^ q * |x|) by
        rw [
          mul_rpow (by simp) (by simp),
          show |x|^n=|x|^(n:ℝ) by simp,
          ←rpow_mul (by simp),
          show (n:ℝ)*(n:ℝ)⁻¹=1 by field_simp,
          rpow_one,
        ]
        simp
        left
        rw [
          abs_of_nonneg (by positivity),
          ←rpow_mul this.le,
          ←rpow_mul this.le,
          mul_comm
        ],
    ]
    exact hN
  )
  refine ⟨converges_of_absConverges ha,?_⟩
  have:=decay_of_converges (converges_of_absConverges ha)
  simp at this
  simpa using this.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop atTop)

/-- Theorem 7.5.1 (Root test) / Exercise 7.5.3 -/
theorem Series.root_test_inconclusive' : ∃ s:Series,
  atTop.Tendsto (fun n ↦ |s.seq n|^(1/(n:ℝ))) (nhds 1) ∧ s.absConverges := by
  choose s hnz h1 hs using ratio_test_inconclusive'
  refine ⟨s,?_,hs⟩
  set a:ℤ→ℝ:=fun n↦|s.seq n|
  have ha:=ratio_ineq (c:=a) s.m (by
    intro n hn
    specialize hnz n hn
    simp [a,hnz]
  )
  rw [
    show (fun n↦|s.seq (n+1)|/|s.seq n|)=fun n↦(a (n+1))/a n by
      ext n
      simp [a],
  ] at h1
  rw [
    show (fun n↦|s.seq n|^(1/n:ℝ))=fun n↦(a n)^(1/n:ℝ) by
      ext n
      simp [a],
  ]
  have:=EReal.tendsto_coe.mpr h1
  rw [
    this.liminf_eq,
    this.limsup_eq
  ] at ha
  have hinf:=le_antisymm (ha.2.1.trans ha.2.2) ha.1
  have hsup:=le_antisymm ha.2.2 (ha.1.trans ha.2.1)
  apply EReal.tendsto_coe.mp
  exact tendsto_of_liminf_eq_limsup hinf hsup

end Chapter7
