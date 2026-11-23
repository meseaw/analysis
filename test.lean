import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Darboux
open scoped Topology

theorem convexOn_Icc_continuousOn
  {a b:ℝ}
  {f:ℝ→ℝ}
  (hab:a<b)
  (hcvx:ConvexOn ℝ (Set.Ioo a b) f):
    ContinuousOn f (Set.Ioo a b):=by
  sorry

theorem test
  (f:ℝ→ℝ)
  (hfpos:∀x:ℝ,0≤x→0<f x)
  (hdf:∀x:ℝ,0≤x→DifferentiableAt ℝ f x)
  (hd2f:∀x:ℝ,0≤x→DifferentiableAt ℝ (deriv f) x)
  (hdfz:deriv f 0=0)
  (hdec:AntitoneOn f (Set.Ici (0:ℝ))):
    ∃x:ℝ,0<x∧deriv (deriv f) x=0:=by

  by_contra h

  have hd2fnz:∀x:ℝ,0<x→deriv (deriv f) x≠0:=by
    intro x hx hd2fz
    exact h ⟨x,hx,hd2fz⟩

  have hd2fporn:
    (∀x:ℝ,0<x→deriv (deriv f) x<0)∨
    (∀x:ℝ,0<x→deriv (deriv f) x>0):=by
    by_contra hd2fpandn
    push_neg at hd2fpandn
    rcases hd2fpandn with⟨hd2fgeqz,hd2fleqz⟩
    rcases hd2fgeqz with⟨x,hx,hd2fxgeqz⟩
    rcases hd2fleqz with⟨y,hy,hd2fyleqz⟩

    have hd2fxpos:deriv (deriv f) x>0:=by
      have hd2fxnz:=hd2fnz x hx
      exact lt_of_le_of_ne hd2fxgeqz (Ne.symm hd2fxnz)

    have hd2fyneg:deriv (deriv f) y<0:=by
      have hd2fynz:=hd2fnz y hy
      exact lt_of_le_of_ne hd2fyleqz hd2fynz

    have hxy:x≠y:=by
      intro hxy
      subst y
      linarith

    rcases lt_or_gt_of_ne hxy with hxlty|hyltx
    . have hd2feqz:
      (0:ℝ)∈deriv (deriv f) '' Set.Ioo x y:=by
        apply exists_hasDerivWithinAt_eq_of_lt_of_gt hxlty.le
        . intro z hz
          have hzpos:0<z:=lt_of_lt_of_le hx hz.1
          exact (hd2f z hzpos.le).hasDerivAt.hasDerivWithinAt
        . exact hd2fxpos
        . exact hd2fyneg

      rcases hd2feqz with ⟨z,hz,hd2fz⟩
      have hzpos:0<z:=lt_of_lt_of_le hx hz.1.le
      exact h ⟨z,hzpos,hd2fz⟩

    . have hd2feqz:
      (0:ℝ)∈deriv (deriv f) '' Set.Ioo y x:=by
        apply exists_hasDerivWithinAt_eq_of_gt_of_lt hyltx.le
        . intro z hz
          have hzpos:0<z:=lt_of_lt_of_le hy hz.1
          exact (hd2f z hzpos.le).hasDerivAt.hasDerivWithinAt
        . exact hd2fyneg
        . exact hd2fxpos

      rcases hd2feqz with ⟨z,hz,hd2fz⟩
      have hzpos:0<z:=lt_of_lt_of_le hy hz.1.le
      exact h ⟨z,hzpos,hd2fz⟩

  rcases hd2fporn with hd2fneg|hd2fpos
  . have hdfdec:∀a b:ℝ,0≤a→a<b→deriv f b<deriv f a:=by
      intro a b ha hab

      have hcon:ContinuousOn (deriv f) (Set.Icc a b):=by
        intro x hx
        exact (hd2f x (le_trans ha hx.1)).continuousAt.continuousWithinAt

      have hdon:DifferentiableOn ℝ (deriv f) (Set.Ioo a b):=by
        intro x hx
        exact (hd2f x (lt_of_le_of_lt ha hx.1).le).differentiableWithinAt

      obtain ⟨ξ,hξ,hd2fξ⟩:=
        exists_deriv_eq_slope
          (f:=deriv f)
          hab
          hcon
          hdon

      have hξneg:deriv (deriv f) ξ<0:=
        hd2fneg ξ (lt_of_le_of_lt ha hξ.1)

      have hslope:(deriv f b-deriv f a)/(b-a)<0:=by
        rw [← hd2fξ]
        exact hξneg

      have hdfba:deriv f b<deriv f a:=by
        rcases (div_neg_iff.mp hslope) with hpn|hnp
        . linarith
        . linarith

      exact hdfba

    have hfeqz:∃x:ℝ,0<x∧f x<0:=by
      have hdf1neg:deriv f 1<0:=by
        have hdf10:deriv f 1<deriv f 0:=by
          apply hdfdec 0 1 (by norm_num) (by norm_num)
        simpa [hdfz] using hdf10

      let c:ℝ:=deriv f 1
      have hnegc:0<(-1*c):=by
        nlinarith
      have hcnz:c≠0:=by
        nlinarith

      let N:ℝ:=(f 1)/(-1*c) + 1
      have hN:1<N:=by
        have hf1:0<f 1:=hfpos 1 (by norm_num)
        have:0<(f 1)/(-1*c):=div_pos hf1 hnegc
        dsimp [N]
        linarith

      have hcon:ContinuousOn f (Set.Icc 1 N):=by
        intro x hx
        exact (hdf x (le_trans (by norm_num) hx.1)).continuousAt.continuousWithinAt

      have hdon:DifferentiableOn ℝ f (Set.Ioo 1 N):=by
        intro x hx
        exact (hdf x (le_trans (by norm_num) hx.1.le)).differentiableWithinAt

      obtain ⟨ξ,hξ,hdfξ⟩:=
        exists_deriv_eq_slope
          f
          hN
          hcon
          hdon

      have hdfξc:deriv f ξ<c:=by
        simpa[c] using hdfdec 1 ξ (by norm_num) hξ.1

      have hslope:(f N-f 1)/(N-1)<c:=by
        rw [← hdfξ]
        exact hdfξc

      have hfN1:f N-f 1<c*(N-1):=by
        exact (div_lt_iff₀ (sub_pos.mpr hN)).mp hslope

      have hcN:c*(N-1)=-f 1:=by
        dsimp[N]
        field_simp
        ring

      have hfNneg:f N<0:=by
        rw[hcN] at hfN1
        linarith

      exact ⟨N,by linarith,hfNneg⟩

    rcases hfeqz with ⟨x,hx,hfxneg⟩
    have hfxpos:0<f x:=hfpos x (le_of_lt hx)
    linarith

  . have hdfpos:∀δ:ℝ,0<δ→deriv f δ>0:=by
      intro δ hδ

      have hcon:ContinuousOn (deriv f) (Set.Icc 0 δ):=by
        intro x hx
        exact (hd2f x hx.1).continuousAt.continuousWithinAt

      have hdon:DifferentiableOn ℝ (deriv f) (Set.Ioo 0 δ):=by
        intro x hx
        exact (hd2f x (le_of_lt hx.1)).differentiableWithinAt

      obtain ⟨ξ,hξ,hd2fξ⟩:=
        exists_deriv_eq_slope
          (f:=deriv f)
          hδ
          hcon
          hdon

      have hξpos:0<deriv (deriv f) ξ:=
        hd2fpos ξ hξ.1

      have hslope:0<(deriv f δ-deriv f 0)/(δ-0):=by
        rw [← hd2fξ]
        exact hξpos

      rw [hdfz] at hslope

      have hslope':0<deriv f δ/δ:=by
        simpa using hslope

      have hdfδpos:deriv f δ>0:=by
        rcases (div_pos_iff.mp hslope') with hpp|hnn
        . exact hpp.1
        . linarith

      exact hdfδpos

    have hdf1pos:deriv f 1>0:=hdfpos 1 (by norm_num)

    have hlim:=(hdf 1 (by norm_num)).hasDerivAt.tendsto_slope_zero_right

    have hlimle :∀ᶠt:ℝ in 𝓝[>] 0,t⁻¹*(f (1+t) - f 1)≤0:=by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos:0<t:=ht
      have hdecat1:f (1+t) ≤ f 1:=by
        apply hdec
        · norm_num
        · exact le_of_lt (add_pos_of_pos_of_nonneg (by norm_num) htpos.le)
        · exact le_add_of_nonneg_right htpos.le

      have hdf1le:f (1+t)-f 1≤0:=
        sub_nonpos.mpr hdecat1

      exact mul_nonpos_of_nonneg_of_nonpos
        (le_of_lt (inv_pos.mpr ht))
        hdf1le

    have hdf1nonpos : deriv f 1 ≤ 0 := by
      exact le_of_tendsto hlim hlimle

    exact False.elim ((not_lt_of_ge hdf1nonpos) hdf1pos)
