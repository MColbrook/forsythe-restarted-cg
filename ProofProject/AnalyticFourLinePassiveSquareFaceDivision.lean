module

public import ProofProject.AnalyticMonicQuadraticDivisionLaw
public import ProofProject.PuncturedLinearAmplitudeExtension

@[expose] public section


/-!
# Passive-square cancellation on a four-line horizontal face

At a two-support-loss corner the exact root increment first gives only
`p^2 f = 0` on the horizontal/current-normal zero set, where `p` is the
remaining signed amplitude. The current normal is a nontrivial analytic
row of the two four-line generators. Monic-quadratic division makes the
quotient by that normal free of rank two over the passive variables; the
passive coordinate is therefore cancellable. This module gives
that argument in the function-level form used by the actual-primary colon.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

private abbrev FourLineFace :=
  AnalyticFourLineHorizontalFaceSource (P := ℝ)

private abbrev FourLineBase :=
  AnalyticFourLineHorizontalFaceBase ℝ

/-- The passive scalar coordinate in the face base `(p,c,d)`. -/
private noncomputable def fourLineFacePassive : FourLineBase →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)

@[simp]
private theorem fourLineFacePassive_apply (x : FourLineBase) :
    fourLineFacePassive x = x.1.1 := rfl

/-- Division by the normalized variable four-line quadratic remains valid
when its zero-set hypothesis is initially known only after multiplication
by the square of the free passive coordinate. -/
private theorem exists_analyticAt_divide_fourLineHorizontalFace_primaryNormalized_of_passive_sq
    (f t : FourLineFace → ℝ)
    (hf : AnalyticAt ℝ f 0) (ht : AnalyticAt ℝ t 0)
    (hproduct : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFacePrimaryGenerator x +
          t x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 →
        x.1.1.1 ^ 2 * f x = 0) :
    ∃ q : FourLineFace → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x =
          (analyticFourLineHorizontalFacePrimaryGenerator x +
            t x * analyticFourLineHorizontalFaceOppositeGenerator x) * q x := by
  obtain ⟨q, r0, r1, hq, hr0, hr1, hdecomp⟩ :=
    proved_analyticFourLineMonicQuadraticDivisionLawFor_real f t hf ht
  let R0 : FourLineBase → ℝ := fun u ↦ u.1.1 ^ 2 * r0 u
  let R1 : FourLineBase → ℝ := fun u ↦ u.1.1 ^ 2 * r1 u
  have hamp : AnalyticAt ℝ (fun u : FourLineBase ↦ u.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hR0 : AnalyticAt ℝ R0 0 := (hamp.pow 2).mul hr0
  have hR1 : AnalyticAt ℝ R1 0 := (hamp.pow 2).mul hr1
  have hremProduct : ∀ᶠ x in nhds (0 : FourLineFace),
      analyticFourLineVariableQuadratic t x = 0 →
        R0 x.1 + x.2 * R1 x.1 = 0 := by
    filter_upwards [hproduct, hdecomp] with x hp hd
    intro hnormal
    have hnormal' :
        analyticFourLineHorizontalFacePrimaryGenerator x +
            t x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 := by
      simpa only [analyticFourLineVariableQuadratic_eq_faceGenerators] using
        hnormal
    have hmul := hp hnormal'
    rw [hd, hnormal, zero_mul, zero_add] at hmul
    dsimp only [R0, R1]
    calc
      x.1.1.1 ^ 2 * r0 x.1 +
          x.2 * (x.1.1.1 ^ 2 * r1 x.1) =
          x.1.1.1 ^ 2 * (r0 x.1 + x.2 * r1 x.1) := by ring
      _ = 0 := hmul
  obtain ⟨hR0zero, hR1zero⟩ :=
    eventually_affine_remainder_coefficients_zero_of_variableQuadratic_zero
      t R0 R1 ht hR0 hR1 hremProduct
  let e : FourLineBase := ((1, 0), 0)
  have he : fourLineFacePassive e = 1 := by rfl
  have hr0Continuous : ∀ᶠ u in nhds (0 : FourLineBase),
      ContinuousAt r0 u :=
    hr0.eventually_continuousAt
  have hr1Continuous : ∀ᶠ u in nhds (0 : FourLineBase),
      ContinuousAt r1 u :=
    hr1.eventually_continuousAt
  have hr0Punctured : ∀ᶠ u in nhds (0 : FourLineBase),
      fourLineFacePassive u ≠ 0 → r0 u = 0 := by
    filter_upwards [hR0zero] with u hu
    intro hampNe
    change u.1.1 ^ 2 * r0 u = 0 at hu
    exact (mul_eq_zero.mp hu).resolve_left
      (pow_ne_zero 2 (by simpa only [fourLineFacePassive_apply] using hampNe))
  have hr1Punctured : ∀ᶠ u in nhds (0 : FourLineBase),
      fourLineFacePassive u ≠ 0 → r1 u = 0 := by
    filter_upwards [hR1zero] with u hu
    intro hampNe
    change u.1.1 ^ 2 * r1 u = 0 at hu
    exact (mul_eq_zero.mp hu).resolve_left
      (pow_ne_zero 2 (by simpa only [fourLineFacePassive_apply] using hampNe))
  have hr0zero : ∀ᶠ u in nhds (0 : FourLineBase), r0 u = 0 :=
    eventually_eq_zero_of_eventually_eq_zero_of_linear_punctured
      r0 fourLineFacePassive e he hr0Continuous hr0Punctured
  have hr1zero : ∀ᶠ u in nhds (0 : FourLineBase), r1 u = 0 :=
    eventually_eq_zero_of_eventually_eq_zero_of_linear_punctured
      r1 fourLineFacePassive e he hr1Continuous hr1Punctured
  have hfstT : Tendsto (fun x : FourLineFace ↦ x.1)
      (nhds 0) (nhds 0) := by
    exact continuousAt_fst.tendsto
  have hr0full := hfstT.eventually hr0zero
  have hr1full := hfstT.eventually hr1zero
  refine ⟨q, hq, ?_⟩
  filter_upwards [hdecomp, hr0full, hr1full] with x hx h0 h1
  rw [hx, h0, h1, mul_zero, add_zero]
  simpa only [analyticFourLineVariableQuadratic_eq_faceGenerators, add_zero]

/-- Reflected normalized division.  The four-line involution fixes the
passive scalar and exchanges the two quadratic generators up to a sign. -/
private theorem exists_analyticAt_divide_fourLineHorizontalFace_oppositeNormalized_of_passive_sq
    (f t : FourLineFace → ℝ)
    (hf : AnalyticAt ℝ f 0) (ht : AnalyticAt ℝ t 0)
    (hproduct : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFaceOppositeGenerator x +
          t x * analyticFourLineHorizontalFacePrimaryGenerator x = 0 →
        x.1.1.1 ^ 2 * f x = 0) :
    ∃ q : FourLineFace → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x =
          (analyticFourLineHorizontalFaceOppositeGenerator x +
            t x * analyticFourLineHorizontalFacePrimaryGenerator x) * q x := by
  let e := analyticFourLineHorizontalFacePairSwapLinearEquiv (P := ℝ)
  let f' := f ∘ e.symm
  let t' := t ∘ e.symm
  have hf' : AnalyticAt ℝ f' 0 := by
    have hout : AnalyticAt ℝ f (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using hf
    exact hout.comp (e.symm.analyticAt 0)
  have ht' : AnalyticAt ℝ t' 0 := by
    have hout : AnalyticAt ℝ t (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using ht
    exact hout.comp (e.symm.analyticAt 0)
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hproduct' : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFacePrimaryGenerator x +
          t' x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 →
        x.1.1.1 ^ 2 * f' x = 0 := by
    have hpull := heT.eventually hproduct
    filter_upwards [hpull] with x hx
    intro hnormal
    apply hx
    have hg :=
      analyticFourLineHorizontalFacePrimaryGenerator_pairSwap (e.symm x)
    have hh :=
      analyticFourLineHorizontalFaceOppositeGenerator_pairSwap (e.symm x)
    rw [e.apply_symm_apply] at hg hh
    dsimp only [t', Function.comp_apply] at hnormal
    rw [hg, hh] at hnormal
    linarith
  obtain ⟨q', hq', hdiv'⟩ :=
    exists_analyticAt_divide_fourLineHorizontalFace_primaryNormalized_of_passive_sq
      f' t' hf' ht' hproduct'
  let q : FourLineFace → ℝ := fun x ↦ -q' (e x)
  have hq : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ q' (e 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using hq'
    exact (hout.comp (e.analyticAt 0)).neg
  have heForwardT : Tendsto e (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.continuousAt.tendsto : Tendsto e (nhds 0) (nhds (e 0)))
  refine ⟨q, hq, ?_⟩
  have hpull := heForwardT.eventually hdiv'
  filter_upwards [hpull] with x hx
  dsimp only [f', t', q, Function.comp_apply] at hx ⊢
  rw [e.symm_apply_apply] at hx
  rw [analyticFourLineHorizontalFacePrimaryGenerator_pairSwap,
    analyticFourLineHorizontalFaceOppositeGenerator_pairSwap] at hx
  linarith

/-- A nontrivial analytic row of the two four-line generators divides any
analytic function whose passive-square multiple vanishes on its zero germ. -/
private theorem exists_analyticAt_divide_fourLineHorizontalFace_row_of_passive_sq
    (f z a b : FourLineFace → ℝ)
    (hf : AnalyticAt ℝ f 0) (_hz : AnalyticAt ℝ z 0)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hzEq : ∀ᶠ x in nhds 0,
      z x = a x * analyticFourLineHorizontalFacePrimaryGenerator x +
        b x * analyticFourLineHorizontalFaceOppositeGenerator x)
    (hrow : a 0 ≠ 0 ∨ b 0 ≠ 0)
    (hproduct : ∀ᶠ x in nhds 0,
      z x = 0 → x.1.1.1 ^ 2 * f x = 0) :
    ∃ q : FourLineFace → ℝ,
      AnalyticAt ℝ q 0 ∧ ∀ᶠ x in nhds 0, f x = z x * q x := by
  rcases hrow with ha0 | hb0
  · let ainv : FourLineFace → ℝ := a⁻¹
    let t := b * ainv
    let normal := fun x ↦
      analyticFourLineHorizontalFacePrimaryGenerator x +
        t x * analyticFourLineHorizontalFaceOppositeGenerator x
    have hainv : AnalyticAt ℝ ainv 0 := ha.inv ha0
    have ht : AnalyticAt ℝ t 0 := hb.mul hainv
    have haNe : ∀ᶠ x in nhds 0, a x ≠ 0 :=
      ha.continuousAt.tendsto.eventually (eventually_ne_nhds ha0)
    have hznormal : ∀ᶠ x in nhds 0, z x = a x * normal x := by
      filter_upwards [hzEq, haNe] with x hx hax
      rw [hx]
      dsimp only [normal, t, ainv, Pi.mul_apply, Pi.inv_apply]
      field_simp
      <;> ring
    have hnormalProduct : ∀ᶠ x in nhds 0,
        normal x = 0 → x.1.1.1 ^ 2 * f x = 0 := by
      filter_upwards [hznormal, hproduct] with x hx hp
      intro hn
      apply hp
      rw [hx, hn, mul_zero]
    obtain ⟨q0, hq0, hdiv0⟩ :=
      exists_analyticAt_divide_fourLineHorizontalFace_primaryNormalized_of_passive_sq
        f t hf ht (by simpa only [normal] using hnormalProduct)
    let q := ainv * q0
    have hq : AnalyticAt ℝ q 0 := hainv.mul hq0
    refine ⟨q, hq, ?_⟩
    filter_upwards [hdiv0, hznormal, haNe] with x hfx hzx hax
    change f x = normal x * q0 x at hfx
    dsimp only [q, ainv, Pi.mul_apply, Pi.inv_apply]
    rw [hfx, hzx]
    field_simp
  · let binv : FourLineFace → ℝ := b⁻¹
    let t := a * binv
    let normal := fun x ↦
      analyticFourLineHorizontalFaceOppositeGenerator x +
        t x * analyticFourLineHorizontalFacePrimaryGenerator x
    have hbinv : AnalyticAt ℝ binv 0 := hb.inv hb0
    have ht : AnalyticAt ℝ t 0 := ha.mul hbinv
    have hbNe : ∀ᶠ x in nhds 0, b x ≠ 0 :=
      hb.continuousAt.tendsto.eventually (eventually_ne_nhds hb0)
    have hznormal : ∀ᶠ x in nhds 0, z x = b x * normal x := by
      filter_upwards [hzEq, hbNe] with x hx hbx
      rw [hx]
      dsimp only [normal, t, binv, Pi.mul_apply, Pi.inv_apply]
      field_simp
      <;> ring
    have hnormalProduct : ∀ᶠ x in nhds 0,
        normal x = 0 → x.1.1.1 ^ 2 * f x = 0 := by
      filter_upwards [hznormal, hproduct] with x hx hp
      intro hn
      apply hp
      rw [hx, hn, mul_zero]
    obtain ⟨q0, hq0, hdiv0⟩ :=
      exists_analyticAt_divide_fourLineHorizontalFace_oppositeNormalized_of_passive_sq
        f t hf ht (by simpa only [normal] using hnormalProduct)
    let q := binv * q0
    have hq : AnalyticAt ℝ q 0 := hbinv.mul hq0
    refine ⟨q, hq, ?_⟩
    filter_upwards [hdiv0, hznormal, hbNe] with x hfx hzx hbx
    change f x = normal x * q0 x at hfx
    dsimp only [q, binv, Pi.mul_apply, Pi.inv_apply]
    rw [hfx, hzx]
    field_simp

/-- Full-source pair membership from a passive-square identity on the
horizontal/current-normal zero set. -/
theorem analyticPairIdealMembershipAt_fourLine_of_passive_sq_faceProduct
    (f z a b : AnalyticFourLineHorizontalSource (P := ℝ) → ℝ)
    (hf : AnalyticAt ℝ f 0) (hz : AnalyticAt ℝ z 0)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hzEq : ∀ᶠ x in nhds 0,
      z x = a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x)
    (hrow : a 0 ≠ 0 ∨ b 0 ≠ 0)
    (hproduct : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalCoordinate x = 0 → z x = 0 →
        x.1.1.1.1 ^ 2 * f x = 0) :
    AnalyticPairIdealMembershipAt
      f analyticFourLineHorizontalCoordinate z 0 := by
  let e := analyticFourLineHorizontalLinearEquiv (P := ℝ)
  let embed : FourLineFace →
      AnalyticFourLineHorizontalSource (P := ℝ) :=
    fun p ↦ e.symm (p, 0)
  let f0 := f ∘ embed
  let z0 := z ∘ embed
  let a0 := a ∘ embed
  let b0 := b ∘ embed
  have hembed0 : embed 0 = 0 := by simp [embed, e]
  have hembedA : AnalyticAt ℝ embed 0 := by
    have hpair : AnalyticAt ℝ (fun p : FourLineFace ↦ (p, (0 : ℝ))) 0 :=
      analyticAt_id.prod analyticAt_const
    have hout : AnalyticAt ℝ e.symm
        ((fun p : FourLineFace ↦ (p, (0 : ℝ))) 0) :=
      e.symm.analyticAt _
    exact AnalyticAt.comp (g := e.symm)
      (f := fun p : FourLineFace ↦ (p, (0 : ℝ))) hout hpair
  have hembedT : Tendsto embed (nhds 0) (nhds 0) := by
    simpa only [hembed0] using hembedA.continuousAt.tendsto
  have hf0 : AnalyticAt ℝ f0 0 := by
    have hout : AnalyticAt ℝ f (embed 0) := by rw [hembed0]; exact hf
    exact hout.comp hembedA
  have hz0 : AnalyticAt ℝ z0 0 := by
    have hout : AnalyticAt ℝ z (embed 0) := by rw [hembed0]; exact hz
    exact hout.comp hembedA
  have ha0 : AnalyticAt ℝ a0 0 := by
    have hout : AnalyticAt ℝ a (embed 0) := by rw [hembed0]; exact ha
    exact hout.comp hembedA
  have hb0 : AnalyticAt ℝ b0 0 := by
    have hout : AnalyticAt ℝ b (embed 0) := by rw [hembed0]; exact hb
    exact hout.comp hembedA
  have hzEq0 : ∀ᶠ x in nhds 0,
      z0 x = a0 x * analyticFourLineHorizontalFacePrimaryGenerator x +
        b0 x * analyticFourLineHorizontalFaceOppositeGenerator x := by
    have hpull := hembedT.eventually hzEq
    filter_upwards [hpull] with x hx
    change z (e.symm (x, 0)) =
      a (e.symm (x, 0)) * analyticFourLineHorizontalFacePrimaryGenerator x +
        b (e.symm (x, 0)) *
          analyticFourLineHorizontalFaceOppositeGenerator x
    change z (e.symm (x, 0)) =
      a (e.symm (x, 0)) * analyticFourLinePrimaryGenerator (e.symm (x, 0)) +
        b (e.symm (x, 0)) * analyticFourLineOppositeGenerator (e.symm (x, 0))
      at hx
    simpa only [e, analyticFourLinePrimaryGenerator_symm_faceZero,
      analyticFourLineOppositeGenerator_symm_faceZero] using hx
  have hrow0 : a0 0 ≠ 0 ∨ b0 0 ≠ 0 := by
    simpa only [a0, b0, Function.comp_apply, hembed0] using hrow
  have hproduct0 : ∀ᶠ x in nhds 0,
      z0 x = 0 → x.1.1.1 ^ 2 * f0 x = 0 := by
    have hpull := hembedT.eventually hproduct
    filter_upwards [hpull] with x hx
    intro hzFace
    apply hx
    · exact analyticFourLineHorizontalCoordinate_symm_faceZero x
    · exact hzFace
  obtain ⟨q0, hq0, hdiv0⟩ :=
    exists_analyticAt_divide_fourLineHorizontalFace_row_of_passive_sq
      f0 z0 a0 b0 hf0 hz0 ha0 hb0 hzEq0 hrow0 hproduct0
  let q : AnalyticFourLineHorizontalSource (P := ℝ) → ℝ :=
    fun x ↦ q0 (e x).1
  have hq : AnalyticAt ℝ q 0 := by
    have hinner : AnalyticAt ℝ
        (fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1) 0 :=
      analyticAt_fst.comp (e.analyticAt 0)
    have hinner0 :
        (fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1) 0 = 0 := by
      simp [e]
    have hout : AnalyticAt ℝ q0
        ((fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1) 0) := by
      rw [hinner0]
      exact hq0
    exact AnalyticAt.comp (g := q0)
      (f := fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1)
        hout hinner
  let residual := f - z * q
  have hresidual : AnalyticAt ℝ residual 0 := hf.sub (hz.mul hq)
  have hresidualFace : ∀ᶠ p in nhds 0,
      residual (e.symm (p, 0)) = 0 := by
    filter_upwards [hdiv0] with p hp
    dsimp only [residual, Pi.sub_apply, Pi.mul_apply, q]
    have hqeq : (e (e.symm (p, 0))).1 = p := by simp
    rw [hqeq]
    change f0 p - z0 p * q0 p = 0
    rw [hp]
    ring
  obtain ⟨coeffY, hcoeffY, hresidualDiv⟩ :=
    exists_analyticAt_eq_equiv_lastCoordinate_mul_of_eventually_face_zero
      e hresidual hresidualFace
  refine ⟨coeffY, q, hcoeffY, hq, ?_⟩
  filter_upwards [hresidualDiv] with x hx
  change f x =
    analyticFourLineHorizontalCoordinate x * coeffY x + z x * q x
  change f x - z x * q x = (e x).2 * coeffY x at hx
  have hecoord : (e x).2 = analyticFourLineHorizontalCoordinate x := rfl
  rw [hecoord] at hx
  linarith

end

end ProofProject
