module

public import ProofProject.HorizontalNormalCrossingChartConstructor

@[expose] public section


/-!
# Replacing the last chart coordinate by a scalar submersion

This is the small linear-algebra/IFT layer used after the crossed cubic
coordinates have been constructed.  If the scalar differential has a
nonzero coefficient in the last preliminary coordinate, replacing that
coordinate by the scalar itself preserves the invertible first jet.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2000000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Replace the last coordinate of `Q × ℝ` by a linear functional
whose last-axis coefficient is nonzero. -/
noncomputable def replaceLastContinuousLinearEquiv
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q]
    (L : Q × ℝ →L[ℝ] ℝ)
    (hlast : L (0, 1) ≠ 0) : (Q × ℝ) ≃L[ℝ] (Q × ℝ) :=
  ({
    toFun := fun q ↦ (q.1, L q)
    invFun := fun q ↦ (q.1, (q.2 - L (q.1, 0)) / L (0, 1))
    left_inv := by
      intro q
      apply Prod.ext
      · rfl
      · have hdecomp : q = (q.1, 0) + q.2 • ((0 : Q), (1 : ℝ)) := by
          apply Prod.ext <;> simp
        have hL : L q = L (q.1, 0) + q.2 * L (0, 1) := by
          calc
            L q = L ((q.1, 0) + q.2 • ((0 : Q), (1 : ℝ))) :=
              congrArg L hdecomp
            _ = L (q.1, 0) + q.2 * L (0, 1) := by
              rw [map_add, map_smul]
              simp only [smul_eq_mul]
        change (L q - L (q.1, 0)) / L (0, 1) = q.2
        rw [hL]
        field_simp [hlast]
        ring
    right_inv := by
      intro q
      apply Prod.ext
      · rfl
      · have hdecomp :
            (q.1, (q.2 - L (q.1, 0)) / L (0, 1)) =
              (q.1, 0) +
                ((q.2 - L (q.1, 0)) / L (0, 1)) •
                  ((0 : Q), (1 : ℝ)) := by
          apply Prod.ext <;> simp
        change L (q.1, (q.2 - L (q.1, 0)) / L (0, 1)) = q.2
        rw [hdecomp, map_add, map_smul]
        simp only [smul_eq_mul]
        field_simp [hlast]
        ring
    map_add' := by
      intro q r
      apply Prod.ext
      · rfl
      · exact map_add L q r
    map_smul' := by
      intro c q
      apply Prod.ext
      · rfl
      · exact map_smul L c q
  } : (Q × ℝ) ≃ₗ[ℝ] (Q × ℝ)).toContinuousLinearEquiv

@[simp]
theorem replaceLastContinuousLinearEquiv_apply
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q]
    (L : Q × ℝ →L[ℝ] ℝ)
    (hlast : L (0, 1) ≠ 0) (q : Q × ℝ) :
    replaceLastContinuousLinearEquiv L hlast q = (q.1, L q) := rfl

/-- Replace the last preliminary coordinate by `primary`. -/
def primaryStraightenedChart
    (prechart : E → HorizontalNormalCrossingCoord P)
    (primary : E → ℝ) : E → HorizontalNormalCrossingCoord P :=
  fun x ↦ ((prechart x).1, primary x)

/-- Invertible first jet of the primary-straightened chart. -/
noncomputable def primaryStraightenedLinearEquiv
    (prechart' : E ≃L[ℝ] HorizontalNormalCrossingCoord P)
    (primary : E → ℝ) (x₀ : E)
    (hlast : ((fderiv ℝ primary x₀).comp
      (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E))
        (0, 1) ≠ 0) :
    E ≃L[ℝ] HorizontalNormalCrossingCoord P :=
  prechart'.trans
    (replaceLastContinuousLinearEquiv
      ((fderiv ℝ primary x₀).comp
        (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E))
      hlast)

/-- Exact derivative after replacing the last coordinate. -/
theorem hasFDerivAt_primaryStraightenedChart
    {prechart : E → HorizontalNormalCrossingCoord P}
    {prechart' : E ≃L[ℝ] HorizontalNormalCrossingCoord P}
    {primary : E → ℝ} {x₀ : E}
    (hpre : HasFDerivAt prechart
      (prechart' : E →L[ℝ] HorizontalNormalCrossingCoord P) x₀)
    (hprimary : DifferentiableAt ℝ primary x₀)
    (hlast : ((fderiv ℝ primary x₀).comp
      (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E))
        (0, 1) ≠ 0) :
    HasFDerivAt (primaryStraightenedChart prechart primary)
      (primaryStraightenedLinearEquiv prechart' primary x₀ hlast :
        E →L[ℝ] HorizontalNormalCrossingCoord P) x₀ := by
  have hfst := hpre.fst
  have hpair := hfst.prodMk hprimary.hasFDerivAt
  change HasFDerivAt (fun x ↦ ((prechart x).1, primary x)) _ x₀
  convert hpair using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change
      ((fderiv ℝ primary x₀).comp
        (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E))
          (prechart' v) = fderiv ℝ primary x₀ v
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_apply,
      ContinuousLinearEquiv.symm_apply_apply]

/-- Smoothness is preserved by the last-coordinate replacement. -/
theorem primaryStraightenedChart_contDiffAt
    {n : WithTop ℕ∞}
    {prechart : E → HorizontalNormalCrossingCoord P}
    {primary : E → ℝ} {x₀ : E}
    (hpre : ContDiffAt ℝ n prechart x₀)
    (hprimary : ContDiffAt ℝ n primary x₀) :
    ContDiffAt ℝ n (primaryStraightenedChart prechart primary) x₀ := by
  exact hpre.fst.prodMk hprimary

@[simp]
theorem primaryStraightenedChart_zero
    {prechart : E → HorizontalNormalCrossingCoord P}
    {primary : E → ℝ} {x₀ : E}
    (hpre : prechart x₀ = 0) (hprimary : primary x₀ = 0) :
    primaryStraightenedChart prechart primary x₀ = 0 := by
  simp [primaryStraightenedChart, hpre, hprimary]

/-! ## Detecting the last derivative from the two crossing axes -/

/-- If a differentiable scalar germ on normal-crossing coordinates vanishes
on the two coordinate sheets and has nonzero first derivative, then its
last-coordinate derivative is nonzero.  The first sheet kills the
`(p,h,u)` directions and the second kills the remaining `v` direction. -/
theorem fderiv_last_ne_of_crossing_axes
    {f : HorizontalNormalCrossingCoord P → ℝ}
    (hf : DifferentiableAt ℝ f 0)
    (hne : fderiv ℝ f 0 ≠ 0)
    (hvalueV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      f ((pu, 0), 0) = 0)
    (hvalueU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      f (((pv.1, 0), pv.2), 0) = 0) :
    fderiv ℝ f 0 (0, 1) ≠ 0 := by
  let A := (P × ℝ) × ℝ
  let Core := A × ℝ
  let Coord := Core × ℝ
  let incV : A →L[ℝ] Coord :=
    (ContinuousLinearMap.inl ℝ Core ℝ).comp
      (ContinuousLinearMap.inl ℝ A ℝ)
  let incU : ℝ →L[ℝ] Coord :=
    (ContinuousLinearMap.inl ℝ Core ℝ).comp
      (ContinuousLinearMap.inr ℝ A ℝ)
  have hcompV : HasFDerivAt (fun pu : A ↦ f (incV pu))
      ((fderiv ℝ f 0).comp incV) 0 := by
    have hraw := HasFDerivAt.comp
      (f := fun pu : A ↦ incV pu) (g := f) 0
        hf.hasFDerivAt incV.hasFDerivAt
    change HasFDerivAt (fun pu : A ↦ f (incV pu))
      ((fderiv ℝ f 0).comp incV) 0 at hraw
    exact hraw
  have heventV : (fun pu : A ↦ f (incV pu)) =ᶠ[nhds 0]
      (fun _ : A ↦ (0 : ℝ)) := by
    filter_upwards [hvalueV] with pu hpu
    change f (incV pu) = 0
    change f ((pu, 0), 0) = 0
    exact hpu
  have hderivV : (fderiv ℝ f 0).comp incV = 0 := by
    rw [← hcompV.fderiv, heventV.fderiv_eq]
    simp
  have hlineT : Tendsto (fun t : ℝ ↦ (((0 : P), (0 : ℝ)), t))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (((0 : P), (0 : ℝ)), t)) 0 := by
      fun_prop
    have hzero : (((0 : P), (0 : ℝ)), (0 : ℝ)) = 0 := by rfl
    rw [← hzero]
    exact hc
  have heventU : (fun t : ℝ ↦ f (incU t)) =ᶠ[nhds 0]
      (fun _ : ℝ ↦ (0 : ℝ)) := by
    have hrestrict := hlineT.eventually hvalueU
    filter_upwards [hrestrict] with t ht
    change f (incU t) = 0
    change f (((((0 : P), (0 : ℝ)), (0 : ℝ)), t), (0 : ℝ)) = 0
    exact ht
  have hcompU : HasFDerivAt (fun t : ℝ ↦ f (incU t))
      ((fderiv ℝ f 0).comp incU) 0 := by
    have hraw := HasFDerivAt.comp
      (f := fun t : ℝ ↦ incU t) (g := f) 0
        hf.hasFDerivAt incU.hasFDerivAt
    change HasFDerivAt (fun t : ℝ ↦ f (incU t))
      ((fderiv ℝ f 0).comp incU) 0 at hraw
    exact hraw
  have hderivU : (fderiv ℝ f 0).comp incU = 0 := by
    rw [← hcompU.fderiv, heventU.fderiv_eq]
    simp
  intro hlast
  apply hne
  apply ContinuousLinearMap.ext
  intro q
  have hdecomp : q = incV q.1.1 + incU q.1.2 +
      q.2 • ((0 : HorizontalNormalCrossingCore P), (1 : ℝ)) := by
    rcases q with ⟨⟨phu, v⟩, z⟩
    rcases phu with ⟨⟨p, h⟩, u⟩
    ext <;> simp [A, Core, Coord, incV, incU]
  rw [hdecomp, map_add, map_add, map_smul, hlast]
  have hVapply := congrArg
    (fun L : A →L[ℝ] ℝ ↦ L q.1.1) hderivV
  have hUapply := congrArg
    (fun L : ℝ →L[ℝ] ℝ ↦ L q.1.2) hderivU
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hVapply hUapply
  rw [hVapply, hUapply]
  simp

/-! ## Local chart package after primary straightening -/

/-- The local inverse data produced after replacing the last preliminary
coordinate by the primary scalar normal.  The two supplied allocation
curves become the exact crossing axes of the final inverse. -/
structure PrimaryStraightenedCrossingAxesData
    (prechart : E → HorizontalNormalCrossingCoord P)
    (primary : E → ℝ) (x₀ : E)
    (curveV curveU : ((P × ℝ) × ℝ) → E) where
  chart' : E ≃L[ℝ] HorizontalNormalCrossingCoord P
  inverse : HorizontalNormalCrossingCoord P → E
  chart_contDiffAt : ContDiffAt ℝ 8
    (primaryStraightenedChart prechart primary) x₀
  chart_hasFDerivAt : HasFDerivAt
    (primaryStraightenedChart prechart primary)
    (chart' : E →L[ℝ] HorizontalNormalCrossingCoord P) x₀
  chart_base : primaryStraightenedChart prechart primary x₀ = 0
  inverse_contDiffAt : ContDiffAt ℝ 8 inverse 0
  inverse_base : inverse 0 = x₀
  inverse_chart : ∀ᶠ x in nhds x₀,
    inverse (primaryStraightenedChart prechart primary x) = x
  chart_inverse : ∀ᶠ q in nhds 0,
    primaryStraightenedChart prechart primary (inverse q) = q
  inverse_v_axis : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
    inverse ((pu, 0), 0) = curveV pu
  inverse_u_axis : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
    inverse (((pv.1, 0), pv.2), 0) = curveU pv

/-- A smooth preliminary chart, two convergent zero-primary allocation
curves filling its crossing axes, and a nonzero primary differential
produce the fully primary-straightened local chart package. -/
theorem nonempty_primaryStraightenedCrossingAxesData
    {prechart : E → HorizontalNormalCrossingCoord P}
    {prechart' : E ≃L[ℝ] HorizontalNormalCrossingCoord P}
    {primary : E → ℝ} {x₀ : E}
    {curveV curveU : ((P × ℝ) × ℝ) → E}
    (hpre : ContDiffAt ℝ 8 prechart x₀)
    (hpre' : HasFDerivAt prechart
      (prechart' : E →L[ℝ] HorizontalNormalCrossingCoord P) x₀)
    (hpre₀ : prechart x₀ = 0)
    (hprimary : ContDiffAt ℝ 8 primary x₀)
    (hprimary₀ : primary x₀ = 0)
    (hprimaryDeriv : fderiv ℝ primary x₀ ≠ 0)
    (hcurveVT : Tendsto curveV (nhds 0) (nhds x₀))
    (hcurveUT : Tendsto curveU (nhds 0) (nhds x₀))
    (hcurveV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      prechart (curveV pu) = ((pu, 0), 0) ∧ primary (curveV pu) = 0)
    (hcurveU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      prechart (curveU pv) = (((pv.1, 0), pv.2), 0) ∧
        primary (curveU pv) = 0) :
    Nonempty (PrimaryStraightenedCrossingAxesData
      prechart primary x₀ curveV curveU) := by
  have h8 : (8 : WithTop ℕ∞) ≠ 0 := by norm_num
  let preinverse : HorizontalNormalCrossingCoord P → E :=
    hpre.localInverse hpre' h8
  have hpreinverse₀ : preinverse 0 = x₀ := by
    have h := hpre.localInverse_apply_image hpre' h8
    rw [hpre₀] at h
    exact h
  have hpreinverseSmooth : ContDiffAt ℝ 8 preinverse 0 := by
    have h := hpre.to_localInverse hpre' h8
    rw [hpre₀] at h
    exact h
  have hpreStrict := hpre.hasStrictFDerivAt' hpre' h8
  have hpreleft : ∀ᶠ x in nhds x₀,
      preinverse (prechart x) = x := by
    simpa only [preinverse, ContDiffAt.localInverse] using
      hpreStrict.eventually_left_inverse
  have hpreinverseV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      preinverse ((pu, 0), 0) = curveV pu := by
    have hleftPull := hcurveVT.eventually hpreleft
    filter_upwards [hleftPull, hcurveV] with pu hl hv
    rw [← hv.1]
    exact hl
  have hpreinverseU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      preinverse (((pv.1, 0), pv.2), 0) = curveU pv := by
    have hleftPull := hcurveUT.eventually hpreleft
    filter_upwards [hleftPull, hcurveU] with pv hl hu
    rw [← hu.1]
    exact hl
  let pulled : HorizontalNormalCrossingCoord P → ℝ :=
    fun q ↦ primary (preinverse q)
  have hpulledSmooth : ContDiffAt ℝ 8 pulled 0 := by
    have hout : ContDiffAt ℝ 8 primary (preinverse 0) := by
      rw [hpreinverse₀]
      exact hprimary
    exact hout.comp 0 hpreinverseSmooth
  have hpulledV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      pulled ((pu, 0), 0) = 0 := by
    filter_upwards [hpreinverseV, hcurveV] with pu hinv hcurve
    dsimp only [pulled]
    rw [hinv]
    exact hcurve.2
  have hpulledU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      pulled (((pv.1, 0), pv.2), 0) = 0 := by
    filter_upwards [hpreinverseU, hcurveU] with pv hinv hcurve
    dsimp only [pulled]
    rw [hinv]
    exact hcurve.2
  have hpreinverseFD : HasFDerivAt preinverse
      (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E) 0 := by
    have hinv := hpreStrict.to_localInverse.hasFDerivAt
    change HasFDerivAt
      (hpreStrict.localInverse prechart prechart' x₀)
      (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E)
      (prechart x₀) at hinv
    simpa only [preinverse, ContDiffAt.localInverse, hpre₀] using hinv
  have hpulledFD : HasFDerivAt pulled
      ((fderiv ℝ primary x₀).comp
        (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E)) 0 := by
    have hprimaryAt : HasFDerivAt primary (fderiv ℝ primary x₀)
        (preinverse 0) := by
      rw [hpreinverse₀]
      exact hprimary.differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := hprimaryAt.comp 0 hpreinverseFD
    convert hcomp using 1 <;> rfl
  have hpulledDeriv : fderiv ℝ pulled 0 ≠ 0 := by
    rw [hpulledFD.fderiv]
    intro hzero
    apply hprimaryDeriv
    apply ContinuousLinearMap.ext
    intro v
    have happ := congrArg
      (fun L : HorizontalNormalCrossingCoord P →L[ℝ] ℝ ↦
        L (prechart' v)) hzero
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at happ
    have heq : (prechart'.symm :
        HorizontalNormalCrossingCoord P →L[ℝ] E) (prechart' v) = v :=
      prechart'.symm_apply_apply v
    rw [heq] at happ
    simpa using happ
  have hpulledDiff : DifferentiableAt ℝ pulled 0 :=
    hpulledSmooth.differentiableAt (by norm_num)
  have hlastPulled : fderiv ℝ pulled 0 (0, 1) ≠ 0 :=
    fderiv_last_ne_of_crossing_axes hpulledDiff hpulledDeriv
      hpulledV hpulledU
  have hlast : ((fderiv ℝ primary x₀).comp
      (prechart'.symm : HorizontalNormalCrossingCoord P →L[ℝ] E))
        (0, 1) ≠ 0 := by
    rw [hpulledFD.fderiv] at hlastPulled
    exact hlastPulled
  let chart := primaryStraightenedChart prechart primary
  let chart' := primaryStraightenedLinearEquiv
    prechart' primary x₀ hlast
  have hchartSmooth : ContDiffAt ℝ 8 chart x₀ := by
    exact primaryStraightenedChart_contDiffAt hpre hprimary
  have hchartFD : HasFDerivAt chart
      (chart' : E →L[ℝ] HorizontalNormalCrossingCoord P) x₀ := by
    exact hasFDerivAt_primaryStraightenedChart hpre'
      (hprimary.differentiableAt (by norm_num)) hlast
  have hchart₀ : chart x₀ = 0 := by
    exact primaryStraightenedChart_zero hpre₀ hprimary₀
  let inverse : HorizontalNormalCrossingCoord P → E :=
    hchartSmooth.localInverse hchartFD h8
  have hinverse₀ : inverse 0 = x₀ := by
    have h := hchartSmooth.localInverse_apply_image hchartFD h8
    rw [hchart₀] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 8 inverse 0 := by
    have h := hchartSmooth.to_localInverse hchartFD h8
    rw [hchart₀] at h
    exact h
  have hchartStrict := hchartSmooth.hasStrictFDerivAt' hchartFD h8
  have hinverseChart : ∀ᶠ x in nhds x₀,
      inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hchartStrict.eventually_left_inverse
  have hchartInverse : ∀ᶠ q in nhds 0,
      chart (inverse q) = q := by
    have h := hchartStrict.eventually_right_inverse
    rw [hchart₀] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hinverseV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      inverse ((pu, 0), 0) = curveV pu := by
    have hleftPull := hcurveVT.eventually hinverseChart
    filter_upwards [hleftPull, hcurveV] with pu hl hv
    have hcurveChart : chart (curveV pu) = ((pu, 0), 0) := by
      dsimp only [chart, primaryStraightenedChart]
      rw [hv.1, hv.2]
    rw [← hcurveChart]
    exact hl
  have hinverseU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      inverse (((pv.1, 0), pv.2), 0) = curveU pv := by
    have hleftPull := hcurveUT.eventually hinverseChart
    filter_upwards [hleftPull, hcurveU] with pv hl hu
    have hcurveChart : chart (curveU pv) = (((pv.1, 0), pv.2), 0) := by
      dsimp only [chart, primaryStraightenedChart]
      rw [hu.1, hu.2]
    rw [← hcurveChart]
    exact hl
  exact ⟨{
    chart' := chart'
    inverse := inverse
    chart_contDiffAt := hchartSmooth
    chart_hasFDerivAt := hchartFD
    chart_base := hchart₀
    inverse_contDiffAt := hinverseSmooth
    inverse_base := hinverse₀
    inverse_chart := hinverseChart
    chart_inverse := hchartInverse
    inverse_v_axis := hinverseV
    inverse_u_axis := hinverseU }⟩

end

end ProofProject
