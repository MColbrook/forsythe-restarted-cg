module

public import ProofProject.SpectralDisplacedActualNeighborhood

@[expose] public section


/-!
# Simplicity of the displaced actual external roots

The normalized opposite-sheet IFT is related to the elevated
polynomials by a fixed nonzero projective factor. Hence its simple external
roots remain simple for the actual successor family on a full neighborhood.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 2000000

private theorem analyticAt_deriv_snd_displacedExternal
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun qt ↦ deriv (fun t ↦ f (qt.1, t)) qt.2) p := by
  let ev : ((ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  have hraw : AnalyticAt ℝ
      (fun qt ↦ fderiv ℝ f qt (0, 1)) p := by
    change AnalyticAt ℝ (ev ∘ fderiv ℝ f) p
    exact (ev.analyticAt (fderiv ℝ f p)).comp hf.fderiv
  have heq :
      (fun qt ↦ fderiv ℝ f qt (0, 1)) =ᶠ[nhds p]
        (fun qt ↦ deriv (fun t ↦ f (qt.1, t)) qt.2) := by
    filter_upwards [hf.eventually_analyticAt] with qt hqt
    simpa [Function.comp_def] using
      AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hqt
  exact hraw.congr heq

/-- At the selected positive point, normalized external simplicity is
equivalent to elevated-polynomial simplicity. -/
theorem SpectralPositiveHopfElevationPoint.literal_external_product_simple
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (g : Fin 2) :
    deriv (fun t ↦
      (oneStepElevatedP point.epsilon⁻¹
          (source.P point.parameter)).eval t *
        (oneStepElevatedQ point.epsilon⁻¹
          (source.Q point.parameter)).eval t)
      (spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g) ≠ 0 := by
  let P := oneStepElevatedP point.epsilon⁻¹
    (source.P point.parameter)
  let Q := oneStepElevatedQ point.epsilon⁻¹
    (source.Q point.parameter)
  let PN := oneStepNormalizedElevatedP point.epsilon⁻¹
    (source.P point.parameter)
  let QN := oneStepNormalizedElevatedQ point.epsilon⁻¹
    (source.Q point.parameter)
  let scale := point.epsilon ^ 2 / (1 + point.epsilon)
  have hepsilon : point.epsilon ≠ 0 := point.epsilon_pos.ne'
  have hone : 1 + point.epsilon ≠ 0 := by
    linarith [point.epsilon_pos]
  have hscale : scale ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hepsilon) hone
  have hpoly : PN * QN = C scale * (P * Q) := by
    unfold PN QN P Q scale oneStepNormalizedElevatedP
      oneStepNormalizedElevatedQ
    rw [show -(point.epsilon⁻¹)⁻¹ = -point.epsilon by
      simp [hepsilon]]
    rw [show -(point.epsilon⁻¹ + 1)⁻¹ =
        -(point.epsilon / (1 + point.epsilon)) by
      field_simp [hepsilon, hone]]
    calc
      (C (-point.epsilon) *
          oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter)) *
          (C (-(point.epsilon / (1 + point.epsilon))) *
            oneStepElevatedQ point.epsilon⁻¹
              (source.Q point.parameter)) =
        C ((-point.epsilon) *
            (-(point.epsilon / (1 + point.epsilon)))) *
          (oneStepElevatedP point.epsilon⁻¹
              (source.P point.parameter) *
            oneStepElevatedQ point.epsilon⁻¹
              (source.Q point.parameter)) := by
          rw [map_mul]
          ring
      _ = C (point.epsilon ^ 2 / (1 + point.epsilon)) *
          (oneStepElevatedP point.epsilon⁻¹
              (source.P point.parameter) *
            oneStepElevatedQ point.epsilon⁻¹
              (source.Q point.parameter)) := by
          congr 2
          ring
  have hnormalized := point.external_normalized_product_simple g
  change deriv (fun t ↦ PN.eval t * QN.eval t)
      (spectralParametricExternalRoot source
        (point.parameter, point.epsilon) g) ≠ 0 at hnormalized
  rw [show (fun t ↦ PN.eval t * QN.eval t) =
      fun t ↦ (PN * QN).eval t by funext t; simp,
    Polynomial.deriv, hpoly, derivative_mul, derivative_C,
    zero_mul, zero_add, eval_mul, eval_C] at hnormalized
  rw [show (fun t ↦ P.eval t * Q.eval t) =
      fun t ↦ (P * Q).eval t by funext t; simp,
    Polynomial.deriv]
  exact fun hzero ↦ hnormalized (by rw [hzero, mul_zero])

/-- Each displaced opposite-sheet root remains simple on a whole
parameter neighborhood. -/
theorem SpectralDisplacedAnalyticFullRootGerm.externalRoot_simple_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ g : Fin 2,
      deriv (fun t ↦
        (germ.elevatedP q).eval t * (germ.elevatedQ q).eval t)
        (germ.externalRoot q g) ≠ 0 := by
  rw [Filter.eventually_all]
  intro g
  let f : ℝ × ℝ → ℝ := fun qt ↦
    (germ.elevatedP qt.1).eval qt.2 *
      (germ.elevatedQ qt.1).eval qt.2
  have hf : AnalyticAt ℝ f
      (point.parameter, germ.externalRoot point.parameter g) := by
    have hP : AnalyticAt ℝ
        (spectralElevatedEvalP source point.epsilon⁻¹)
        (point.parameter, germ.externalRoot point.parameter g) :=
      point.elevatedEvalP_analyticAt _
    have hQ : AnalyticAt ℝ
        (spectralElevatedEvalQ source point.epsilon⁻¹)
        (point.parameter, germ.externalRoot point.parameter g) :=
      point.elevatedEvalQ_analyticAt _
    change AnalyticAt ℝ
      (fun qt ↦ spectralElevatedEvalP source point.epsilon⁻¹ qt *
        spectralElevatedEvalQ source point.epsilon⁻¹ qt)
      (point.parameter, germ.externalRoot point.parameter g)
    exact hP.mul hQ
  have hroot : AnalyticAt ℝ (fun q ↦ germ.externalRoot q g)
      point.parameter := by
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    change AnalyticAt ℝ (proj ∘ germ.externalRoot) point.parameter
    exact (proj.analyticAt _).comp germ.externalRoot_analyticAt
  have hgraph : AnalyticAt ℝ (fun q ↦ (q, germ.externalRoot q g))
      point.parameter := analyticAt_id.prod hroot
  have hderiv : AnalyticAt ℝ
      (fun q ↦ deriv (fun t ↦ f (q, t)) (germ.externalRoot q g))
      point.parameter :=
    (analyticAt_deriv_snd_displacedExternal hf).comp
      (f := fun q ↦ (q, germ.externalRoot q g)) hgraph
  have hbase : deriv (fun t ↦ f (point.parameter, t))
      (germ.externalRoot point.parameter g) ≠ 0 := by
    rw [congrFun germ.externalRoot_at_parameter g]
    simpa [f, SpectralDisplacedAnalyticFullRootGerm.elevatedP,
      SpectralDisplacedAnalyticFullRootGerm.elevatedQ] using
        point.literal_external_product_simple g
  simpa [f] using hderiv.continuousAt.eventually_ne hbase

end

end ProofProject
