module

public import ProofProject.SpectralDisplacedRawHopfAssembly
public import ProofProject.SpectralDisplacedCarrierConfiguration

@[expose] public section


/-!
# Assemble the displaced analytic successor configuration

The carrier construction and the raw Hopf construction are independent.
This file joins them for arbitrary analytic quadratic coefficients.
-/

namespace ProofProject

noncomputable section

/-- Assemble the complete successor configuration for any analytic
quadratic coefficient germs. -/
def SpectralDisplacedCarrierNeighborhood.toHopfConfiguration
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    SpectralElevatableHopfConfiguration (r + 1) := by
  have hqTwoVector : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter) := by
    apply AnalyticAt.pi
    exact hqTwo
  let hopf := germ.analyticVisibleHopfPackage
    beta qTwo hbeta hqTwoVector
  exact carrier.toConfiguration beta qTwo hbeta hqTwo hopf.family
    hopf.parameter_eq hopf.visible_eq hopf.field_eq hopf.equilibrium_eq
      hopf.characteristic

@[simp] theorem SpectralDisplacedCarrierNeighborhood.toHopfConfiguration_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).parameter =
      point.parameter := by
  simp [SpectralDisplacedCarrierNeighborhood.toHopfConfiguration,
    SpectralDisplacedCarrierNeighborhood.toConfiguration]

@[simp] theorem SpectralDisplacedCarrierNeighborhood.toHopfConfiguration_P
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).P =
      germ.elevatedP := by
  simp [SpectralDisplacedCarrierNeighborhood.toHopfConfiguration,
    SpectralDisplacedCarrierNeighborhood.toConfiguration]

@[simp] theorem SpectralDisplacedCarrierNeighborhood.toHopfConfiguration_Q
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).Q =
      germ.elevatedQ := by
  simp [SpectralDisplacedCarrierNeighborhood.toHopfConfiguration,
    SpectralDisplacedCarrierNeighborhood.toConfiguration]

@[simp] theorem SpectralDisplacedCarrierNeighborhood.toHopfConfiguration_C0
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).C0 =
      germ.elevatedC0 := by
  simp [SpectralDisplacedCarrierNeighborhood.toHopfConfiguration,
    SpectralDisplacedCarrierNeighborhood.toConfiguration]

@[simp] theorem SpectralDisplacedCarrierNeighborhood.toHopfConfiguration_germ
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).germ =
      germ.leadingGerm beta qTwo := by
  simp [SpectralDisplacedCarrierNeighborhood.toHopfConfiguration,
    SpectralDisplacedCarrierNeighborhood.toConfiguration]

end

end ProofProject
