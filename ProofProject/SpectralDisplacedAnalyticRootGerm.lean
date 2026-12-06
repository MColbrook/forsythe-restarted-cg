module

public import ProofProject.SpectralPositiveHopfRootFactorization
public import ProofProject.SpectralAnalyticRecenter
public import ProofProject.SpectralAnalyticQRootGerm

@[expose] public section


/-!
# Analytic equality-root germ at the Hopf-selected parameter

The pre-existing analytic root germ is centered at the incoming carrier
parameter. The Hopf selection displaces that parameter. Here the
finite coefficient data retained by the positive Hopf point is used to
recenter joint polynomial evaluation and hence the equality-root implicit
functions at the actual selected point and the same positive elevation
scale.

-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 2000000

theorem SpectralPositiveHopfElevationPoint.evalP_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ (parameterizedPolynomialEval source.P)
      (point.parameter, t) := by
  apply parameterizedPolynomialEval_analyticAt_of_finite_coefficients
    point.P_coeff_analyticAt
  exact eventually_degree_le_of_mem_interior point.parameter_interior
    (fun q hq ↦ (source.P_monic_on q hq).natDegree_eq.le)

theorem SpectralPositiveHopfElevationPoint.evalQ_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ (parameterizedPolynomialEval source.Q)
      (point.parameter, t) := by
  apply parameterizedPolynomialEval_analyticAt_of_finite_coefficients
    point.Q_coeff_analyticAt
  exact eventually_degree_le_of_mem_interior point.parameter_interior
    (fun q hq ↦ (source.Q_monic_on q hq).natDegree_eq.le)

theorem SpectralPositiveHopfElevationPoint.elevatedEvalP_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ (spectralElevatedEvalP source point.epsilon⁻¹)
      (point.parameter, t) := by
  unfold spectralElevatedEvalP oneStepElevatedP
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact (analyticAt_snd.sub analyticAt_const).mul
    (point.evalP_analyticAt t)

theorem SpectralPositiveHopfElevationPoint.elevatedEvalQ_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (t : ℝ) :
    AnalyticAt ℝ (spectralElevatedEvalQ source point.epsilon⁻¹)
      (point.parameter, t) := by
  unfold spectralElevatedEvalQ oneStepElevatedQ
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact (analyticAt_snd.sub analyticAt_const).mul
    (point.evalQ_analyticAt t)

theorem SpectralPositiveHopfElevationPoint.successorRoot_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (2 * (r + 1))) :
    spectralElevatedEvalP source point.epsilon⁻¹
          (point.parameter, point.successorEqualityRoot i) *
        spectralElevatedEvalQ source point.epsilon⁻¹
          (point.parameter, point.successorEqualityRoot i) =
      oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  simpa [SpectralPositiveHopfElevationPoint.scalarFactor,
    spectralElevatedEvalP, spectralElevatedEvalQ] using
      point.scalarFactor.root_eq i

theorem SpectralPositiveHopfElevationPoint.successorRoot_simple
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (2 * (r + 1))) :
    deriv (fun t ↦
      spectralElevatedEvalP source point.epsilon⁻¹
          (point.parameter, t) *
        spectralElevatedEvalQ source point.epsilon⁻¹
          (point.parameter, t)) (point.successorEqualityRoot i) ≠ 0 := by
  simpa [SpectralPositiveHopfElevationPoint.scalarFactor,
    spectralElevatedEvalP, spectralElevatedEvalQ] using
      point.scalarFactor.root_simple i

/-- Canonical analytic continuation, in the parameter, of all equality
roots at the selected positive Hopf point. -/
def spectralDisplacedElevatedEqualityRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source) :
    ℝ → Fin (2 * (r + 1)) → ℝ :=
  analyticParameterizedSheetRootFamily
    (spectralElevatedEvalP source point.epsilon⁻¹)
    (spectralElevatedEvalQ source point.epsilon⁻¹)
    (oneStepElevatedC point.epsilon⁻¹ source.C0) 1 point.parameter
    point.successorEqualityRoot
    (fun i ↦ point.elevatedEvalP_analyticAt
      (point.successorEqualityRoot i))
    (fun i ↦ point.elevatedEvalQ_analyticAt
      (point.successorEqualityRoot i))
    point.successorRoot_simple

/-- The full local equality-sheet root germ, centered at the displaced
parameter chosen by Hopf persistence. -/
structure SpectralDisplacedAnalyticRootGerm {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source) where
  root : ℝ → Fin (2 * (r + 1)) → ℝ
  root_eq : root = spectralDisplacedElevatedEqualityRoot source point
  root_analyticAt : AnalyticAt ℝ root point.parameter
  root_at_parameter : root point.parameter = point.successorEqualityRoot
  sheet_eventually : ∀ᶠ q in nhds point.parameter, ∀ i,
    (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval (root q i) *
        (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval (root q i) =
      oneStepElevatedC point.epsilon⁻¹ source.C0
  root_injective_eventually : ∀ᶠ q in nhds point.parameter,
    Function.Injective (root q)

/-- The exact selected point canonically supplies its displaced analytic
equality-root germ. -/
def spectralDisplacedAnalyticRootGermOfPoint
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (point : SpectralPositiveHopfElevationPoint source) :
    SpectralDisplacedAnalyticRootGerm source point := by
  let hP : ∀ i : Fin (2 * (r + 1)), AnalyticAt ℝ
      (spectralElevatedEvalP source point.epsilon⁻¹)
      (point.parameter, point.successorEqualityRoot i) :=
    fun i ↦ point.elevatedEvalP_analyticAt _
  let hQ : ∀ i : Fin (2 * (r + 1)), AnalyticAt ℝ
      (spectralElevatedEvalQ source point.epsilon⁻¹)
      (point.parameter, point.successorEqualityRoot i) :=
    fun i ↦ point.elevatedEvalQ_analyticAt _
  let hsimple := point.successorRoot_simple
  let root := spectralDisplacedElevatedEqualityRoot source point
  refine
    { root := root
      root_eq := rfl
      root_analyticAt := ?_
      root_at_parameter := ?_
      sheet_eventually := ?_
      root_injective_eventually := ?_ }
  · exact analyticParameterizedSheetRootFamily_analyticAt
      _ _ _ _ _ _ hP hQ hsimple
  · exact analyticParameterizedSheetRootFamily_base
      _ _ _ _ _ _ hP hQ hsimple
  · have hsolve := analyticParameterizedSheetRootFamily_eventually_eq_zero
      (C0 := oneStepElevatedC point.epsilon⁻¹ source.C0) (sheet := 1)
      hP hQ (fun i ↦ by simpa using point.successorRoot_eq i) hsimple
    filter_upwards [hsolve] with q hq
    intro i
    have hi :
        (oneStepElevatedP point.epsilon⁻¹ (source.P q)).eval (root q i) *
            (oneStepElevatedQ point.epsilon⁻¹ (source.Q q)).eval (root q i) -
          oneStepElevatedC point.epsilon⁻¹ source.C0 = 0 := by
      simpa [analyticParameterizedSheetResidual,
        spectralElevatedEvalP, spectralElevatedEvalQ,
        root, spectralDisplacedElevatedEqualityRoot] using hq i
    exact sub_eq_zero.mp hi
  · simpa [root, spectralDisplacedElevatedEqualityRoot] using
      (analyticParameterizedSheetRootFamily_eventually_injective
        (C0 := oneStepElevatedC point.epsilon⁻¹ source.C0) (sheet := 1)
        hP hQ hsimple point.successorEqualityRoot_injective)

/-- First block of the displaced root germ: the source-prescribed successor
core roots. -/
def SpectralDisplacedAnalyticRootGerm.coreRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ℝ → Fin ((r + 1) + 2) → ℝ :=
  fun q i ↦
    let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
      have hr := source.restart_ge_four
      omega
    germ.root q (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))

/-- Second block of the displaced root germ: the source-prescribed
complementary roots. -/
def SpectralDisplacedAnalyticRootGerm.removedRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ℝ → Fin ((r + 1) - 2) → ℝ :=
  fun q i ↦
    let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
      have hr := source.restart_ge_four
      omega
    germ.root q (Fin.cast split (Fin.natAdd ((r + 1) + 2) i))

theorem SpectralDisplacedAnalyticRootGerm.coreRoot_at_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    germ.coreRoot point.parameter = point.elevatedCoreRoot := by
  funext i
  rw [show germ.coreRoot point.parameter i =
      germ.root point.parameter (Fin.cast (by
        have hr := source.restart_ge_four
        omega) (Fin.castAdd ((r + 1) - 2) i)) by rfl,
    congrFun germ.root_at_parameter]
  simp [SpectralPositiveHopfElevationPoint.successorEqualityRoot]

theorem SpectralDisplacedAnalyticRootGerm.removedRoot_at_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    germ.removedRoot point.parameter = point.successorRemovedRoot := by
  funext i
  rw [show germ.removedRoot point.parameter i =
      germ.root point.parameter (Fin.cast (by
        have hr := source.restart_ge_four
        omega) (Fin.natAdd ((r + 1) + 2) i)) by rfl,
    congrFun germ.root_at_parameter]
  unfold SpectralPositiveHopfElevationPoint.successorEqualityRoot
    SpectralPositiveHopfElevationPoint.successorRemovedRoot
  dsimp only [Function.comp_apply]
  have hindex :
      Fin.cast (by
        have hr := source.restart_ge_four
        omega : 2 * (r + 1) = (r + 3) + ((r - 2) + 1))
        (Fin.cast (by
          have hr := source.restart_ge_four
          omega : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1))
          (Fin.natAdd ((r + 1) + 2) i)) =
        Fin.natAdd (r + 3) (Fin.cast (by
          have hr := source.restart_ge_four
          omega) i) := by
    apply Fin.ext
    simp
  rw [hindex]
  simp

private theorem analyticAt_pi_apply_displaced
    {n : ℕ} (i : Fin n) (w : Fin n → ℝ) :
    AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

theorem SpectralDisplacedAnalyticRootGerm.coreRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (i : Fin ((r + 1) + 2)) :
    AnalyticAt ℝ (fun q ↦ germ.coreRoot q i) point.parameter := by
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  change AnalyticAt ℝ
    ((fun v : Fin (2 * (r + 1)) → ℝ ↦
      v (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))) ∘ germ.root)
      point.parameter
  exact (analyticAt_pi_apply_displaced _ (germ.root point.parameter)).comp
    germ.root_analyticAt

theorem SpectralDisplacedAnalyticRootGerm.removedRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (i : Fin ((r + 1) - 2)) :
    AnalyticAt ℝ (fun q ↦ germ.removedRoot q i) point.parameter := by
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  change AnalyticAt ℝ
    ((fun v : Fin (2 * (r + 1)) → ℝ ↦
      v (Fin.cast split (Fin.natAdd ((r + 1) + 2) i))) ∘ germ.root)
      point.parameter
  exact (analyticAt_pi_apply_displaced _ (germ.root point.parameter)).comp
    germ.root_analyticAt

theorem SpectralDisplacedAnalyticRootGerm.coreRoot_injective_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, Function.Injective (germ.coreRoot q) := by
  filter_upwards [germ.root_injective_eventually] with q hq
  exact hq.comp ((Fin.cast_injective _).comp
    (Fin.castAdd_injective ((r + 1) + 2) ((r + 1) - 2)))

theorem SpectralDisplacedAnalyticRootGerm.removedRoot_injective_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      Function.Injective (germ.removedRoot q) := by
  filter_upwards [germ.root_injective_eventually] with q hq
  exact hq.comp ((Fin.cast_injective _).comp
    (Fin.natAdd_injective ((r + 1) - 2) ((r + 1) + 2)))

theorem SpectralDisplacedAnalyticRootGerm.core_removed_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ i j,
      germ.coreRoot q i ≠ germ.removedRoot q j := by
  filter_upwards [germ.root_injective_eventually] with q hq
  intro i j heq
  have hindex := hq heq
  have hval := congrArg Fin.val hindex
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

def SpectralDisplacedAnalyticRootGerm.delta
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (q : ℝ) : ℝ[X] :=
  scalarHopfDelta (r := r + 1) germ.coreRoot q

def SpectralDisplacedAnalyticRootGerm.H
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point)
    (q : ℝ) : ℝ[X] :=
  scalarHopfH (r := r + 1) germ.removedRoot q

theorem SpectralDisplacedAnalyticRootGerm.full_factorization_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      oneStepElevatedP point.epsilon⁻¹ (source.P q) *
          oneStepElevatedQ point.epsilon⁻¹ (source.Q q) -
          C (oneStepElevatedC point.epsilon⁻¹ source.C0) =
        ∏ i : Fin (2 * (r + 1)), (X - C (germ.root q i)) := by
  have hdomain : ∀ᶠ q in nhds point.parameter,
      q ∈ source.parameterDomain := by
    filter_upwards [IsOpen.mem_nhds isOpen_interior
      point.parameter_interior] with q hq
    exact interior_subset hq
  filter_upwards [hdomain, germ.sheet_eventually,
    germ.root_injective_eventually] with q hqDomain hsheet hinjective
  let f := oneStepElevatedP point.epsilon⁻¹ (source.P q) *
      oneStepElevatedQ point.epsilon⁻¹ (source.Q q) -
      C (oneStepElevatedC point.epsilon⁻¹ source.C0)
  have hf := oneStepElevatedMinusPolynomial_isMonicOfDegree
    (source.P_monic_on q hqDomain) (source.Q_monic_on q hqDomain)
      point.epsilon⁻¹ source.C0
  have hdegree : f.natDegree = 2 * (r + 1) := by
    dsimp [f]
    rw [hf.natDegree_eq]
    omega
  have hroot : ∀ i, f.eval (germ.root q i) = 0 := by
    intro i
    dsimp [f]
    simp only [eval_sub, eval_mul, eval_C]
    exact sub_eq_zero.mpr (hsheet i)
  exact monic_eq_finprod_X_sub_C_of_natDegree_eq
    f (germ.root q) hf.monic hdegree hinjective hroot

theorem SpectralDisplacedAnalyticRootGerm.factorization_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      oneStepElevatedP point.epsilon⁻¹ (source.P q) *
          oneStepElevatedQ point.epsilon⁻¹ (source.Q q) -
          C (oneStepElevatedC point.epsilon⁻¹ source.C0) =
        germ.delta q * germ.H q := by
  filter_upwards [germ.full_factorization_eventually] with q hfactor
  rw [hfactor]
  unfold SpectralDisplacedAnalyticRootGerm.delta
    SpectralDisplacedAnalyticRootGerm.H scalarHopfDelta scalarHopfH
    SpectralDisplacedAnalyticRootGerm.coreRoot
    SpectralDisplacedAnalyticRootGerm.removedRoot
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  let factor : Fin (2 * (r + 1)) → ℝ[X] :=
    fun i ↦ X - C (germ.root q i)
  rw [← Fin.prod_congr' factor split]
  simpa [factor] using Fin.prod_univ_add
    (fun i : Fin (((r + 1) + 2) + ((r + 1) - 2)) ↦
      factor (Fin.cast split i))

end

end ProofProject
