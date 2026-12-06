module

public import ProofProject.SpectralElevatedRootFactorGerm
public import ProofProject.AnalyticImplicitFunction

@[expose] public section


/-!
# Analytic `q`-root germs at a elevation

The fixed-parameter scalar successor already contains all equality-sheet
roots, including the two roots created near the distant pair. This file
uses those simple roots as base points for a one-parameter analytic implicit
function theorem. In this way one construction handles the continued and
new roots uniformly, while retaining the actual finite elevation distance
needed by the later convergence estimates.

The resulting branches are used in the degree-elevation construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

/-! ## A one-parameter analytic sheet-root lemma -/

/-- A scalar sheet equation with the family parameter in the first
coordinate and the implicit root in the second. -/
def analyticParameterizedSheetResidual
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet : ℝ)
    (qt : ℝ × ℝ) : ℝ :=
  evalP qt * evalQ qt - sheet * C0

theorem analyticParameterizedSheetResidual_analyticAt
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x)) :
    AnalyticAt ℝ
      (analyticParameterizedSheetResidual evalP evalQ C0 sheet) (q, x) := by
  exact (hP.mul hQ).sub analyticAt_const

theorem analyticParameterizedSheetResidual_partial_isInvertible
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    (fderiv ℝ (analyticParameterizedSheetResidual evalP evalQ C0 sheet)
        (q, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let hf := analyticParameterizedSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  simpa [analyticParameterizedSheetResidual] using hsimple

/-- Canonical analytic continuation of a simple root of a parameterized
sheet equation. -/
def analyticParameterizedSheetRootBranch
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    ℝ → ℝ :=
  let hf := analyticParameterizedSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (analyticParameterizedSheetResidual_partial_isInvertible
      (C0 := C0) (sheet := sheet) hP hQ hsimple)

theorem analyticParameterizedSheetRootBranch_analyticAt
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    AnalyticAt ℝ
      (analyticParameterizedSheetRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimple) q := by
  let hf := analyticParameterizedSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  simpa [analyticParameterizedSheetRootBranch, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (analyticParameterizedSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)

theorem analyticParameterizedSheetRootBranch_tendsto
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    Tendsto
      (analyticParameterizedSheetRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimple)
      (nhds q) (nhds x) := by
  let hf := analyticParameterizedSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  simpa [analyticParameterizedSheetRootBranch, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (analyticParameterizedSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)

@[simp]
theorem analyticParameterizedSheetRootBranch_base
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    analyticParameterizedSheetRootBranch
      evalP evalQ C0 sheet q x hP hQ hsimple q = x := by
  exact eq_of_tendsto_nhds
    (analyticParameterizedSheetRootBranch_tendsto
      evalP evalQ C0 sheet q x hP hQ hsimple)

theorem analyticParameterizedSheetRootBranch_eventually_eq_zero
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hroot : evalP (q, x) * evalQ (q, x) = sheet * C0)
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    ∀ᶠ q' in nhds q,
      analyticParameterizedSheetResidual evalP evalQ C0 sheet
        (q', analyticParameterizedSheetRootBranch
          evalP evalQ C0 sheet q x hP hQ hsimple q') = 0 := by
  let hf := analyticParameterizedSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (analyticParameterizedSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)
  have hbase :
      analyticParameterizedSheetResidual evalP evalQ C0 sheet (q, x) = 0 := by
    simp [analyticParameterizedSheetResidual, hroot]
  simpa [analyticParameterizedSheetRootBranch, hf, hbase] using heq

/-- Simultaneous analytic continuation of finitely many simple roots. -/
def analyticParameterizedSheetRootFamily
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0)
    (q' : ℝ) (i : Fin n) : ℝ :=
  analyticParameterizedSheetRootBranch evalP evalQ C0 sheet q
    (root i) (hP i) (hQ i) (hsimple i) q'

theorem analyticParameterizedSheetRootFamily_analyticAt
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    AnalyticAt ℝ
      (analyticParameterizedSheetRootFamily
        evalP evalQ C0 sheet q root hP hQ hsimple) q := by
  apply AnalyticAt.pi
  intro i
  exact analyticParameterizedSheetRootBranch_analyticAt
    evalP evalQ C0 sheet q (root i) (hP i) (hQ i) (hsimple i)

@[simp]
theorem analyticParameterizedSheetRootFamily_base
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    analyticParameterizedSheetRootFamily
      evalP evalQ C0 sheet q root hP hQ hsimple q = root := by
  funext i
  exact analyticParameterizedSheetRootBranch_base
    evalP evalQ C0 sheet q (root i) (hP i) (hQ i) (hsimple i)

theorem analyticParameterizedSheetRootFamily_eventually_eq_zero
    {n : ℕ} {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q : ℝ}
    {root : Fin n → ℝ}
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hroot : ∀ i, evalP (q, root i) * evalQ (q, root i) = sheet * C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    ∀ᶠ q' in nhds q, ∀ i,
      analyticParameterizedSheetResidual evalP evalQ C0 sheet
        (q', analyticParameterizedSheetRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple q' i) = 0 := by
  rw [Filter.eventually_all]
  intro i
  exact analyticParameterizedSheetRootBranch_eventually_eq_zero
    (hP i) (hQ i) (hroot i) (hsimple i)

theorem analyticParameterizedSheetRootFamily_eventually_injective
    {n : ℕ} {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q : ℝ}
    {root : Fin n → ℝ}
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ q' in nhds q,
      Function.Injective (analyticParameterizedSheetRootFamily
        evalP evalQ C0 sheet q root hP hQ hsimple q') := by
  suffices ∀ᶠ q' in nhds q, ∀ i j,
      analyticParameterizedSheetRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple q' i =
        analyticParameterizedSheetRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple q' j → i = j by
    simpa only [Function.Injective] using this
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i = j
  · filter_upwards [] with q'
    intro _
    exact hij
  · have hne : root i ≠ root j := hrootInjective.ne hij
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have heventual :=
        (analyticParameterizedSheetRootBranch_tendsto evalP evalQ C0 sheet q
          (root i) (hP i) (hQ i) (hsimple i)).eventually_lt
        (analyticParameterizedSheetRootBranch_tendsto evalP evalQ C0 sheet q
          (root j) (hP j) (hQ j) (hsimple j)) hlt
      filter_upwards [heventual] with q' hq'
      intro heq
      exact (ne_of_lt hq' heq).elim
    · have heventual :=
        (analyticParameterizedSheetRootBranch_tendsto evalP evalQ C0 sheet q
          (root j) (hP j) (hQ j) (hsimple j)).eventually_lt
        (analyticParameterizedSheetRootBranch_tendsto evalP evalQ C0 sheet q
          (root i) (hP i) (hQ i) (hsimple i)) hlt
      filter_upwards [heventual] with q' hq'
      intro heq
      exact (ne_of_lt hq' heq.symm).elim

/-! ## Instantiation at the exact scalar successor -/

/-- Joint evaluation of the elevated incoming phase polynomial. -/
def spectralElevatedEvalP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) (qt : ℝ × ℝ) : ℝ :=
  (oneStepElevatedP distance (source.P qt.1)).eval qt.2

/-- Joint evaluation of the elevated partner phase polynomial. -/
def spectralElevatedEvalQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) (qt : ℝ × ℝ) : ℝ :=
  (oneStepElevatedQ distance (source.Q qt.1)).eval qt.2

theorem spectralElevatedEvalP_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance t : ℝ) :
    AnalyticAt ℝ (spectralElevatedEvalP source distance)
      (source.parameter, t) := by
  unfold spectralElevatedEvalP oneStepElevatedP
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact (analyticAt_snd.sub analyticAt_const).mul
    (source.evalP_analyticAt t)

theorem spectralElevatedEvalQ_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance t : ℝ) :
    AnalyticAt ℝ (spectralElevatedEvalQ source distance)
      (source.parameter, t) := by
  unfold spectralElevatedEvalQ oneStepElevatedQ
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact (analyticAt_snd.sub analyticAt_const).mul
    (source.evalQ_analyticAt t)

private theorem spectralElevatedTargetRoot_eq {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter)
    (i : Fin (2 * (r + 1))) :
    spectralElevatedEvalP source scalar.distance
          (source.parameter, scalar.target.factor.root i) *
        spectralElevatedEvalQ source scalar.distance
          (source.parameter, scalar.target.factor.root i) =
      oneStepElevatedC scalar.distance source.C0 := by
  have hroot := scalar.target.factor.root_eq i
  rw [scalar.target_P_eq, scalar.target_Q_eq, scalar.target_C0_eq] at hroot
  simpa [spectralElevatedEvalP, spectralElevatedEvalQ,
    SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
    SpectralElevatableHopfConfiguration.scalarFactorAtParameter] using hroot

theorem spectralElevatedTargetRoot_simple {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter)
    (i : Fin (2 * (r + 1))) :
    deriv (fun t ↦
      spectralElevatedEvalP source scalar.distance
          (source.parameter, t) *
        spectralElevatedEvalQ source scalar.distance
          (source.parameter, t)) (scalar.target.factor.root i) ≠ 0 := by
  have hsimple := scalar.target.factor.root_simple i
  rw [scalar.target_P_eq, scalar.target_Q_eq] at hsimple
  simpa [spectralElevatedEvalP, spectralElevatedEvalQ,
    SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
    SpectralElevatableHopfConfiguration.scalarFactorAtParameter] using hsimple

/-- The full analytic equality-root family at a fixed, explicit elevated
distance.  Its labels agree at the base parameter with the exact positive
scalar successor. -/
def spectralElevatedEqualityRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter) :
    ℝ → Fin (2 * (r + 1)) → ℝ :=
  analyticParameterizedSheetRootFamily
    (spectralElevatedEvalP source scalar.distance)
    (spectralElevatedEvalQ source scalar.distance)
    (oneStepElevatedC scalar.distance source.C0) 1 source.parameter
    scalar.target.factor.root
    (fun i ↦ spectralElevatedEvalP_analyticAt source scalar.distance
      (scalar.target.factor.root i))
    (fun i ↦ spectralElevatedEvalQ_analyticAt source scalar.distance
      (scalar.target.factor.root i))
    (spectralElevatedTargetRoot_simple source scalar)

/-- Bundle for the exact analytic root germ produced by one
scalar elevation. -/
structure SpectralAnalyticQRootGerm {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  scalar : PositiveScalarPhaseElevationWitness
    source.positiveScalarPhaseAtParameter
  root : ℝ → Fin (2 * (r + 1)) → ℝ
  root_eq : root = spectralElevatedEqualityRoot source scalar
  root_analyticAt : AnalyticAt ℝ root source.parameter
  root_at_parameter : root source.parameter = scalar.target.factor.root
  sheet_eventually : ∀ᶠ q in nhds source.parameter, ∀ i,
    (oneStepElevatedP scalar.distance (source.P q)).eval (root q i) *
        (oneStepElevatedQ scalar.distance (source.Q q)).eval (root q i) =
      oneStepElevatedC scalar.distance source.C0
  root_injective_eventually : ∀ᶠ q in nhds source.parameter,
    Function.Injective (root q)

/-- Every exact positive scalar successor canonically determines the full
analytic `q`-root germ at the same retained distance. -/
def spectralAnalyticQRootGermOfScalarWitness {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (scalar : PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter) :
    SpectralAnalyticQRootGerm source := by
  let hP : ∀ i : Fin (2 * (r + 1)), AnalyticAt ℝ
      (spectralElevatedEvalP source scalar.distance)
      (source.parameter, scalar.target.factor.root i) :=
    fun i ↦ spectralElevatedEvalP_analyticAt source scalar.distance
      (scalar.target.factor.root i)
  let hQ : ∀ i : Fin (2 * (r + 1)), AnalyticAt ℝ
      (spectralElevatedEvalQ source scalar.distance)
      (source.parameter, scalar.target.factor.root i) :=
    fun i ↦ spectralElevatedEvalQ_analyticAt source scalar.distance
      (scalar.target.factor.root i)
  let hsimple := spectralElevatedTargetRoot_simple source scalar
  let root := spectralElevatedEqualityRoot source scalar
  refine
    { scalar := scalar
      root := root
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
      (C0 := oneStepElevatedC scalar.distance source.C0) (sheet := 1)
      hP hQ (fun i ↦ by
        simpa using spectralElevatedTargetRoot_eq source scalar i) hsimple
    filter_upwards [hsolve] with q hq
    intro i
    have hi :
        (oneStepElevatedP scalar.distance (source.P q)).eval (root q i) *
            (oneStepElevatedQ scalar.distance (source.Q q)).eval (root q i) -
          oneStepElevatedC scalar.distance source.C0 = 0 := by
      simpa [analyticParameterizedSheetResidual,
        spectralElevatedEvalP, spectralElevatedEvalQ,
        root, spectralElevatedEqualityRoot] using hq i
    exact sub_eq_zero.mp hi
  · simpa [root, spectralElevatedEqualityRoot] using
      (analyticParameterizedSheetRootFamily_eventually_injective
        (C0 := oneStepElevatedC scalar.distance source.C0) (sheet := 1)
        hP hQ hsimple scalar.target.factor.root_injective)

/-- The carrier therefore has a full analytic elevated
equality-root germ with an explicit positive distance. -/
theorem SpectralElevatableHopfConfiguration.exists_analyticQRootGerm
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralAnalyticQRootGerm source) := by
  rcases source.exists_elevatedRootFactorWitness with ⟨scalar⟩
  exact ⟨spectralAnalyticQRootGermOfScalarWitness source scalar⟩

theorem SpectralAnalyticQRootGerm.distance_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    0 < germ.scalar.distance :=
  germ.scalar.distance_pos

/-! ## Core/removed split and local exact factorization -/

/-- The first `r+3` labels of the elevated equality sheet are the retained
core roots. -/
def SpectralAnalyticQRootGerm.coreRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ℝ → Fin ((r + 1) + 2) → ℝ :=
  fun q i ↦
    let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
      have hr := source.restart_ge_four
      omega
    germ.root q (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))

/-- The remaining `r-1` equality labels form the elevated complementary
factor. -/
def SpectralAnalyticQRootGerm.removedRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ℝ → Fin ((r + 1) - 2) → ℝ :=
  fun q i ↦
    let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
      have hr := source.restart_ge_four
      omega
    germ.root q (Fin.cast split (Fin.natAdd ((r + 1) + 2) i))

private theorem analyticAt_pi_apply_sf
    {n : ℕ} (i : Fin n) (w : Fin n → ℝ) :
    AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

theorem SpectralAnalyticQRootGerm.coreRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source)
    (i : Fin ((r + 1) + 2)) :
    AnalyticAt ℝ (fun q ↦ germ.coreRoot q i) source.parameter := by
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  change AnalyticAt ℝ
    ((fun v : Fin (2 * (r + 1)) → ℝ ↦
      v (Fin.cast split (Fin.castAdd ((r + 1) - 2) i))) ∘ germ.root)
      source.parameter
  exact (analyticAt_pi_apply_sf _ (germ.root source.parameter)).comp
    germ.root_analyticAt

theorem SpectralAnalyticQRootGerm.removedRoot_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source)
    (i : Fin ((r + 1) - 2)) :
    AnalyticAt ℝ (fun q ↦ germ.removedRoot q i) source.parameter := by
  let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
    have hr := source.restart_ge_four
    omega
  change AnalyticAt ℝ
    ((fun v : Fin (2 * (r + 1)) → ℝ ↦
      v (Fin.cast split (Fin.natAdd ((r + 1) + 2) i))) ∘ germ.root)
      source.parameter
  exact (analyticAt_pi_apply_sf _ (germ.root source.parameter)).comp
    germ.root_analyticAt

theorem SpectralAnalyticQRootGerm.coreRoot_injective_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ∀ᶠ q in nhds source.parameter, Function.Injective (germ.coreRoot q) := by
  filter_upwards [germ.root_injective_eventually] with q hq
  exact hq.comp ((Fin.cast_injective _).comp
    (Fin.castAdd_injective ((r + 1) + 2) ((r + 1) - 2)))

theorem SpectralAnalyticQRootGerm.removedRoot_injective_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ∀ᶠ q in nhds source.parameter,
      Function.Injective (germ.removedRoot q) := by
  filter_upwards [germ.root_injective_eventually] with q hq
  exact hq.comp ((Fin.cast_injective _).comp
    (Fin.natAdd_injective ((r + 1) - 2) ((r + 1) + 2)))

theorem SpectralAnalyticQRootGerm.core_removed_ne_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ∀ᶠ q in nhds source.parameter, ∀ i j,
      germ.coreRoot q i ≠ germ.removedRoot q j := by
  filter_upwards [germ.root_injective_eventually] with q hq
  intro i j heq
  have hindex := hq heq
  have hval := congrArg Fin.val hindex
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- The elevated core factor associated with the analytic root germ. -/
def SpectralAnalyticQRootGerm.delta
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) (q : ℝ) : ℝ[X] :=
  scalarHopfDelta (r := r + 1) germ.coreRoot q

/-- The elevated complementary equality factor. -/
def SpectralAnalyticQRootGerm.H
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) (q : ℝ) : ℝ[X] :=
  scalarHopfH (r := r + 1) germ.removedRoot q

/-- Locally in `q`, the complete analytic root family exhausts the monic
elevated equality-sheet polynomial. -/
theorem SpectralAnalyticQRootGerm.full_factorization_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ∀ᶠ q in nhds source.parameter,
      oneStepElevatedP germ.scalar.distance (source.P q) *
          oneStepElevatedQ germ.scalar.distance (source.Q q) -
          C (oneStepElevatedC germ.scalar.distance source.C0) =
        ∏ i : Fin (2 * (r + 1)), (X - C (germ.root q i)) := by
  filter_upwards [source.parameterDomain_mem_nhds, germ.sheet_eventually,
    germ.root_injective_eventually] with q hdomain hsheet hinjective
  let f := oneStepElevatedP germ.scalar.distance (source.P q) *
      oneStepElevatedQ germ.scalar.distance (source.Q q) -
      C (oneStepElevatedC germ.scalar.distance source.C0)
  have hf := oneStepElevatedMinusPolynomial_isMonicOfDegree
    (source.P_monic_on q hdomain) (source.Q_monic_on q hdomain)
      germ.scalar.distance source.C0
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

/-- The local full factorization splits in the intended core/removed label
order. -/
theorem SpectralAnalyticQRootGerm.factorization_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (germ : SpectralAnalyticQRootGerm source) :
    ∀ᶠ q in nhds source.parameter,
      oneStepElevatedP germ.scalar.distance (source.P q) *
          oneStepElevatedQ germ.scalar.distance (source.Q q) -
          C (oneStepElevatedC germ.scalar.distance source.C0) =
        germ.delta q * germ.H q := by
  filter_upwards [germ.full_factorization_eventually] with q hfactor
  rw [hfactor]
  unfold SpectralAnalyticQRootGerm.delta
    SpectralAnalyticQRootGerm.H scalarHopfDelta scalarHopfH
    SpectralAnalyticQRootGerm.coreRoot
    SpectralAnalyticQRootGerm.removedRoot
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
