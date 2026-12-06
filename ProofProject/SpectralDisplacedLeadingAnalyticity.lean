module

public import ProofProject.SpectralDisplacedActualEquilibriumNeighborhood
public import ProofProject.SpectralCriticalOrientation

@[expose] public section


/-!
# Analyticity of the displaced successor leading family

This file supplies the two analytic fields needed to package the actual
degree-elevated scalar family as an `AnalyticVisibleHopfFamilySeed`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The four scalar-coordinate blocks in `scalarHopfLeadingField`, before the
fixed continuous-linear state join.  Naming this expression keeps the
analyticity proof from repeatedly reducing the full flattened `Fin` state. -/
def scalarHopfLeadingFieldPieces {r : ℕ} (hr : 2 ≤ r)
    (P Q : ℝ → ℝ[X]) (C0 : ℝ) (germ : ScalarHopfLeadingGerm r)
    (qz : ℝ × (Fin (r + 3) → ℝ)) :
    ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) :=
  let q := qz.1
  let z := qz.2
  let a := scalarHopfStateA z
  let u := scalarHopfStateU z
  let B := scalarHopfStateB z
  let phi := scalarHopfStatePhi z
  let Delta := scalarHopfDelta germ.coreRoot q
  let kappa := 2 * Delta.eval a / C0
  ((kappa * u,
    u + germ.beta (q, a) * u ^ 2 +
      ∑ g : Fin 2, germ.amplitude q g * Real.exp (phi g) *
        scalarHopfNormalCoeff P Q germ.externalRoot q a g),
    ((fun j ↦ B j + germ.qTwo (q, a) j * u ^ 2 +
      ∑ g : Fin 2, germ.amplitude q g * Real.exp (phi g) *
        germ.tangent q a g j),
      fun h ↦ 2 + scalarHopfEll germ.coreRoot germ.externalRoot C0 q a h * u +
        scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 q h B))

theorem scalarHopfLeadingField_eq_stateJoinCLM {r : ℕ} (hr : 2 ≤ r)
    (P Q : ℝ → ℝ[X]) (C0 : ℝ) (germ : ScalarHopfLeadingGerm r) :
    scalarHopfLeadingField hr P Q C0 germ =
      scalarHopfStateJoinCLM hr ∘
        scalarHopfLeadingFieldPieces hr P Q C0 germ := by
  funext qz
  rfl

/-- The displaced successor equilibrium is analytic in the family
parameter. The quadratic coefficients do not enter the equilibrium. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingGerm_equilibrium_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    AnalyticAt ℝ
      ((germ.leadingGerm beta qTwo).equilibrium source.restart_succ_ge_two)
      point.parameter := by
  let leading := germ.leadingGerm beta qTwo
  have hpair : AnalyticAt ℝ (fun q ↦ (q, germ.recovery q))
      point.parameter := analyticAt_id.prod germ.recovery_analyticAt
  have htangent (g : Fin 2) (j : Fin ((r + 1) - 1)) : AnalyticAt ℝ
      (fun q ↦ germ.tangent q (germ.recovery q) g j)
      point.parameter := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j) ∘
        fun q ↦ (q, germ.recovery q)) point.parameter
    exact (germ.tangent_analyticAt_joint g j).comp
      (f := fun q ↦ (q, germ.recovery q)) hpair
  have hcriticalB : AnalyticAt ℝ (fun q ↦ leading.criticalB q)
      point.parameter := by
    apply AnalyticAt.pi
    intro j
    change AnalyticAt ℝ
      (fun q ↦ -∑ g : Fin 2,
        germ.amplitude q g * germ.tangent q (germ.recovery q) g j)
      point.parameter
    exact (Finset.univ.analyticAt_fun_sum fun g _ ↦
      (germ.amplitude_analyticAt g).mul (htangent g j)).neg
  have hpieces : AnalyticAt ℝ
      (fun q ↦ ((germ.recovery q, (0 : ℝ)),
        (leading.criticalB q, (0 : Fin 2 → ℝ)))) point.parameter :=
    (germ.recovery_analyticAt.prod analyticAt_const).prod
      (hcriticalB.prod analyticAt_const)
  change AnalyticAt ℝ
    (scalarHopfStateJoinCLM source.restart_succ_ge_two ∘
      fun q ↦ ((germ.recovery q, (0 : ℝ)),
        (leading.criticalB q, (0 : Fin 2 → ℝ)))) point.parameter
  exact ((scalarHopfStateJoinCLM source.restart_succ_ge_two).analyticAt _).comp
    hpieces

/-- The scalar coefficient germs entering the successor leading field are
jointly analytic in the family parameter and recovery coordinate. -/
structure SpectralDisplacedLeadingCoefficientAnalyticity
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) : Prop where
  kappa : AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ 2 *
      (scalarHopfDelta germ.coreRoot qa.1).eval qa.2 / germ.elevatedC0)
    (point.parameter, germ.recovery point.parameter)
  amplitude : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ germ.amplitude qa.1 g)
    (point.parameter, germ.recovery point.parameter)
  normal : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ scalarHopfNormalCoeff
      germ.elevatedP germ.elevatedQ germ.externalRoot qa.1 qa.2 g)
    (point.parameter, germ.recovery point.parameter)
  tangent : ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1), AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j)
    (point.parameter, germ.recovery point.parameter)
  ell : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ scalarHopfEll germ.coreRoot
      germ.externalRoot germ.elevatedC0 qa.1 qa.2 g)
    (point.parameter, germ.recovery point.parameter)
  externalRoot : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ germ.externalRoot qa.1 g)
    (point.parameter, germ.recovery point.parameter)
  deltaExternal : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qa : ℝ × ℝ ↦ (scalarHopfDelta germ.coreRoot qa.1).eval
      (germ.externalRoot qa.1 g))
    (point.parameter, germ.recovery point.parameter)

theorem SpectralDisplacedAnalyticFullRootGerm.leadingCoefficients_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    SpectralDisplacedLeadingCoefficientAnalyticity germ := by
  let qa₀ : ℝ × ℝ :=
    (point.parameter, germ.recovery point.parameter)
  have hcore (i : Fin ((r + 1) + 2)) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ germ.coreRoot qa.1 i) qa₀ := by
    change AnalyticAt ℝ ((fun q ↦ germ.coreRoot q i) ∘ Prod.fst) qa₀
    exact (germ.coreRoot_analyticAt i).comp
      (f := Prod.fst) analyticAt_fst
  have hext (g : Fin 2) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ germ.externalRoot qa.1 g) qa₀ :=
    germ.externalRoot_analyticAt_joint g
  have hdelta : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (scalarHopfDelta germ.coreRoot qa.1).eval qa.2) qa₀ := by
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      analyticAt_snd.sub (hcore i)
    simpa [scalarHopfDelta, eval_prod] using hprod
  have hdeltaExt (g : Fin 2) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (scalarHopfDelta germ.coreRoot qa.1).eval
          (germ.externalRoot qa.1 g)) qa₀ := by
    have hprod := Finset.univ.analyticAt_fun_prod fun i _ ↦
      (hext g).sub (hcore i)
    simpa [scalarHopfDelta, eval_prod] using hprod
  have hPa : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (germ.elevatedP qa.1).eval qa.2) qa₀ := by
    change AnalyticAt ℝ
      (spectralElevatedEvalP source point.epsilon⁻¹) qa₀
    simpa [qa₀] using
      point.elevatedEvalP_analyticAt (germ.recovery point.parameter)
  have hQa : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ (germ.elevatedQ qa.1).eval qa.2) qa₀ := by
    change AnalyticAt ℝ
      (spectralElevatedEvalQ source point.epsilon⁻¹) qa₀
    simpa [qa₀] using
      point.elevatedEvalQ_analyticAt (germ.recovery point.parameter)
  have hPx (g : Fin 2) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (germ.elevatedP qa.1).eval (germ.externalRoot qa.1 g)) qa₀ := by
    have hgraph : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ (qa.1, germ.externalRoot qa.1 g)) qa₀ :=
      analyticAt_fst.prod (hext g)
    change AnalyticAt ℝ
      (spectralElevatedEvalP source point.epsilon⁻¹ ∘
        fun qa : ℝ × ℝ ↦ (qa.1, germ.externalRoot qa.1 g)) qa₀
    exact (point.elevatedEvalP_analyticAt
      (germ.externalRoot point.parameter g)).comp_of_eq hgraph (by simp [qa₀])
  have hQx (g : Fin 2) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (germ.elevatedQ qa.1).eval (germ.externalRoot qa.1 g)) qa₀ := by
    have hgraph : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ (qa.1, germ.externalRoot qa.1 g)) qa₀ :=
      analyticAt_fst.prod (hext g)
    change AnalyticAt ℝ
      (spectralElevatedEvalQ source point.epsilon⁻¹ ∘
        fun qa : ℝ × ℝ ↦ (qa.1, germ.externalRoot qa.1 g)) qa₀
    exact (point.elevatedEvalQ_analyticAt
      (germ.externalRoot point.parameter g)).comp_of_eq hgraph (by simp [qa₀])
  refine
    { kappa := ?_
      amplitude := ?_
      normal := ?_
      tangent := germ.tangent_analyticAt_joint
      ell := ?_
      externalRoot := hext
      deltaExternal := hdeltaExt }
  · exact (analyticAt_const.mul hdelta).div analyticAt_const
      germ.elevatedC0_pos.ne'
  · intro g
    change AnalyticAt ℝ ((fun q ↦ germ.amplitude q g) ∘ Prod.fst) qa₀
    exact (germ.amplitude_analyticAt g).comp
      (f := Prod.fst) analyticAt_fst
  · intro g
    have hxa : germ.externalRoot point.parameter g -
        germ.recovery point.parameter ≠ 0 :=
      sub_ne_zero.mpr (germ.external_eval_ne_eventually.self_of_nhds g)
    have hPbase : (germ.elevatedP point.parameter).eval
        (germ.recovery point.parameter) ≠ 0 :=
      germ.elevatedP_eval_ne_eventually.self_of_nhds
    have hQbase : (germ.elevatedQ point.parameter).eval
        (germ.recovery point.parameter) ≠ 0 :=
      germ.elevatedQ_eval_ne_eventually.self_of_nhds
    unfold scalarHopfNormalCoeff
    exact ((analyticAt_const.mul (hPx g)).div
      ((hext g).sub analyticAt_snd) hxa).mul
        (((hPx g).div hPa hPbase).sub ((hQx g).div hQa hQbase))
  · intro g
    have hxa : germ.externalRoot point.parameter g -
        germ.recovery point.parameter ≠ 0 :=
      sub_ne_zero.mpr (germ.external_eval_ne_eventually.self_of_nhds g)
    unfold scalarHopfEll
    exact (analyticAt_const.mul ((hdeltaExt g).sub hdelta)).div
      ((hext g).sub analyticAt_snd) hxa

/-- Assemble analyticity of the four leading-field blocks from analyticity of
their scalar coefficient functions. This leaves all
spectral denominator work to the caller. -/
theorem scalarHopfLeadingFieldPieces_analyticAt_of_coefficients
    {r : ℕ} (hr : 2 ≤ r) (P Q : ℝ → ℝ[X]) (C0 : ℝ)
    (germ : ScalarHopfLeadingGerm r)
    (x : ℝ × (Fin (r + 3) → ℝ))
    (hu : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateU qz.2) x)
    (hB : ∀ j : Fin (r - 1), AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateB qz.2 j) x)
    (hphi : ∀ g : Fin 2, AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStatePhi qz.2 g) x)
    (hkappa : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        2 * (scalarHopfDelta germ.coreRoot qz.1).eval
          (scalarHopfStateA qz.2) / C0) x)
    (hbeta : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        germ.beta (qz.1, scalarHopfStateA qz.2)) x)
    (hqTwo : ∀ j : Fin (r - 1), AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        germ.qTwo (qz.1, scalarHopfStateA qz.2) j) x)
    (hamp : ∀ g : Fin 2, AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ germ.amplitude qz.1 g) x)
    (hnormal : ∀ g : Fin 2, AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        scalarHopfNormalCoeff P Q germ.externalRoot qz.1
          (scalarHopfStateA qz.2) g) x)
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1), AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        germ.tangent qz.1 (scalarHopfStateA qz.2) g j) x)
    (hell : ∀ g : Fin 2, AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        scalarHopfEll germ.coreRoot germ.externalRoot C0 qz.1
          (scalarHopfStateA qz.2) g) x)
    (hDApply : ∀ g : Fin 2, AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 qz.1 g
          (scalarHopfStateB qz.2)) x) :
    AnalyticAt ℝ (scalarHopfLeadingFieldPieces hr P Q C0 germ) x := by
  unfold scalarHopfLeadingFieldPieces
  exact
    ((hkappa.mul hu).prod
      ((hu.add (hbeta.mul (hu.pow 2))).add
        (Finset.univ.analyticAt_fun_sum fun g _ ↦
          ((hamp g).mul ((hphi g).rexp')).mul (hnormal g)))).prod
      ((AnalyticAt.pi fun j ↦
        ((hB j).add ((hqTwo j).mul (hu.pow 2))).add
          (Finset.univ.analyticAt_fun_sum fun g _ ↦
            ((hamp g).mul ((hphi g).rexp')).mul (htangent g j))).prod
        (AnalyticAt.pi fun g ↦
          (analyticAt_const.add ((hell g).mul hu)).add (hDApply g)))

def SpectralDisplacedAnalyticFullRootGerm.leadingOrigin
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    ℝ × (Fin ((r + 1) + 3) → ℝ) :=
  (point.parameter, (germ.leadingGerm beta qTwo).equilibrium
    source.restart_succ_ge_two point.parameter)

/-- Analyticity of every scalar coefficient after pulling it back from
`(q,a)` to the full parameter-state space. -/
structure SpectralDisplacedLeadingLiftedAnalyticity
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (x : ℝ × (Fin ((r + 1) + 3) → ℝ)) : Prop where
  stateU : AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦ scalarHopfStateU qz.2)
    x
  stateB : ∀ j : Fin ((r + 1) - 1), AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦ scalarHopfStateB qz.2 j)
    x
  statePhi : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦ scalarHopfStatePhi qz.2 g)
    x
  kappa : AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      2 * (scalarHopfDelta germ.coreRoot qz.1).eval
        (scalarHopfStateA qz.2) / germ.elevatedC0)
    x
  beta : AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      beta (qz.1, scalarHopfStateA qz.2))
    x
  qTwo : ∀ j : Fin ((r + 1) - 1), AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      qTwo (qz.1, scalarHopfStateA qz.2) j)
    x
  amplitude : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦ germ.amplitude qz.1 g)
    x
  normal : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot qz.1 (scalarHopfStateA qz.2) g)
    x
  tangent : ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1), AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      germ.tangent qz.1 (scalarHopfStateA qz.2) g j)
    x
  ell : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      scalarHopfEll germ.coreRoot germ.externalRoot germ.elevatedC0 qz.1
        (scalarHopfStateA qz.2) g)
    x
  dApply : ∀ g : Fin 2, AnalyticAt ℝ
    (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 qz.1 g (scalarHopfStateB qz.2))
    x

def scalarHopfParameterStateToQA {n : ℕ}
    (qz : ℝ × (Fin (n + 3) → ℝ)) : ℝ × ℝ :=
  (qz.1, scalarHopfStateA qz.2)

theorem scalarHopfParameterStateCoordinate_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) (i : Fin (n + 3)) :
    AnalyticAt ℝ (fun qz : ℝ × (Fin (n + 3) → ℝ) ↦ qz.2 i) x := by
  let proj : (Fin (n + 3) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) i
  change AnalyticAt ℝ (proj ∘ Prod.snd) x
  exact (proj.analyticAt x.2).comp analyticAt_snd

theorem scalarHopfParameterStateA_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) :
    AnalyticAt ℝ (fun qz : ℝ × (Fin (n + 3) → ℝ) ↦
      scalarHopfStateA qz.2) x := by
  simpa [scalarHopfStateA] using
    scalarHopfParameterStateCoordinate_analyticAt x 0

theorem scalarHopfParameterStateU_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) :
    AnalyticAt ℝ (fun qz : ℝ × (Fin (n + 3) → ℝ) ↦
      scalarHopfStateU qz.2) x := by
  simpa [scalarHopfStateU] using
    scalarHopfParameterStateCoordinate_analyticAt x 1

theorem scalarHopfParameterStateB_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) (j : Fin (n - 1)) :
    AnalyticAt ℝ (fun qz : ℝ × (Fin (n + 3) → ℝ) ↦
      scalarHopfStateB qz.2 j) x := by
  simpa [scalarHopfStateB] using
    scalarHopfParameterStateCoordinate_analyticAt x
      ⟨(j : ℕ) + 2, by omega⟩

theorem scalarHopfParameterStatePhi_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) (g : Fin 2) :
    AnalyticAt ℝ (fun qz : ℝ × (Fin (n + 3) → ℝ) ↦
      scalarHopfStatePhi qz.2 g) x := by
  simpa [scalarHopfStatePhi] using
    scalarHopfParameterStateCoordinate_analyticAt x
      ⟨n + 1 + (g : ℕ), by omega⟩

theorem scalarHopfParameterStateToQA_analyticAt
    {n : ℕ} (x : ℝ × (Fin (n + 3) → ℝ)) :
    AnalyticAt ℝ (@scalarHopfParameterStateToQA n) x :=
  analyticAt_fst.prod (scalarHopfParameterStateA_analyticAt x)

theorem SpectralDisplacedAnalyticFullRootGerm.leadingDApply_analyticAt_of_toQA
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (origin : ℝ × (Fin ((r + 1) + 3) → ℝ))
    (horigin : scalarHopfParameterStateToQA origin =
      (point.parameter, germ.recovery point.parameter))
    (g : Fin 2) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
        scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
          germ.externalRoot germ.elevatedC0 qz.1 g
          (scalarHopfStateB qz.2)) origin := by
  let toQA := @scalarHopfParameterStateToQA (r + 1)
  have htoQA : AnalyticAt ℝ toQA origin :=
    scalarHopfParameterStateToQA_analyticAt origin
  have hcoeff := germ.leadingCoefficients_analyticAt
  have hext : AnalyticAt ℝ
      (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
        germ.externalRoot qz.1 g) origin := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.externalRoot qa.1 g) ∘ toQA) origin
    exact (hcoeff.externalRoot g).comp_of_eq htoQA horigin
  have hdeltaExt : AnalyticAt ℝ
      (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
        (scalarHopfDelta germ.coreRoot qz.1).eval
          (germ.externalRoot qz.1 g)) origin := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ (scalarHopfDelta germ.coreRoot qa.1).eval
        (germ.externalRoot qa.1 g)) ∘ toQA) origin
    exact (hcoeff.deltaExternal g).comp_of_eq htoQA horigin
  have hB (j : Fin ((r + 1) - 1)) :=
    scalarHopfParameterStateB_analyticAt origin j
  have hHVariation : AnalyticAt ℝ
      (fun qz : ℝ × (Fin ((r + 1) + 3) → ℝ) ↦
        (scalarHopfHVariation source.restart_succ_ge_two
          (scalarHopfStateB qz.2)).eval (germ.externalRoot qz.1 g)) origin := by
    have hsum := Finset.univ.analyticAt_fun_sum fun j _ ↦
      (hB (scalarHopfHIndex source.restart_succ_ge_two j)).mul
        (hext.pow (j : ℕ))
    simpa [scalarHopfHVariation, eval_finsetSum] using hsum
  unfold scalarHopfDApply
  exact analyticAt_const.mul
    (hdeltaExt.mul hHVariation |>.add
      (analyticAt_const.mul
        (hB (scalarHopfCIndex source.restart_succ_ge_two))))



/-- Pull all spectral coefficient analyticity to a parameter-state
base whose `(q,a)` projection is the displaced recovery point. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingFieldLifted_analyticAt_of_toQA
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (origin : ℝ × (Fin ((r + 1) + 3) → ℝ))
    (horigin : (origin.1, scalarHopfStateA origin.2) =
      (point.parameter, germ.recovery point.parameter))
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    SpectralDisplacedLeadingLiftedAnalyticity germ beta qTwo origin := by
  let toQA := @scalarHopfParameterStateToQA (r + 1)
  have htoQA : AnalyticAt ℝ toQA origin :=
    scalarHopfParameterStateToQA_analyticAt origin
  have htoQABase : toQA origin =
      (point.parameter, germ.recovery point.parameter) := by
    simpa only [toQA, scalarHopfParameterStateToQA] using horigin
  have liftQA {f : ℝ × ℝ → ℝ}
      (hf : AnalyticAt ℝ f
        (point.parameter, germ.recovery point.parameter)) :
      AnalyticAt ℝ (f ∘ toQA) origin :=
    hf.comp_of_eq htoQA htoQABase
  have hcoeff := germ.leadingCoefficients_analyticAt
  refine
    { stateU := scalarHopfParameterStateU_analyticAt origin
      stateB := scalarHopfParameterStateB_analyticAt origin
      statePhi := scalarHopfParameterStatePhi_analyticAt origin
      kappa := ?_
      beta := ?_
      qTwo := ?_
      amplitude := ?_
      normal := ?_
      tangent := ?_
      ell := ?_
      dApply := ?_ }
  · change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ 2 *
        (scalarHopfDelta germ.coreRoot qa.1).eval qa.2 /
          germ.elevatedC0) ∘ toQA) origin
    exact liftQA hcoeff.kappa
  · change AnalyticAt ℝ (beta ∘ toQA) origin
    exact hbeta.comp_of_eq htoQA htoQABase
  · intro j
    let proj : (Fin ((r + 1) - 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ (qTwo ∘ toQA)) origin
    exact (proj.analyticAt _).comp
      (hqTwo.comp_of_eq htoQA htoQABase)
  · intro g
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.amplitude qa.1 g) ∘ toQA) origin
    exact liftQA (hcoeff.amplitude g)
  · intro g
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfNormalCoeff
        germ.elevatedP germ.elevatedQ germ.externalRoot qa.1 qa.2 g) ∘
          toQA) origin
    exact liftQA (hcoeff.normal g)
  · intro g j
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j) ∘ toQA)
        origin
    exact liftQA (hcoeff.tangent g j)
  · intro g
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ scalarHopfEll germ.coreRoot
        germ.externalRoot germ.elevatedC0 qa.1 qa.2 g) ∘ toQA) origin
    exact liftQA (hcoeff.ell g)
  · intro g
    exact germ.leadingDApply_analyticAt_of_toQA origin
      (by simpa only [scalarHopfParameterStateToQA] using horigin) g

/-- Pull the coefficient analyticity to the displaced equilibrium. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingFieldLifted_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    SpectralDisplacedLeadingLiftedAnalyticity germ beta qTwo
      (germ.leadingOrigin beta qTwo) := by
  apply germ.leadingFieldLifted_analyticAt_of_toQA beta qTwo
    (germ.leadingOrigin beta qTwo)
  · simp [SpectralDisplacedAnalyticFullRootGerm.leadingOrigin,
      ScalarHopfLeadingGerm.equilibrium,
      SpectralDisplacedAnalyticFullRootGerm.leadingGerm]
  · exact hbeta
  · exact hqTwo

/-- The four pre-join coordinate blocks of the successor field are
jointly analytic at the displaced equilibrium. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingFieldPieces_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    AnalyticAt ℝ
      (scalarHopfLeadingFieldPieces source.restart_succ_ge_two
        germ.elevatedP germ.elevatedQ germ.elevatedC0
        (germ.leadingGerm beta qTwo))
      (germ.leadingOrigin beta qTwo) := by
  let h := germ.leadingFieldLifted_analyticAt beta qTwo hbeta hqTwo
  exact scalarHopfLeadingFieldPieces_analyticAt_of_coefficients
    source.restart_succ_ge_two germ.elevatedP germ.elevatedQ
      germ.elevatedC0 (germ.leadingGerm beta qTwo)
      (germ.leadingOrigin beta qTwo) h.stateU h.stateB h.statePhi h.kappa
      h.beta h.qTwo h.amplitude h.normal h.tangent h.ell h.dApply

/-- The complete successor leading field is jointly analytic at its
displaced equilibrium whenever the two freely supplied quadratic coefficient
germs are analytic there. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingField_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    AnalyticAt ℝ
      (scalarHopfLeadingField source.restart_succ_ge_two
        germ.elevatedP germ.elevatedQ germ.elevatedC0
        (germ.leadingGerm beta qTwo))
      (point.parameter,
        (germ.leadingGerm beta qTwo).equilibrium
          source.restart_succ_ge_two point.parameter) := by
  rw [scalarHopfLeadingField_eq_stateJoinCLM]
  exact ((scalarHopfStateJoinCLM source.restart_succ_ge_two).analyticAt _).comp
    (germ.leadingFieldPieces_analyticAt beta qTwo hbeta hqTwo)

end

end ProofProject
