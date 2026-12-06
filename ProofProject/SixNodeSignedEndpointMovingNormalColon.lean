module

public import ProofProject.SixNodeSignedEndpointMovingNormalReturn
public import ProofProject.SmoothCollisionPromotion

@[expose] public section


/-!
# Paired collision promotion in the moving-normal chart

The second signed endpoint chart has coordinates

`((x,y),(H,![zRho,zSigma]))`.

This module treats the last analytic input needed after the checked
outer divisions `DeltaRho = x^2 qRho` and `DeltaSigma = y^2 qSigma`.
The lower and upper arguments are the same after reflecting the two signed
amplitudes and the two normal coordinates, so one side-jet structure and one
promotion theorem are used twice.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

/-- Passive variables when the opposite signed amplitude is placed last.
The first real coordinate is the primary signed amplitude. -/
abbrev SixNodeSignedEndpointCollisionPassive :=
  ℝ × SixNodeBoundaryPassiveNormalSpace

/-- Put `y` last for the lower-root collision argument. -/
def sixNodeSignedEndpointLowerCollisionPack
    (p : SixNodeSignedEndpointCollisionPassive × ℝ) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((p.1.1, p.2), p.1.2)

/-- Inverse coordinate reorder for the lower-root collision argument. -/
def sixNodeSignedEndpointLowerCollisionUnpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointCollisionPassive × ℝ :=
  ((t.1.1, t.2), t.1.2)

/-- Put `x` last and use `y` as the primary amplitude for the reflected
upper-root collision argument. -/
def sixNodeSignedEndpointUpperCollisionPack
    (p : SixNodeSignedEndpointCollisionPassive × ℝ) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((p.2, p.1.1), p.1.2)

/-- Inverse coordinate reorder for the upper-root collision argument. -/
def sixNodeSignedEndpointUpperCollisionUnpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointCollisionPassive × ℝ :=
  ((t.1.2, t.2), t.1.1)

@[simp] theorem sixNodeSignedEndpointLowerCollisionPack_unpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    sixNodeSignedEndpointLowerCollisionPack
        (sixNodeSignedEndpointLowerCollisionUnpack t) = t := by
  rfl

@[simp] theorem sixNodeSignedEndpointLowerCollisionUnpack_pack
    (p : SixNodeSignedEndpointCollisionPassive × ℝ) :
    sixNodeSignedEndpointLowerCollisionUnpack
        (sixNodeSignedEndpointLowerCollisionPack p) = p := by
  rfl

@[simp] theorem sixNodeSignedEndpointUpperCollisionPack_unpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    sixNodeSignedEndpointUpperCollisionPack
        (sixNodeSignedEndpointUpperCollisionUnpack t) = t := by
  rfl

@[simp] theorem sixNodeSignedEndpointUpperCollisionUnpack_pack
    (p : SixNodeSignedEndpointCollisionPassive × ℝ) :
    sixNodeSignedEndpointUpperCollisionUnpack
        (sixNodeSignedEndpointUpperCollisionPack p) = p := by
  rfl

/-- The common passive base after either collision reorder. -/
def sixNodeSignedEndpointCollisionPassiveBase
    (target0 : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointCollisionPassive :=
  (0, target0.2)

/-- A single oriented first-jet package.  `primary` is the normal which
appears linearly, while `opposite` is the normal whose pure contribution is
quadratic.  The last real coordinate is the opposite signed amplitude.

The only non-formal analytic field is the regularity and face symmetry of
`C₂`; `SmoothCollisionPromotion` turns it into the required squared
opposite-amplitude factor. -/
structure SixNodeSignedEndpointCollisionSideJet
    (q : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (pack : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointParameterizedTarget)
    (p₀ : SixNodeSignedEndpointCollisionPassive)
    (primary opposite : Fin 2) where
  principal : ℝ
  L : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  A₂ : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  B₂ : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  C₂ : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  L_continuousAt : ContinuousAt L (p₀, 0)
  A₂_continuousAt : ContinuousAt A₂ (p₀, 0)
  B₂_continuousAt : ContinuousAt B₂ (p₀, 0)
  C₂_contDiffAt : ContDiffAt ℝ 2 C₂ (p₀, 0)
  C₂_oppositeFace : ∀ᶠ p in nhds p₀, C₂ (p, 0) = 0
  C₂_even :
    (fun p : SixNodeSignedEndpointCollisionPassive × ℝ ↦
      C₂ (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] C₂
  firstJet : ∀ᶠ p in nhds (p₀, 0),
    q (pack p) =
      p.1.2.2 primary * L p +
        p.1.2.2 primary ^ 2 * A₂ p +
        p.1.2.2 primary * p.1.2.2 opposite * B₂ p +
        p.1.2.2 opposite ^ 2 * C₂ p
  L_base : L (p₀, 0) = principal

/-- One oriented side jet promotes to the exact colon form. -/
theorem SixNodeSignedEndpointCollisionSideJet.exists_promoted
    {q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {pack : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointParameterizedTarget}
    {p₀ : SixNodeSignedEndpointCollisionPassive}
    {primary opposite : Fin 2}
    (jet : SixNodeSignedEndpointCollisionSideJet
      q pack p₀ primary opposite)
    (hnormal₀ : p₀.2.2 = 0) :
    ∃ A B : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      (∀ᶠ p in nhds (p₀, 0),
        q (pack p) = p.1.2.2 primary * A p +
          p.2 ^ 2 * p.1.2.2 opposite ^ 2 * B p) ∧
      A (p₀, 0) = jet.principal := by
  let z : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ :=
    fun p ↦ p.1.2.2 primary
  let s : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ :=
    fun p ↦ p.1.2.2 opposite
  have hz : ContinuousAt z (p₀, 0) := by
    dsimp [z]
    fun_prop
  have hs : ContinuousAt s (p₀, 0) := by
    dsimp [s]
    fun_prop
  have hz₀ : z (p₀, 0) = 0 := by
    have h := congrFun hnormal₀ primary
    simpa [z] using h
  have hs₀ : s (p₀, 0) = 0 := by
    have h := congrFun hnormal₀ opposite
    simpa [s] using h
  obtain ⟨A, B, hA, hB, hpromoted, hAbase⟩ :=
    exists_continuousAt_smoothCollisionPromotion
      jet.L_continuousAt jet.A₂_continuousAt jet.B₂_continuousAt
      hz hs hz₀ hs₀ jet.C₂_contDiffAt jet.C₂_oppositeFace
      jet.C₂_even jet.firstJet
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · simpa [z, s] using hpromoted
  · exact hAbase.trans jet.L_base

/-- The reflected pair of analytic jets needed for the two outer
quotients. The lower instance has `(primary,opposite)=(rho,sigma)` and the
upper instance has the reflected orientation `(sigma,rho)`. -/
structure SixNodeSignedEndpointMovingNormalCollisionJets
    (qRho qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (target0 : SixNodeSignedEndpointParameterizedTarget) where
  lower : SixNodeSignedEndpointCollisionSideJet qRho
    sixNodeSignedEndpointLowerCollisionPack
    (sixNodeSignedEndpointCollisionPassiveBase target0) 0 1
  upper : SixNodeSignedEndpointCollisionSideJet qSigma
    sixNodeSignedEndpointUpperCollisionPack
    (sixNodeSignedEndpointCollisionPassiveBase target0) 1 0

/-- The exact remaining local analytic datum: the available pair of
outer quotients, extended by the reflected collision jets. -/
structure SixNodeSignedEndpointMovingNormalOuterCollisionData
    (deltaRho deltaSigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (target0 : SixNodeSignedEndpointParameterizedTarget) where
  qRho : SixNodeSignedEndpointParameterizedTarget → ℝ
  qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ
  qRho_contDiffAt_four : ContDiffAt ℝ 4 qRho target0
  qSigma_contDiffAt_four : ContDiffAt ℝ 4 qSigma target0
  qRho_continuousAt : ContinuousAt qRho target0
  qSigma_continuousAt : ContinuousAt qSigma target0
  outerRho : ∀ᶠ t in nhds target0,
    deltaRho t = t.1.1 ^ 2 * qRho t
  outerSigma : ∀ᶠ t in nhds target0,
    deltaSigma t = t.1.2 ^ 2 * qSigma t
  collisionJets : SixNodeSignedEndpointMovingNormalCollisionJets
    qRho qSigma target0
  lowerPrincipal_eq_fderiv :
    collisionJets.lower.principal =
      (fderiv ℝ qRho target0)
        (((0, 0), (0, ![1, 0])) :
          SixNodeSignedEndpointParameterizedTarget)
  upperPrincipal_eq_fderiv :
    collisionJets.upper.principal =
      (fderiv ℝ qSigma target0)
        (((0, 0), (0, ![0, 1])) :
          SixNodeSignedEndpointParameterizedTarget)

/-- Local moving-normal form obtained after combining outer signed-amplitude
division with the reflected pair of collision promotions. -/
structure SixNodeSignedEndpointMovingNormalLocalColonDivision
    (deltaRho deltaSigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (target0 : SixNodeSignedEndpointParameterizedTarget)
    (lowerPrincipal upperPrincipal : ℝ) where
  lowerA : SixNodeSignedEndpointParameterizedTarget → ℝ
  lowerB : SixNodeSignedEndpointParameterizedTarget → ℝ
  upperA : SixNodeSignedEndpointParameterizedTarget → ℝ
  upperB : SixNodeSignedEndpointParameterizedTarget → ℝ
  lowerA_continuousAt : ContinuousAt lowerA target0
  lowerB_continuousAt : ContinuousAt lowerB target0
  upperA_continuousAt : ContinuousAt upperA target0
  upperB_continuousAt : ContinuousAt upperB target0
  lower_return : ∀ᶠ t in nhds target0,
    deltaRho t = t.1.1 ^ 2 *
      (t.2.2 0 * lowerA t + t.1.2 ^ 2 * t.2.2 1 ^ 2 * lowerB t)
  upper_return : ∀ᶠ t in nhds target0,
    deltaSigma t = t.1.2 ^ 2 *
      (t.2.2 1 * upperA t + t.1.1 ^ 2 * t.2.2 0 ^ 2 * upperB t)
  lowerA_base : lowerA target0 = lowerPrincipal
  upperA_base : upperA target0 = upperPrincipal

/-- The four promoted coefficient germs share one finite bound on a
possibly smaller target neighborhood.  This is the local compactness input
needed before taking a maximum over a finite boundary-chart cover. -/
theorem SixNodeSignedEndpointMovingNormalLocalColonDivision.exists_eventually_common_bound
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target0 : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target0 lowerPrincipal upperPrincipal) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in nhds target0,
      |division.lowerA t| ≤ B ∧ |division.lowerB t| ≤ B ∧
      |division.upperA t| ≤ B ∧ |division.upperB t| ≤ B := by
  let B := |division.lowerA target0| + |division.lowerB target0| +
    |division.upperA target0| + |division.upperB target0| + 4
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hLA : ∀ᶠ t in nhds target0,
      |division.lowerA t| < |division.lowerA target0| + 1 :=
    division.lowerA_continuousAt.abs
      (eventually_lt_nhds (lt_add_one _))
  have hLB : ∀ᶠ t in nhds target0,
      |division.lowerB t| < |division.lowerB target0| + 1 :=
    division.lowerB_continuousAt.abs
      (eventually_lt_nhds (lt_add_one _))
  have hUA : ∀ᶠ t in nhds target0,
      |division.upperA t| < |division.upperA target0| + 1 :=
    division.upperA_continuousAt.abs
      (eventually_lt_nhds (lt_add_one _))
  have hUB : ∀ᶠ t in nhds target0,
      |division.upperB t| < |division.upperB target0| + 1 :=
    division.upperB_continuousAt.abs
      (eventually_lt_nhds (lt_add_one _))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hLA, hLB, hUA, hUB] with t htLA htLB htUA htUB
  dsimp [B]
  constructor
  · linarith [abs_nonneg (division.lowerB target0),
      abs_nonneg (division.upperA target0),
      abs_nonneg (division.upperB target0)]
  constructor
  · linarith [abs_nonneg (division.lowerA target0),
      abs_nonneg (division.upperA target0),
      abs_nonneg (division.upperB target0)]
  constructor
  · linarith [abs_nonneg (division.lowerA target0),
      abs_nonneg (division.lowerB target0),
      abs_nonneg (division.upperB target0)]
  · linarith [abs_nonneg (division.lowerA target0),
      abs_nonneg (division.lowerB target0),
      abs_nonneg (division.upperA target0)]

/-- A single reusable theorem promotes both reflected side jets and combines
them with the established outer square factors. -/
theorem exists_sixNodeSignedEndpointMovingNormalLocalColonDivision
    {deltaRho deltaSigma qRho qSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target0 : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target0.1 = 0)
    (hnormal₀ : target0.2.2 = 0)
    (houterRho : ∀ᶠ t in nhds target0,
      deltaRho t = t.1.1 ^ 2 * qRho t)
    (houterSigma : ∀ᶠ t in nhds target0,
      deltaSigma t = t.1.2 ^ 2 * qSigma t)
    (jets : SixNodeSignedEndpointMovingNormalCollisionJets
      qRho qSigma target0) :
    Nonempty (SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target0
        jets.lower.principal jets.upper.principal) := by
  let p₀ := sixNodeSignedEndpointCollisionPassiveBase target0
  have hp₀normal : p₀.2.2 = 0 := by
    exact hnormal₀
  obtain ⟨lowerA', lowerB', hlowerA', hlowerB', hlower, hlowerBase⟩ :=
    jets.lower.exists_promoted hp₀normal
  obtain ⟨upperA', upperB', hupperA', hupperB', hupper, hupperBase⟩ :=
    jets.upper.exists_promoted hp₀normal
  let lowerA : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ lowerA' (sixNodeSignedEndpointLowerCollisionUnpack t)
  let lowerB : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ lowerB' (sixNodeSignedEndpointLowerCollisionUnpack t)
  let upperA : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ upperA' (sixNodeSignedEndpointUpperCollisionUnpack t)
  let upperB : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ upperB' (sixNodeSignedEndpointUpperCollisionUnpack t)
  have hlowerUnpack : ContinuousAt
      sixNodeSignedEndpointLowerCollisionUnpack target0 := by
    unfold sixNodeSignedEndpointLowerCollisionUnpack
    fun_prop
  have hupperUnpack : ContinuousAt
      sixNodeSignedEndpointUpperCollisionUnpack target0 := by
    unfold sixNodeSignedEndpointUpperCollisionUnpack
    fun_prop
  have hlowerUnpack₀ :
      sixNodeSignedEndpointLowerCollisionUnpack target0 = (p₀, 0) := by
    have hx : target0.1.1 = 0 := congrArg Prod.fst hamplitude₀
    have hy : target0.1.2 = 0 := congrArg Prod.snd hamplitude₀
    simp [p₀, sixNodeSignedEndpointCollisionPassiveBase,
      sixNodeSignedEndpointLowerCollisionUnpack, hx, hy]
  have hupperUnpack₀ :
      sixNodeSignedEndpointUpperCollisionUnpack target0 = (p₀, 0) := by
    have hx : target0.1.1 = 0 := congrArg Prod.fst hamplitude₀
    have hy : target0.1.2 = 0 := congrArg Prod.snd hamplitude₀
    simp [p₀, sixNodeSignedEndpointCollisionPassiveBase,
      sixNodeSignedEndpointUpperCollisionUnpack, hx, hy]
  have hlowerA : ContinuousAt lowerA target0 := by
    exact hlowerA'.comp_of_eq hlowerUnpack hlowerUnpack₀
  have hlowerB : ContinuousAt lowerB target0 := by
    exact hlowerB'.comp_of_eq hlowerUnpack hlowerUnpack₀
  have hupperA : ContinuousAt upperA target0 := by
    exact hupperA'.comp_of_eq hupperUnpack hupperUnpack₀
  have hupperB : ContinuousAt upperB target0 := by
    exact hupperB'.comp_of_eq hupperUnpack hupperUnpack₀
  have hlowerT : Tendsto sixNodeSignedEndpointLowerCollisionUnpack
      (nhds target0) (nhds (p₀, 0)) := by
    rw [← hlowerUnpack₀]
    exact hlowerUnpack.tendsto
  have hupperT : Tendsto sixNodeSignedEndpointUpperCollisionUnpack
      (nhds target0) (nhds (p₀, 0)) := by
    rw [← hupperUnpack₀]
    exact hupperUnpack.tendsto
  have hlower' := hlowerT.eventually hlower
  have hupper' := hupperT.eventually hupper
  refine ⟨{
    lowerA := lowerA
    lowerB := lowerB
    upperA := upperA
    upperB := upperB
    lowerA_continuousAt := hlowerA
    lowerB_continuousAt := hlowerB
    upperA_continuousAt := hupperA
    upperB_continuousAt := hupperB
    lower_return := ?_
    upper_return := ?_
    lowerA_base := ?_
    upperA_base := ?_ }⟩
  · filter_upwards [houterRho, hlower'] with t htOuter htColon
    rw [htOuter]
    change t.1.1 ^ 2 * qRho t = t.1.1 ^ 2 *
      (t.2.2 0 * lowerA t + t.1.2 ^ 2 * t.2.2 1 ^ 2 * lowerB t)
    have hq : qRho t =
        t.2.2 0 * lowerA t +
          t.1.2 ^ 2 * t.2.2 1 ^ 2 * lowerB t := by
      simpa [lowerA, lowerB,
        sixNodeSignedEndpointLowerCollisionPack,
        sixNodeSignedEndpointLowerCollisionUnpack] using htColon
    rw [hq]
  · filter_upwards [houterSigma, hupper'] with t htOuter htColon
    rw [htOuter]
    change t.1.2 ^ 2 * qSigma t = t.1.2 ^ 2 *
      (t.2.2 1 * upperA t + t.1.1 ^ 2 * t.2.2 0 ^ 2 * upperB t)
    have hq : qSigma t =
        t.2.2 1 * upperA t +
          t.1.1 ^ 2 * t.2.2 0 ^ 2 * upperB t := by
      simpa [upperA, upperB,
        sixNodeSignedEndpointUpperCollisionPack,
        sixNodeSignedEndpointUpperCollisionUnpack] using htColon
    rw [hq]
  · change lowerA'
      (sixNodeSignedEndpointLowerCollisionUnpack target0) = _
    rw [hlowerUnpack₀]
    exact hlowerBase
  · change upperA'
      (sixNodeSignedEndpointUpperCollisionUnpack target0) = _
    rw [hupperUnpack₀]
    exact hupperBase

/-- Consumer form for the isolated outer-plus-collision datum. -/
theorem SixNodeSignedEndpointMovingNormalOuterCollisionData.localColonDivision
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target0 : SixNodeSignedEndpointParameterizedTarget}
    (data : SixNodeSignedEndpointMovingNormalOuterCollisionData
      deltaRho deltaSigma target0)
    (hamplitude₀ : target0.1 = 0)
    (hnormal₀ : target0.2.2 = 0) :
    Nonempty (SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target0
        data.collisionJets.lower.principal
        data.collisionJets.upper.principal) := by
  exact exists_sixNodeSignedEndpointMovingNormalLocalColonDivision
    hamplitude₀ hnormal₀ data.outerRho data.outerSigma
      data.collisionJets

end

end ProofProject
