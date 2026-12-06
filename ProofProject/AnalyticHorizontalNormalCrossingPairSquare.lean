module

public import ProofProject.AnalyticNormalCrossingPairSquareDivision
public import ProofProject.AnalyticPairSquareChartTransport
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section


/-!
# Analytic square division through a horizontal normal-crossing chart

This upgrades the existing smooth normal-crossing chart package only at the
germ where it is used.  The chart and the two actual normals are assumed
analytic.  The analytic crossing unit is recovered intrinsically from the two
axis identities, so no analytic regularity is required of the auxiliary
smooth unit stored in the geometric package.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem analyticPairSquareMembershipAt_of_explicit
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f z s quad cross residual : F → ℝ} {x₀ : F}
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hquad : AnalyticAt ℝ quad x₀)
    (hcross : AnalyticAt ℝ cross x₀)
    (hresidual : AnalyticAt ℝ residual x₀)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * residual x) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun x₀ quad hquad,
    analyticGermOfFun x₀ cross hcross,
    analyticGermOfFun x₀ residual hresidual, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

/-- Analytic pair-square membership through the horizontal
normal-crossing chart used at a quadratic-GCD collision. -/
theorem
    analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart
    {f primary opposite horizontal : E → ℝ} {x₀ : E}
    (d : HorizontalNormalCrossingChartData
      (P := P) primary opposite horizontal x₀)
    (hchart : AnalyticAt ℝ d.chart x₀)
    (hf : AnalyticAt ℝ f x₀)
    (hprimaryA : AnalyticAt ℝ primary x₀)
    (hoppositeA : AnalyticAt ℝ opposite x₀)
    (hcorner : ∀ᶠ x in nhds x₀,
      primary x = 0 → opposite x = 0 →
        f x = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] ℝ) x) :
    AnalyticPairSquareMembershipAt f primary opposite x₀ := by
  let Passive := P × ℝ
  let Face := (Passive × ℝ) × ℝ
  let Coord := Face × ℝ
  let inverse : Coord → E :=
    d.chart_contDiffAt.localInverse d.chart_hasFDerivAt (by norm_num)
  have hinverse0 : inverse 0 = x₀ := by
    have h := d.chart_contDiffAt.localInverse_apply_image
      d.chart_hasFDerivAt (by norm_num)
    rw [d.chart_base] at h
    exact h
  have hinverseA : AnalyticAt ℝ inverse 0 := by
    let e := d.chart_contDiffAt.toOpenPartialHomeomorph d.chart
      d.chart_hasFDerivAt (by norm_num)
    have hx : x₀ ∈ e.source :=
      d.chart_contDiffAt.mem_toOpenPartialHomeomorph_source
        d.chart_hasFDerivAt (by norm_num)
    have hderiv : fderiv ℝ d.chart x₀ =
        (d.chart' : E →L[ℝ] Coord) := d.chart_hasFDerivAt.fderiv
    have hinv := e.analyticAt_symm' hx hchart hderiv
    have he0 : e x₀ = 0 := by
      change d.chart x₀ = 0
      exact d.chart_base
    rw [he0] at hinv
    simpa only [inverse, e, ContDiffAt.toOpenPartialHomeomorph,
      ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def] using hinv
  have hstrict := d.chart_contDiffAt.hasStrictFDerivAt'
    d.chart_hasFDerivAt (by norm_num)
  have hright : ∀ᶠ q : Coord in nhds 0,
      d.chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [d.chart_base] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds x₀,
      inverse (d.chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseT : Tendsto inverse (nhds (0 : Coord)) (nhds x₀) := by
    simpa only [hinverse0] using hinverseA.continuousAt.tendsto
  have hprimaryInverse := hinverseT.eventually d.primary_eq
  have hoppositeInverse := hinverseT.eventually d.opposite_eq
  have hcornerInverse := hinverseT.eventually hcorner
  have hinverseAround : ∀ᶠ q : Coord in nhds 0,
      DifferentiableAt ℝ inverse q :=
    hinverseA.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt
  let pulled : Coord → ℝ := f ∘ inverse
  have hpulled : AnalyticAt ℝ pulled 0 := by
    have hout : AnalyticAt ℝ f (inverse 0) := by
      rw [hinverse0]
      exact hf
    exact hout.comp hinverseA
  let axisV : Passive × ℝ → Coord := fun pu ↦ ((pu, 0), 0)
  let axisU : Passive × ℝ → Coord := fun pv ↦ (((pv.1, 0), pv.2), 0)
  have haxisVA : AnalyticAt ℝ axisV 0 := by
    dsimp only [axisV]
    exact (analyticAt_id.prod analyticAt_const).prod analyticAt_const
  have haxisUA : AnalyticAt ℝ axisU 0 := by
    dsimp only [axisU]
    exact ((analyticAt_fst.prod analyticAt_const).prod
      analyticAt_snd).prod analyticAt_const
  have haxisV0 : axisV 0 = (0 : Coord) := by rfl
  have haxisU0 : axisU 0 = (0 : Coord) := by rfl
  have haxisVT : Tendsto axisV (nhds 0) (nhds (0 : Coord)) := by
    simpa only [haxisV0] using haxisVA.continuousAt.tendsto
  have haxisUT : Tendsto axisU (nhds 0) (nhds (0 : Coord)) := by
    simpa only [haxisU0] using haxisUA.continuousAt.tendsto
  have hrightV := haxisVT.eventually hright
  have hrightU := haxisUT.eventually hright
  have hprimaryV := haxisVT.eventually hprimaryInverse
  have hprimaryU := haxisUT.eventually hprimaryInverse
  have hoppositeV := haxisVT.eventually hoppositeInverse
  have hoppositeU := haxisUT.eventually hoppositeInverse
  have hcornerV := haxisVT.eventually hcornerInverse
  have hcornerU := haxisUT.eventually hcornerInverse
  have hinverseV := haxisVT.eventually hinverseAround
  have hinverseU := haxisUT.eventually hinverseAround
  have hjetV : ∀ᶠ pu : Passive × ℝ in nhds 0,
      opposite (inverse (axisV pu)) = 0 ∧
      pulled (axisV pu) = 0 ∧
        HasFDerivAt pulled (0 : Coord →L[ℝ] ℝ) (axisV pu) := by
    filter_upwards [hrightV, hprimaryV, hoppositeV, hcornerV,
      hinverseV] with pu hr hp hs hc hi
    have hp0 : primary (inverse (axisV pu)) = 0 := by
      rw [hp, hr]
    have hs0 : opposite (inverse (axisV pu)) = 0 := by
      rw [hs, hr, hp0]
      dsimp only [axisV]
      ring
    obtain ⟨hvalue, hderiv⟩ := hc hp0 hs0
    refine ⟨hs0, hvalue, ?_⟩
    have hcomp := hderiv.comp (axisV pu) hi.hasFDerivAt
    simpa only [pulled, ContinuousLinearMap.zero_comp] using hcomp
  have hjetU : ∀ᶠ pv : Passive × ℝ in nhds 0,
      opposite (inverse (axisU pv)) = 0 ∧
      pulled (axisU pv) = 0 ∧
        HasFDerivAt pulled (0 : Coord →L[ℝ] ℝ) (axisU pv) := by
    filter_upwards [hrightU, hprimaryU, hoppositeU, hcornerU,
      hinverseU] with pv hr hp hs hc hi
    have hp0 : primary (inverse (axisU pv)) = 0 := by
      rw [hp, hr]
    have hs0 : opposite (inverse (axisU pv)) = 0 := by
      rw [hs, hr, hp0]
      dsimp only [axisU]
      ring
    obtain ⟨hvalue, hderiv⟩ := hc hp0 hs0
    refine ⟨hs0, hvalue, ?_⟩
    have hcomp := hderiv.comp (axisU pv) hi.hasFDerivAt
    simpa only [pulled, ContinuousLinearMap.zero_comp] using hcomp

  have hvalueV : ∀ᶠ pu : Passive × ℝ in nhds 0,
      pulled ((pu, 0), 0) = 0 := by
    simpa only [axisV] using hjetV.mono fun _ h ↦ h.2.1
  have hvalueU : ∀ᶠ pv : Passive × ℝ in nhds 0,
      pulled (((pv.1, 0), pv.2), 0) = 0 := by
    simpa only [axisU] using hjetU.mono fun _ h ↦ h.2.1
  let face : Face → ℝ := fun q ↦ pulled (q, 0)
  have hlinearV : ∀ᶠ pu : Passive × ℝ in nhds 0,
      fderiv ℝ face (pu, 0) (0, 1) = 0 := by
    filter_upwards [hjetV] with pu hj
    let insert : Face → Coord := fun q ↦ (q, 0)
    have hi : DifferentiableAt ℝ insert (pu, 0) := by
      dsimp only [insert]
      fun_prop
    have hcomp := hj.2.2.comp (pu, 0) hi.hasFDerivAt
    have hface : face = pulled ∘ insert := rfl
    rw [hface, hcomp.fderiv]
    rfl
  have hlinearU : ∀ᶠ pv : Passive × ℝ in nhds 0,
      fderiv ℝ face ((pv.1, 0), pv.2) (((0 : Passive), 1), 0) = 0 := by
    filter_upwards [hjetU] with pv hj
    let insert : Face → Coord := fun q ↦ (q, 0)
    have hi : DifferentiableAt ℝ insert ((pv.1, 0), pv.2) := by
      dsimp only [insert]
      fun_prop
    have hcomp := hj.2.2.comp ((pv.1, 0), pv.2) hi.hasFDerivAt
    have hface : face = pulled ∘ insert := rfl
    rw [hface, hcomp.fderiv]
    rfl
  have hprimaryJetV : ∀ᶠ pu : Passive × ℝ in nhds 0,
      fderiv ℝ pulled ((pu, 0), 0) (0, 1) = 0 := by
    filter_upwards [hjetV] with pu hj
    rw [hj.2.2.fderiv]
    rfl
  have hprimaryJetU : ∀ᶠ pv : Passive × ℝ in nhds 0,
      fderiv ℝ pulled (((pv.1, 0), pv.2), 0) (0, 1) = 0 := by
    filter_upwards [hjetU] with pv hj
    rw [hj.2.2.fderiv]
    rfl
  obtain ⟨q₀, q₁, q₂, hq₀, hq₁, hq₂, hcoordinateDecomp⟩ :=
    exists_analyticAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
      (P := Passive) hpulled hvalueV hlinearV hvalueU hlinearU
        hprimaryJetV hprimaryJetU

  let oppositeFace : Face → ℝ := fun q ↦ opposite (inverse (q, 0))
  have hinsertFace : AnalyticAt ℝ (fun q : Face ↦ (q, (0 : ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hinverseFace : AnalyticAt ℝ (fun q : Face ↦ inverse (q, 0)) 0 := by
    have hout : AnalyticAt ℝ inverse ((0 : Face), (0 : ℝ)) := by
      change AnalyticAt ℝ inverse (0 : Coord)
      exact hinverseA
    exact AnalyticAt.comp
      (f := fun q : Face ↦ (q, (0 : ℝ))) (g := inverse)
        hout hinsertFace
  have hoppositeFace : AnalyticAt ℝ oppositeFace 0 := by
    have hout : AnalyticAt ℝ opposite (inverse (0, (0 : ℝ))) := by
      change AnalyticAt ℝ opposite (inverse (0 : Coord))
      rw [hinverse0]
      exact hoppositeA
    exact AnalyticAt.comp
      (f := fun q : Face ↦ inverse (q, 0)) (g := opposite)
        hout hinverseFace
  have hoppositeFaceV : ∀ᶠ pu : Passive × ℝ in nhds 0,
      oppositeFace (pu, 0) = 0 := by
    simpa only [oppositeFace, axisV] using hjetV.mono fun _ h ↦ h.1
  have hoppositeFaceU : ∀ᶠ pv : Passive × ℝ in nhds 0,
      oppositeFace ((pv.1, 0), pv.2) = 0 := by
    simpa only [oppositeFace, axisU] using hjetU.mono fun _ h ↦ h.1
  obtain ⟨unitFace, hunitFace, hoppositeFaceFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values
      (P := Passive) hoppositeFace hoppositeFaceV hoppositeFaceU

  let oldUnitFace : Face → ℝ := fun q ↦ d.unit (inverse (q, 0))
  have holdUnitFace : ContDiffAt ℝ 4 oldUnitFace 0 := by
    have hout : ContDiffAt ℝ 4 d.unit (inverse (0, (0 : ℝ))) := by
      change ContDiffAt ℝ 4 d.unit (inverse (0 : Coord))
      rw [hinverse0]
      exact d.unit_contDiffAt
    exact ContDiffAt.comp
      (f := fun q : Face ↦ inverse (q, 0)) (g := d.unit) 0 hout
        (hinverseFace.contDiffAt.of_le
          (show (4 : WithTop ℕ∞) ≤ ⊤ by simp))
  have hrightFace : ∀ᶠ q : Face in nhds 0,
      d.chart (inverse (q, 0)) = (q, 0) := by
    exact hinsertFace.continuousAt.tendsto.eventually hright
  have hprimaryFace := hinsertFace.continuousAt.tendsto.eventually
    hprimaryInverse
  have hoppositeEqFace := hinsertFace.continuousAt.tendsto.eventually
    hoppositeInverse
  have holdFactor : ∀ᶠ q : Face in nhds 0,
      oppositeFace q = (q.1.2 * q.2) * oldUnitFace q := by
    filter_upwards [hrightFace, hprimaryFace, hoppositeEqFace] with
      q hr hp hs
    have hp0 : primary (inverse (q, 0)) = 0 := by
      rw [hp, hr]
    change opposite (inverse (q, 0)) = _
    rw [hs, hr, hp0]
    ring
  let unitDifference : Face → ℝ := fun q ↦ unitFace q - oldUnitFace q
  have hunitDifference : ContDiffAt ℝ 4 unitDifference 0 :=
    (hunitFace.contDiffAt.of_le
      (show (4 : WithTop ℕ∞) ≤ ⊤ by simp)).sub holdUnitFace
  have hunitProduct : ∀ᶠ q : Face in nhds 0,
      (q.1.2 * q.2) ^ 2 * unitDifference q = 0 := by
    filter_upwards [hoppositeFaceFactor, holdFactor] with q hnew hold
    dsimp only [unitDifference]
    rw [hnew] at hold
    calc
      (q.1.2 * q.2) ^ 2 * (unitFace q - oldUnitFace q) =
          (q.1.2 * q.2) *
            ((q.1.2 * q.2) * unitFace q -
              (q.1.2 * q.2) * oldUnitFace q) := by ring
      _ = 0 := by rw [hold]; ring
  have hunitEq : ∀ᶠ q : Face in nhds 0,
      unitFace q = oldUnitFace q := by
    have hz :=
      eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
        (P := Passive) hunitDifference hunitProduct
    filter_upwards [hz] with q hq
    dsimp only [unitDifference] at hq
    exact sub_eq_zero.mp hq
  have hunitFace0 : unitFace 0 ≠ 0 := by
    have heq := hunitEq.self_of_nhds
    have hold0 : oldUnitFace 0 = d.unit x₀ := by
      dsimp only [oldUnitFace]
      rw [show ((0 : Face), (0 : ℝ)) = (0 : Coord) by rfl, hinverse0]
    rw [heq, hold0]
    exact d.unit_ne

  let liftedUnit : Coord → ℝ := fun x ↦ unitFace x.1
  let crossing : Coord → ℝ := fun x ↦ x.1.1.2 * x.1.2
  let oppositeRemainder : Coord → ℝ := fun x ↦
    opposite (inverse x) - crossing x * liftedUnit x
  have hliftedUnit : AnalyticAt ℝ liftedUnit 0 := by
    have hin : AnalyticAt ℝ (fun x : Coord ↦ x.1) 0 := analyticAt_fst
    exact AnalyticAt.comp
      (f := fun x : Coord ↦ x.1) (g := unitFace) hunitFace hin
  have hcrossing : AnalyticAt ℝ crossing 0 := by
    dsimp only [crossing]
    exact (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).mul
      (analyticAt_snd.comp analyticAt_fst)
  have hoppositePulled : AnalyticAt ℝ (opposite ∘ inverse) 0 := by
    have hout : AnalyticAt ℝ opposite (inverse 0) := by
      rw [hinverse0]
      exact hoppositeA
    exact hout.comp hinverseA
  have hoppositeRemainder : AnalyticAt ℝ oppositeRemainder 0 := by
    exact hoppositePulled.sub (hcrossing.mul hliftedUnit)
  have hoppositeRemainderFace : ∀ᶠ q : Face in nhds 0,
      oppositeRemainder (q, 0) = 0 := by
    filter_upwards [hoppositeFaceFactor] with q hq
    change oppositeFace q - (q.1.2 * q.2) * unitFace q = 0
    rw [hq]
    ring
  obtain ⟨shear, hshear, hshearFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hoppositeRemainder hoppositeRemainderFace
  have hoppositeTriangular : ∀ᶠ x : Coord in nhds 0,
      (opposite ∘ inverse) x =
        liftedUnit x * crossing x + x.2 * shear x := by
    filter_upwards [hshearFactor] with x hx
    change opposite (inverse x) - crossing x * liftedUnit x =
      x.2 * shear x at hx
    change opposite (inverse x) =
      liftedUnit x * crossing x + x.2 * shear x
    calc
      opposite (inverse x) =
          (opposite (inverse x) - crossing x * liftedUnit x) +
            crossing x * liftedUnit x := by ring
      _ = x.2 * shear x + crossing x * liftedUnit x := by rw [hx]
      _ = liftedUnit x * crossing x + x.2 * shear x := by ring
  let unitInv : Coord → ℝ := fun x ↦ (liftedUnit x)⁻¹
  have hunitInv : AnalyticAt ℝ unitInv 0 := by
    have hne : liftedUnit (0 : Coord) ≠ 0 := by
      change unitFace (0 : Face) ≠ 0
      exact hunitFace0
    exact hliftedUnit.inv hne
  have hunitInvIdentity : ∀ᶠ x : Coord in nhds 0,
      unitInv x * liftedUnit x = 1 := by
    have hne0 : liftedUnit (0 : Coord) ≠ 0 := by
      change unitFace (0 : Face) ≠ 0
      exact hunitFace0
    have hne : ∀ᶠ x : Coord in nhds 0, liftedUnit x ≠ 0 :=
      hliftedUnit.continuousAt.tendsto.eventually
        (eventually_ne_nhds hne0)
    filter_upwards [hne] with x hx
    exact inv_mul_cancel₀ hx
  have hchanged := normalCrossing_pair_sq_decomposition_change_opposite
    hunitInvIdentity hoppositeTriangular hcoordinateDecomp
  let quad : Coord → ℝ := fun x ↦
    q₀ x - unitInv x * shear x * q₁ x +
      unitInv x ^ 2 * shear x ^ 2 * q₂ x
  let cross : Coord → ℝ := fun x ↦
    unitInv x * q₁ x - 2 * unitInv x ^ 2 * shear x * q₂ x
  let residual : Coord → ℝ := fun x ↦ unitInv x ^ 2 * q₂ x
  have hquad : AnalyticAt ℝ quad 0 := by
    dsimp only [quad]
    exact (hq₀.sub ((hunitInv.mul hshear).mul hq₁)).add
      (((hunitInv.pow 2).mul (hshear.pow 2)).mul hq₂)
  have hcross : AnalyticAt ℝ cross 0 := by
    dsimp only [cross]
    exact (hunitInv.mul hq₁).sub
      (((analyticAt_const.mul (hunitInv.pow 2)).mul hshear).mul hq₂)
  have hresidual : AnalyticAt ℝ residual 0 := by
    exact (hunitInv.pow 2).mul hq₂
  let pulledPrimary : Coord → ℝ := primary ∘ inverse
  let pulledOpposite : Coord → ℝ := opposite ∘ inverse
  have hpulledPrimary : AnalyticAt ℝ pulledPrimary 0 := by
    have hout : AnalyticAt ℝ primary (inverse 0) := by
      rw [hinverse0]
      exact hprimaryA
    exact hout.comp hinverseA
  have hpulledOpposite : AnalyticAt ℝ pulledOpposite 0 := hoppositePulled
  have hprimaryCoord : ∀ᶠ x : Coord in nhds 0,
      pulledPrimary x = x.2 := by
    filter_upwards [hright, hprimaryInverse] with x hr hp
    change primary (inverse x) = x.2
    rw [hp, hr]
  have hchangedActual : ∀ᶠ x : Coord in nhds 0,
      pulled x = pulledPrimary x ^ 2 * quad x +
        pulledPrimary x * pulledOpposite x * cross x +
          pulledOpposite x ^ 2 * residual x := by
    filter_upwards [hchanged, hprimaryCoord] with x hx hp
    rw [hp]
    simpa only [pulledOpposite, quad, cross, residual, crossing,
      liftedUnit, unitInv, Function.comp_apply] using hx
  have hpulledMembership : AnalyticPairSquareMembershipAt
      pulled pulledPrimary pulledOpposite 0 :=
    analyticPairSquareMembershipAt_of_explicit hpulled hpulledPrimary
      hpulledOpposite hquad hcross hresidual hchangedActual
  exact hpulledMembership.of_analyticLocalRightInverse
    hchart d.chart_base hleft hf hprimaryA hoppositeA

end

end ProofProject
