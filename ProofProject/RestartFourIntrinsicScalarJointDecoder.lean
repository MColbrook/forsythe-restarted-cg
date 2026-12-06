module

public import ProofProject.RestartFourIntrinsicScalarJointChart
public import ProofProject.RestartFourIntrinsicExactReturn

@[expose] public section


/-!
# Joint analyticity of the intrinsic scalar decoder

The recovered coefficient chart depends on both the current six core nodes
and the normalized core weight.  This module proves that dependence directly
from the finite moment formulas, then composes it with the fixed intrinsic
phase chart and the affine scalar-coordinate translation.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)
local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)

/-- A nodal weight is analytic in any analytic family of pairwise distinct
six-node configurations. -/
private theorem analyticAt_sixNodeNodalWeight_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : E → Fin 6 → ℝ) {x : E}
    (hlam : ∀ i, AnalyticAt ℝ (fun y ↦ lam y i) x)
    (hinj : Function.Injective (lam x)) (i : Fin 6) :
    AnalyticAt ℝ (fun y ↦ sixNodeNodalWeight (lam y) i) x := by
  unfold sixNodeNodalWeight Lagrange.nodalWeight
  apply Finset.analyticAt_fun_prod
  intro j hj
  apply ((hlam i).sub (hlam j)).inv
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  apply sub_ne_zero.mpr
  intro hij
  exact hji (hinj hij).symm

set_option maxHeartbeats 800000 in
/-- The finite-moment inverse of the core coefficient chart is jointly
analytic in the spectral parameter and the core weight at the certified
`P`-phase base. -/
theorem restartFourPhaseWeightToCoefficientChart_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        restartFourPhaseWeightToCoefficientChart d qw.1 qw.2)
      (d.qStar, restartFourWeightP d d.qStar (d.alpha d.qStar)) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let wp := restartFourWeightP d q₀ a₀
  let p : ℝ × RestartFourCoreWeight := (q₀, wp)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦ qw.1) p := analyticAt_fst
  have hlam (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        restartFourCoreRoot d qw.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCoreRoot d q i) ∘
        fun qw : ℝ × RestartFourCoreWeight ↦ qw.1) p
    exact (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qw : ℝ × RestartFourCoreWeight ↦ qw.1) hq
  have hw (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦ qw.2 i) p := by
    let proj : RestartFourCoreWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀) wp).det ≠ 0 := by
    exact restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  have hcoeff : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        generalMonicCoefficients 4
          (restartFourCoreRoot d qw.1) qw.2) p :=
    analyticAt_generalMonicCoefficients_comp 4
      (fun qw : ℝ × RestartFourCoreWeight ↦
        restartFourCoreRoot d qw.1)
      (fun qw ↦ qw.2) hlam hw hdet
  have heval (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        (canonicalMonicPolynomial 4
          (restartFourCoreRoot d qw.1) qw.2).eval
            (restartFourCoreRoot d qw.1 i)) p :=
    analyticAt_canonicalMonicPolynomial_comp_eval 4
      (fun qw : ℝ × RestartFourCoreWeight ↦
        restartFourCoreRoot d qw.1)
      (fun qw ↦ qw.2)
      (fun qw ↦ restartFourCoreRoot d qw.1 i)
      hlam hw (hlam i) hdet
  have hscale : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        degreeFourRecoveredScale
          (restartFourCoreRoot d qw.1) qw.2) p := by
    unfold degreeFourRecoveredScale degreeFourRecoveredPolynomial
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    exact ((hw i).mul (heval i)).mul ((hlam i).pow 4)
  have hnodal (i : Fin 6) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        sixNodeNodalWeight (restartFourCoreRoot d qw.1) i) p :=
    analyticAt_sixNodeNodalWeight_comp
      (fun qw : ℝ × RestartFourCoreWeight ↦
        restartFourCoreRoot d qw.1) hlam hcore i
  have hsixth : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        ∑ i : Fin 6,
          sixNodeNodalWeight (restartFourCoreRoot d qw.1) i *
            restartFourCoreRoot d qw.1 i ^ 6) p := by
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    exact (hnodal i).mul ((hlam i).pow 6)
  have hfifth : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        ∑ i : Fin 6,
          qw.2 i *
            (canonicalMonicPolynomial 4
              (restartFourCoreRoot d qw.1) qw.2).eval
                (restartFourCoreRoot d qw.1 i) *
              restartFourCoreRoot d qw.1 i ^ 5) p := by
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    exact ((hw i).mul (heval i)).mul ((hlam i).pow 5)
  have hconstant : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        degreeFourRecoveredConstant
          (restartFourCoreRoot d qw.1) qw.2) p := by
    unfold degreeFourRecoveredConstant degreeFourRecoveredPolynomial
    exact hfifth.sub (hscale.mul hsixth)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore).1
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore).2
  have hdetPhase :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP)).det ≠ 0 := by
    rw [hweight]
    exact hdet
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore restartFourP_isMonicOfDegree hPeval hdetPhase
  have hscaleBase :
      degreeFourRecoveredScale (restartFourCoreRoot d p.1) p.2 ≠ 0 := by
    dsimp only [p, wp]
    rw [← hweight, hscaleEq, hnormalizer]
    exact hC
  have hroot : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourCoreWeight ↦
        degreeFourRecoveredRoot
          (restartFourCoreRoot d qw.1) qw.2) p := by
    unfold degreeFourRecoveredRoot
    exact hconstant.neg.div hscale hscaleBase
  change AnalyticAt ℝ
    (fun qw : ℝ × RestartFourCoreWeight ↦
      (degreeFourRecoveredRoot (restartFourCoreRoot d qw.1) qw.2,
        generalMonicCoefficients 4
          (restartFourCoreRoot d qw.1) qw.2)) p
  exact hroot.prod hcoeff

/-- At the certified point, finite-moment recovery returns the incoming root and quartic coefficients. -/
theorem restartFourPhaseWeightToCoefficientChart_weightP_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourPhaseWeightToCoefficientChart d d.qStar
        (restartFourWeightP d d.qStar (d.alpha d.qStar)) =
      restartFourPhaseCoefficientBase (d.alpha d.qStar) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hnormalizer :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore).1
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor hcore).2
  have hrawP :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ a₀ restartFourP i) ≠ 0 := by
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hnormalizer
    exact hC hnormalizer.symm
  have hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c₀.2).eval
        (restartFourCoreRoot d q₀ i) ≠ 0 := by
    intro i
    simpa [c₀] using hPeval i
  have hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q₀ c₀.1
          (generalMonicPolynomial 4 c₀.2) i) ≠ 0 := by
    change (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q₀ a₀
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2) i) ≠ 0
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact hrawP
  have hchartBase :
      restartFourPhaseCoefficientChartToWeight d q₀ c₀ =
        restartFourWeightP d q₀ a₀ := by
    change restartFourPhaseCoefficientWeight d q₀
        (restartFourPhaseCoefficientBase a₀).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a₀).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP = _
    exact hweight
  have hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourPhaseCoefficientChartToWeight d q₀ c₀)).det ≠ 0 := by
    rw [hchartBase]
    exact restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq₀
  change restartFourPhaseWeightToCoefficientChart d q₀
      (restartFourWeightP d q₀ a₀) = c₀
  rw [← hchartBase]
  exact restartFourPhaseWeightToCoefficientChart_toWeight
    hcore hAeval hraw hdet

set_option maxHeartbeats 800000 in
/-- The full intrinsic scalar decoder varies analytically with both the
spectral parameter and the returned eight-weight at the certified fixed
sheet. -/
theorem restartFourIntrinsicScalarWeightToChart_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicScalarWeightToChart d d.qStar qw.1 qw.2)
      (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let wp := restartFourWeightP d q₀ a₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : ℝ × RestartFourWeight := (q₀, wP)
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate
    hd hq₀
  have hq : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.1) p := analyticAt_fst
  have hw (i : Fin 8) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦ qw.2 i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hnormalize : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicNormalizeCoreWeight qw.2) p := by
    change AnalyticAt ℝ
      (restartFourIntrinsicNormalizeCoreWeight ∘ Prod.snd) p
    have hsnd : AnalyticAt ℝ
        (fun qw : ℝ × RestartFourWeight ↦ qw.2) p := analyticAt_snd
    apply (restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
      d q₀ a₀).comp_of_eq hsnd
    rfl
  have hnormalizeBase :
      restartFourIntrinsicNormalizeCoreWeight p.2 = wp := by
    dsimp only [p, wP, wp]
    exact restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP d q₀ a₀
  have hpair : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (qw.1, restartFourIntrinsicNormalizeCoreWeight qw.2)) p :=
    hq.prod hnormalize
  have hcoefficientJoint :=
    restartFourPhaseWeightToCoefficientChart_joint_analyticAt_of_certificate hd
  have hcoefficient : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourPhaseWeightToCoefficientChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)) p := by
    exact hcoefficientJoint.comp_of_eq hpair (by
      apply Prod.ext
      · rfl
      · exact hnormalizeBase)
  have hcoefficientBase :
      restartFourPhaseWeightToCoefficientChart d p.1
          (restartFourIntrinsicNormalizeCoreWeight p.2) = c₀ := by
    rw [hnormalizeBase]
    dsimp only [p, q₀, wp, c₀, a₀]
    exact restartFourPhaseWeightToCoefficientChart_weightP_of_certificate hd
  have hphaseMap : AnalyticAt ℝ
      (restartFourPhaseCoordinateMap d q₀) c₀ :=
    restartFourPhaseCoordinateMap_analyticAt_base hfactor hcore hdetQ
  have hphase : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicCoreWeightToChart d q₀ qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)) p := by
    change AnalyticAt ℝ
      ((restartFourPhaseCoordinateMap d q₀) ∘
        fun qw : ℝ × RestartFourWeight ↦
          restartFourPhaseWeightToCoefficientChart d qw.1
            (restartFourIntrinsicNormalizeCoreWeight qw.2)) p
    exact hphaseMap.comp_of_eq hcoefficient hcoefficientBase
  have hphaseFst : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).1) p :=
    analyticAt_fst.comp hphase
  have hphaseSnd : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2) p :=
    analyticAt_snd.comp hphase
  have hphaseCoord (j : Fin 4) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2 j) p := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ
      (proj ∘ fun qw : ℝ × RestartFourWeight ↦
        (restartFourIntrinsicCoreWeightToChart d q₀ qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2)).2) p
    exact (proj.analyticAt _).comp hphaseSnd
  have hraw : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicWeightToChart d q₀ qw.1 qw.2) p := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseFst
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 0
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 1
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 2
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hphaseCoord 3
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hw 6
    · simpa [restartFourIntrinsicWeightToChart,
        restartFourIntrinsicStateOfPhaseExternal] using hw 7
  have hrawCoord (i : Fin 7) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicWeightToChart d q₀ qw.1 qw.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qw : ℝ × RestartFourWeight ↦
        restartFourIntrinsicWeightToChart d q₀ qw.1 qw.2) p
    exact (proj.analyticAt _).comp hraw
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qw : ℝ × RestartFourWeight ↦
        restartFourCriticalB d qw.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qw : ℝ × RestartFourWeight ↦ qw.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qw : ℝ × RestartFourWeight ↦ qw.1) hq
  have hadd {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x + g x) p := by
    apply (hf.add hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hsub {f g : ℝ × RestartFourWeight → ℝ}
      (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
      AnalyticAt ℝ (fun x ↦ f x - g x) p := by
    apply (hf.sub hg).congr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  change AnalyticAt ℝ
    (fun qw : ℝ × RestartFourWeight ↦
      restartFourIntrinsicScalarWeightToChart d q₀ qw.1 qw.2) p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using hrawCoord 0
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using hrawCoord 1
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using
      hsub (hadd (hB 0) (hrawCoord 2)) analyticAt_const
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using
      hsub (hadd (hB 1) (hrawCoord 3)) analyticAt_const
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using
      hsub (hadd (hB 2) (hrawCoord 4)) analyticAt_const
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using hrawCoord 5
  · simpa [restartFourIntrinsicScalarWeightToChart,
      restartFourIntrinsicRawToScalarState] using hrawCoord 6

end

end ProofProject
