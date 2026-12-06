module

public import RestartedCG.QuarticExampleIncomingWeightLiftStatement
public import RestartedCG.QuarticExampleLiftRootBounds
public import ProofProject.RestartFourCurrentGeneralFixedSheetNormalColumn

@[expose] public section


open Filter Polynomial
open scoped Topology

namespace ForsytheCG

open ProofProject

theorem prescribedIncomingWeightLift : PrescribedIncomingWeightLift := by
  intro d hd q a hq ha c₀ ψ inv y₀ hfactor hcore hdet hsource hDiff n v
  let chart := restartFourPhaseCoordinateJointHomeomorph hd
  have htarget : (q,y₀) ∈ chart.target := by
    have h := chart.map_source hsource
    rw [show (chart : _ → _) = restartFourPhaseCoordinateJointMap d from
      restartFourPhaseCoordinateJointHomeomorph_coe hd] at h
    exact h
  have hInv : inv y₀ = c₀ :=
    restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hsource
  have hψ : DifferentiableAt ℝ ψ c₀ :=
    (restartFourPhaseCoordinateMap_analyticAt_base hfactor hcore hdet).differentiableAt
  have hH : ψ ∘ inv =ᶠ[𝓝 y₀] id := by
    have h := (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (chart.open_target.mem_nhds htarget)
    filter_upwards [h] with y hy
    exact restartFourCurrentPhaseCoordinateInverse_right_inv hd hy
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ c₀) (inv y₀) := by
    rw [hInv]
    exact hψ.hasFDerivAt
  have hChain := hψ'.comp y₀ hDiff.hasFDerivAt
  have hId := hChain.congr_of_eventuallyEq hH.symm
  have hEq := hId.unique (hasFDerivAt_id y₀)
  let out := (fderiv ℝ ψ c₀) v
  have hout : out = (0,n) := congrArg (fun L : RestartFourPhaseCoefficientState →L[ℝ] RestartFourPhaseCoefficientState ↦ L (0,n)) hEq
  let p := restartFourLowerVariationPolynomial v.2
  let db := (fderiv ℝ (restartFourPhasePartnerLowerCoefficients d q) c₀) v
  let qvar := restartFourLowerVariationPolynomial db
  have hpol : p * restartFourQ q + restartFourP * qvar =
      C (n 1) + C (n 0) * restartFourLPolynomial d q a +
        restartFourDelta d q * (C (n 2) + C (n 3) * X) := by
    have h := restartFourPhaseCoordinateMap_fderiv_factorIdentity hfactor hcore hdet v
    change p * restartFourQ q + restartFourP * qvar =
      C (out.2 1) + C (out.2 0) * restartFourLPolynomial d q a +
        restartFourDelta d q * (C (out.2 2) + C (out.2 3) * X) at h
    simpa only [hout] using h
  apply prescribedIncomingLift_unique d q a (n 0) (n 2) (n 3) (n 1) p
    (restartFourLowerVariationPolynomial_natDegree_le_three v.2)
  intro i
  let r := restartFourPRoot i
  have hgap := prescribedLiftRootSeparation q hq a ha i
  have hne : r ≠ a := by
    intro h
    have h' : (1 : ℝ) / 2 < |r - a| := hgap.2.1
    rw [h, sub_self, abs_zero] at h'
    linarith
  have hQ : (restartFourQ q).eval r ≠ 0 := by
    intro h
    have h' : 1 < |(restartFourQ q).eval r| := hgap.2.2
    rw [h, abs_zero] at h'
    linarith
  have hP : restartFourP.eval r = 0 := by
    fin_cases i <;>
      norm_num [r, restartFourP, restartFourPRoot, eval_prod, Fin.prod_univ_succ]
  have hEval := congrArg (fun P : ℝ[X] ↦ P.eval r) hpol
  simp only [eval_mul, eval_add, eval_C, eval_X, hP, zero_mul, add_zero] at hEval
  rw [restartFourLPolynomial_eval_eq d q a hne] at hEval
  change p.eval r =
    ((restartFourDelta d q).eval r * (n 2 + n 3 * r) + n 1 +
      ((restartFourDelta d q).eval r - (restartFourDelta d q).eval a) / (r-a) * n 0) /
      (restartFourQ q).eval r
  apply (eq_div_iff hQ).2
  rw [hEval]
  ring

end ForsytheCG
