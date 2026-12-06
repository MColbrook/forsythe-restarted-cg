module

public import ProofProject.RestartFourAffineActualRegularity
public import ProofProject.GeneralSquaredWeightJointAnalyticity
public import ProofProject.RestartFourAnalyticHopfFamilySeed

@[expose] public section


/-!
# Joint parameter/state regularity of the restart-four affine return

This module promotes the fixed-parameter regularity theorem to the joint germ
used by the Hopf construction.
-/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

theorem restartFourCoreRoot_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 6) :
    AnalyticAt ℝ (fun q ↦ restartFourCoreRoot d q i) d.qStar := by
  let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
  change AnalyticAt ℝ (proj ∘ d.minusRoots) d.qStar
  exact (proj.analyticAt _).comp (hd.1 d.qStar hd.2.2.2.2.2.2.1)

theorem restartFourExternalRoot_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (g : Fin 2) :
    AnalyticAt ℝ (fun q ↦ restartFourExternalRoot d q g) d.qStar := by
  let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (restartFourExternalIndex g)
  change AnalyticAt ℝ (proj ∘ d.plusRoots) d.qStar
  exact (proj.analyticAt _).comp (hd.2.1 d.qStar hd.2.2.2.2.2.2.1)

theorem restartFourSelectedSpectrum_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 8) :
    AnalyticAt ℝ (fun q ↦ restartFourSelectedSpectrum d q i) d.qStar := by
  fin_cases i
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 0
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 1
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 2
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 3
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 4
  · exact restartFourCoreRoot_analyticAt_of_certificate hd 5
  · exact restartFourExternalRoot_analyticAt_of_certificate hd 0
  · exact restartFourExternalRoot_analyticAt_of_certificate hd 1

/-- The fixed-sheet phase weights are jointly analytic in the algebraic
parameter and recovery root at the certified base point. -/
theorem restartFourWeightP_joint_analyticAt_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 6) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourWeightP d qa.1 qa.2 i)
      (d.qStar, d.alpha d.qStar) := by
  have hd' := hd
  rcases (hd.2.2.2.2.2.1 d.qStar hd.2.2.2.2.2.2.1) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d d.qStar) :=
    (hminus.1.comp hcoreIndex).injective
  have hden0 : (restartFourDelta d d.qStar).derivative.eval
      (restartFourCoreRoot d d.qStar i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hroot (j : Fin 6) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCoreRoot d qa.1 j)
      (d.qStar, d.alpha d.qStar) := by
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ restartFourCoreRoot d q j) ∘
        fun qa : ℝ × ℝ ↦ qa.1)
      (d.qStar, d.alpha d.qStar)
    exact (restartFourCoreRoot_analyticAt_of_certificate hd' j).comp
      (f := fun qa : ℝ × ℝ ↦ qa.1) analyticAt_fst
  have hden : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (restartFourDelta d qa.1).derivative.eval
          (restartFourCoreRoot d qa.1 i))
      (d.qStar, d.alpha d.qStar) := by
    rw [show (fun qa : ℝ × ℝ ↦
        (restartFourDelta d qa.1).derivative.eval
          (restartFourCoreRoot d qa.1 i)) =
      fun qa ↦ ∏ j ∈ (Finset.univ.erase i),
        (restartFourCoreRoot d qa.1 i - restartFourCoreRoot d qa.1 j) by
      funext qa
      simpa only [restartFourDelta, Lagrange.nodal,
        eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d qa.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub (hroot j)
  have hQeval : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        (restartFourQ qa.1).eval (restartFourCoreRoot d qa.1 i))
      (d.qStar, d.alpha d.qStar) := by
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C,
      eval_prod]
    apply ((hroot i).sub analyticAt_fst).mul
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hroot i).sub analyticAt_const
  unfold restartFourWeightP
  dsimp only
  exact (((hroot i).sub analyticAt_snd).mul hQeval).div hden hden0

end

end ProofProject
