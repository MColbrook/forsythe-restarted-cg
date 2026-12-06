module

public import RestartedCG.QuarticExampleAnalyticRawRestartStatement
public import RestartedCG.QuarticExampleSpectralDerivatives
public import ProofProject.GeneralSquaredWeightJointAnalyticity

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

private theorem nodeAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval) (w : Fin 8 → ℝ) (i : Fin 8) :
    AnalyticAt ℝ (fun x : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i x.1) (q, w) := by
  have h := (prescribedSpectralDerivativeBounds q hq i).2.1
  have hF : AnalyticAt ℝ (Prod.fst : ℝ × (Fin 8 → ℝ) → ℝ) (q, w) := analyticAt_fst
  exact h.comp hF

private theorem weightAnalytic (x : ℝ × (Fin 8 → ℝ)) (i : Fin 8) :
    AnalyticAt ℝ (fun y : ℝ × (Fin 8 → ℝ) ↦ y.2 i) x := by
  let p : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change AnalyticAt ℝ (p ∘ Prod.snd) x
  exact (p.analyticAt _).comp analyticAt_snd

private theorem momentAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval) (w : Fin 8 → ℝ) (r : ℕ) :
    AnalyticAt ℝ (prescribedJointMoment r) (q, w) := by
  unfold prescribedJointMoment
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (weightAnalytic (q, w) i).mul ((nodeAnalytic q hq w i).pow r)

private theorem matrixDetAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin 4) (Fin 4) ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ ↦ hA (σ i) i)

theorem prescribedJointGramDetAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval) (w : Fin 8 → ℝ) :
    AnalyticAt ℝ (fun z ↦ (prescribedJointGram z).det) (q, w) :=
  matrixDetAnalytic _ _ (fun i j ↦ momentAnalytic q hq w (1 + i.val + j.val))

private theorem coefficientAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hdet : (prescribedJointGram (q, w)).det ≠ 0) (i : Fin 4) :
    AnalyticAt ℝ (prescribedJointCoefficient i) (q, w) := by
  have hR : AnalyticAt ℝ (fun z ↦ 1 / (prescribedJointGram z).det) (q, w) :=
    analyticAt_const.div (prescribedJointGramDetAnalyticAt q hq w) hdet
  have hA (j : Fin 4) : AnalyticAt ℝ (fun z ↦ (prescribedJointGram z).adjugate i j) (q, w) := by
    simp only [Matrix.adjugate_apply]
    apply matrixDetAnalytic
    intro a b
    by_cases ha : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using (analyticAt_const :
        AnalyticAt ℝ (fun _ : ℝ × (Fin 8 → ℝ) ↦ (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b) (q, w))
    · simpa only [Matrix.updateRow_ne ha, prescribedJointGram] using momentAnalytic q hq w (1 + a.val + b.val)
  apply hR.mul
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact (hA j).mul (momentAnalytic q hq w j.val).neg

theorem prescribedJointResidualAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hdet : (prescribedJointGram (q, w)).det ≠ 0) (i : Fin 8) :
    AnalyticAt ℝ (prescribedJointResidualFactor i) (q, w) := by
  unfold prescribedJointResidualFactor prescribedRawFactor
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact (coefficientAnalytic q hq w hdet j).mul ((nodeAnalytic q hq w i).pow _)

theorem prescribedJointNormalizationAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hdet : (prescribedJointGram (q, w)).det ≠ 0) :
    AnalyticAt ℝ prescribedJointRawNormalization (q, w) := by
  unfold prescribedJointRawNormalization prescribedJointRawNumerator
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact (weightAnalytic (q, w) i).mul ((prescribedJointResidualAnalyticAt q hq w hdet i).pow 2)

theorem prescribedAnalyticRawRestart : PrescribedAnalyticRawRestart := by
  intro q hq w hdet hnorm
  apply analyticAt_fst.prod
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.div
  · exact (weightAnalytic (q, w) i).mul ((prescribedJointResidualAnalyticAt q hq w hdet i).pow 2)
  · exact prescribedJointNormalizationAnalyticAt q hq w hdet
  · exact hnorm

end ForsytheCG