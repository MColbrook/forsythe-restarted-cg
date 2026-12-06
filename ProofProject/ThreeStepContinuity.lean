module

public import ProofProject.ThreeStepDynamics
public import ProofProject.GeneralMomentGramInverse

@[expose] public section


/-!
# Continuity of the canonical restart-three data

Only continuity on the nonsingular moment-Gram locus is needed.  Keeping that
hypothesis local avoids introducing determinant formulae for cubic
coefficients.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]

theorem continuous_spectralWeight :
    Continuous (spectralWeight : (ι → ℝ) → ι → ℝ) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).pow 2

theorem continuous_generalMonicMomentTail_spectralWeight
    (r : ℕ) (lam : ι → ℝ) :
    Continuous (fun z : ι → ℝ ↦
      generalMonicMomentTail r lam (spectralWeight z)) := by
  apply continuous_pi
  intro j
  unfold generalMonicMomentTail spectralWeight
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).pow 2).mul continuous_const

theorem continuous_finiteMomentGram_spectralWeight
    (r : ℕ) (lam : ι → ℝ) :
    Continuous (fun z : ι → ℝ ↦
      finiteMomentGram r lam (spectralWeight z)) :=
  (continuous_finiteMomentGram r lam).comp continuous_spectralWeight

theorem continuous_det_finiteMomentGram_spectralWeight
    (r : ℕ) (lam : ι → ℝ) :
    Continuous (fun z : ι → ℝ ↦
      (finiteMomentGram r lam (spectralWeight z)).det) := by
  simp only [Matrix.det_apply']
  apply continuous_finsetSum
  intro σ _
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro i _
  exact (continuous_apply i).comp ((continuous_apply (σ i)).comp
    (continuous_finiteMomentGram_spectralWeight r lam))

theorem continuousAt_generalMonicCoefficients_spectralWeight
    (r : ℕ) (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram r lam (spectralWeight z)).det ≠ 0) :
    ContinuousAt (fun u : ι → ℝ ↦
      generalMonicCoefficients r lam (spectralWeight u)) z := by
  let G : (ι → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun u ↦
    finiteMomentGram r lam (spectralWeight u)
  let b : (ι → ℝ) → Fin r → ℝ := fun u ↦
    generalMonicMomentTail r lam (spectralWeight u)
  have hGinv : ContinuousAt (fun u ↦ (G u)⁻¹) z :=
    (continuousAt_finiteMomentGram_inv lam hdet).comp
      continuous_spectralWeight.continuousAt
  have hb : Continuous b :=
    continuous_generalMonicMomentTail_spectralWeight r lam
  apply continuousAt_pi'
  intro j
  change ContinuousAt (fun u ↦ -∑ k, (G u)⁻¹ j k * b u k) z
  apply ContinuousAt.neg
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro k _
  exact (((continuous_apply k).continuousAt.comp
      ((continuous_apply j).continuousAt.comp hGinv)).mul
    ((continuous_apply k).continuousAt.comp hb.continuousAt))

theorem continuousAt_generalMonicEval_spectralWeight
    (r : ℕ) (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram r lam (spectralWeight z)).det ≠ 0) (t : ℝ) :
    ContinuousAt (fun u : ι → ℝ ↦
      generalMonicEval r
        (generalMonicCoefficients r lam (spectralWeight u)) t) z := by
  unfold generalMonicEval lowerPolynomialEval
  apply ContinuousAt.add continuousAt_const
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j _
  exact (((continuous_apply j).continuousAt.comp
    (continuousAt_generalMonicCoefficients_spectralWeight r lam hdet)).mul
      continuousAt_const)

theorem continuousAt_threeStepEval
    (lam : ι → ℝ) {z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam (spectralWeight z)).det ≠ 0) (t : ℝ) :
    ContinuousAt (fun u : ι → ℝ ↦ threeStepEval lam u t) z := by
  simpa [threeStepEval, threeStepCoefficients] using
    continuousAt_generalMonicEval_spectralWeight 3 lam hdet t

theorem tendsto_threeStepEnergy
    {z : ℕ → ι → ℝ} {zStar : ι → ℝ}
    (hz : Filter.Tendsto z Filter.atTop (nhds zStar)) (lam : ι → ℝ)
    (hdet : (finiteMomentGram 3 lam (spectralWeight zStar)).det ≠ 0) :
    Filter.Tendsto (fun k ↦ threeStepEnergy lam (z k)) Filter.atTop
      (nhds (threeStepEnergy lam zStar)) := by
  unfold threeStepEnergy cubicMonicEnergy spectralWeight
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_pi_nhds.1 hz i).pow 2).mul
    (((continuousAt_threeStepEval lam hdet (lam i)).tendsto.comp hz).pow 2)

end

end ProofProject
