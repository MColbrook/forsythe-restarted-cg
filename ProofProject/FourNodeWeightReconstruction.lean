module

public import ProofProject.RetractedCoefficientLimits

@[expose] public section


/-!
# Reconstructing a regular four-node weight limit

Once the four-node parameter, the monic quadratic coefficients, and its
weighted energy converge, the four-node identities determines every supported weight
coordinate. This lemma is independent of any exact
or pseudo-orbit recurrence.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight determined on a fixed four-node face by limiting parameter,
energy, and monic quadratic coefficients. -/
def reconstructedFourNodeWeight (lam : ι → ℝ) (S : Finset ι)
    (alpha H p₁ p₀ : ℝ) : ι → ℝ := fun i ↦
  if i ∈ S then
    H * (lam i - alpha) * Lagrange.nodalWeight S lam i /
      twoStepLimitEval p₁ p₀ (lam i)
  else 0

/-- A supported regular four-node weight sequence converges as soon as its
extended parameter, its two monic coefficients, and its monic energy do.

The nodewise nonvanishing assumption is necessary: reconstruction divides by
the limiting monic quadratic at each supported node.  No positivity or
probability normalization is used beyond the two displayed nonzero
denominators needed by the exact Lagrange identity. -/
theorem tendsto_supported_fourNodeWeight_of_alpha_coefficients_energy
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {w : ℕ → ι → ℝ}
    (hsupport : ∀ n i, i ∉ S → w n i = 0)
    (hdet : ∀ n, twoMomentDet lam (w n) ≠ 0)
    (henergyNe : ∀ n, twoMonicEnergy lam (w n) ≠ 0)
    {alpha H p₁ p₀ : ℝ}
    (halpha : Tendsto (fun n ↦ fourNodeAlpha lam S (w n))
      atTop (nhds alpha))
    (hcoeff : Tendsto (fun n ↦ twoMonicCoefficients lam (w n))
      atTop (nhds (p₁, p₀)))
    (henergy : Tendsto (fun n ↦ twoMonicEnergy lam (w n))
      atTop (nhds H))
    (hnode : ∀ i ∈ S, twoStepLimitEval p₁ p₀ (lam i) ≠ 0) :
    Tendsto w atTop
      (nhds (reconstructedFourNodeWeight lam S alpha H p₁ p₀)) := by
  apply tendsto_pi_nhds.2
  intro i
  by_cases hi : i ∈ S
  · have heval : Tendsto
        (fun n ↦ twoMonicEval lam (w n) (lam i)) atTop
        (nhds (twoStepLimitEval p₁ p₀ (lam i))) :=
      tendsto_twoMonicEval_of_twoMonicCoefficients hcoeff
    have hnum : Tendsto
        (fun n ↦ twoMonicEnergy lam (w n) *
          (lam i - fourNodeAlpha lam S (w n)) *
            Lagrange.nodalWeight S lam i)
        atTop
        (nhds (H * (lam i - alpha) * Lagrange.nodalWeight S lam i)) := by
      exact (henergy.mul (tendsto_const_nhds.sub halpha)).mul
        tendsto_const_nhds
    have hquot := hnum.div heval (hnode i hi)
    have hevalNe : ∀ᶠ n in atTop,
        twoMonicEval lam (w n) (lam i) ≠ 0 :=
      heval.eventually (eventually_ne_nhds (hnode i hi))
    have hformula : ∀ᶠ n in atTop,
        w n i =
          (twoMonicEnergy lam (w n) *
            (lam i - fourNodeAlpha lam S (w n)) *
              Lagrange.nodalWeight S lam i) /
            twoMonicEval lam (w n) (lam i) := by
      filter_upwards [hevalNe] with n hne
      apply (eq_div_iff hne).2
      exact fourNode_weight_times_orthogonal_eval hlam hS
        (hsupport n) (hdet n) (henergyNe n) i hi
    have hEq :
        (fun n ↦
          (twoMonicEnergy lam (w n) *
            (lam i - fourNodeAlpha lam S (w n)) *
              Lagrange.nodalWeight S lam i) /
            twoMonicEval lam (w n) (lam i)) =ᶠ[atTop]
          (fun n ↦ w n i) :=
      hformula.mono fun _ hn ↦ hn.symm
    simpa [reconstructedFourNodeWeight, hi] using hquot.congr' hEq
  · have hzero : (fun n ↦ w n i) = fun _ ↦ 0 := by
      funext n
      exact hsupport n i hi
    rw [hzero]
    simpa [reconstructedFourNodeWeight, hi] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))

end

end ProofProject
