module

public import ProofProject.SixNodeRootRectangle
public import ProofProject.ThreeStepWeightRecovery

@[expose] public section


/-!
# Convergence recovered from the two six-node second-kind roots

Once the two separated roots of the recovered monic quadratic converge, the
six squared weights converge directly from the exact recovery identity.  The
statement is endpoint-safe: either limiting root may equal an
endpoint of its closed gap, in which case the corresponding limiting weight
is simply zero.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Coordinatewise recovery from convergent energy, cubic evaluations, and
the two labelled roots of the monic second-kind quadratic. -/
theorem sixNodeWeights_tendsto_of_recovery_root_tendsto
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ} {energy rho sigma : ℕ → ℝ}
    {cubicEval : ℕ → Fin 6 → ℝ}
    {energyStar rhoStar sigmaStar : ℝ}
    {cubicEvalStar : Fin 6 → ℝ}
    (henergy : Tendsto energy atTop (nhds energyStar))
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hsigma : Tendsto sigma atTop (nhds sigmaStar))
    (hcubic : Tendsto cubicEval atTop (nhds cubicEvalStar))
    (hcubic_ne : ∀ i, cubicEvalStar i ≠ 0)
    (hrecovery : ∀ n i,
      w n i = energy n * sixNodeNodalWeight lam i *
        ((lam i - rho n) * (lam i - sigma n)) / cubicEval n i) :
    let wStar : Fin 6 → ℝ := fun i ↦
      energyStar * sixNodeNodalWeight lam i *
        ((lam i - rhoStar) * (lam i - sigmaStar)) / cubicEvalStar i
    Tendsto w atTop (nhds wStar) := by
  dsimp only
  apply tendsto_pi_nhds.2
  intro i
  have hnum : Tendsto
      (fun n ↦ energy n * sixNodeNodalWeight lam i *
        ((lam i - rho n) * (lam i - sigma n))) atTop
      (nhds (energyStar * sixNodeNodalWeight lam i *
        ((lam i - rhoStar) * (lam i - sigmaStar)))) :=
    (henergy.mul tendsto_const_nhds).mul
      ((tendsto_const_nhds.sub hrho).mul
        (tendsto_const_nhds.sub hsigma))
  have hquot := hnum.div (tendsto_pi_nhds.1 hcubic i) (hcubic_ne i)
  exact hquot.congr' (Eventually.of_forall fun n ↦ (hrecovery n i).symm)

/-- Polynomial spelling of the same endpoint-safe recovery theorem. -/
theorem sixNodeWeights_tendsto_of_polynomialRecovery_root_tendsto
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ} {energy rho sigma : ℕ → ℝ}
    {cubic : ℕ → Polynomial ℝ}
    {energyStar rhoStar sigmaStar : ℝ}
    {cubicStar : Polynomial ℝ}
    (henergy : Tendsto energy atTop (nhds energyStar))
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hsigma : Tendsto sigma atTop (nhds sigmaStar))
    (hcubic : ∀ i, Tendsto (fun n ↦ (cubic n).eval (lam i)) atTop
      (nhds (cubicStar.eval (lam i))))
    (hcubic_ne : ∀ i, cubicStar.eval (lam i) ≠ 0)
    (hrecovery : ∀ n i,
      w n i = energy n * sixNodeNodalWeight lam i *
        ((lam i - rho n) * (lam i - sigma n)) /
          (cubic n).eval (lam i)) :
    let wStar : Fin 6 → ℝ := fun i ↦
      energyStar * sixNodeNodalWeight lam i *
        ((lam i - rhoStar) * (lam i - sigmaStar)) /
          cubicStar.eval (lam i)
    Tendsto w atTop (nhds wStar) := by
  apply sixNodeWeights_tendsto_of_recovery_root_tendsto
      henergy hrho hsigma (tendsto_pi_nhds.2 hcubic) hcubic_ne hrecovery

end

end ProofProject
