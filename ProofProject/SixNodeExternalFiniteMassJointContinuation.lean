module

public import ProofProject.SixNodeExternalFiniteMassJointBarrier

@[expose] public section


/-!
# Joint finite-mass continuation of the six-node endpoint normal

This small composition module keeps the expensive algebraic smoothness
proof cached separately.  It combines the returned-core chart with the
moving endpoint evaluation.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The explicit endpoint normal as a function of a core weight and an
endpoint. -/
def sixNodeExplicitFactorNormalJointEval
    (lam : Fin 6 → ℝ) (q : SixNodeExternalReturnBase) : ℝ :=
  (sixNodeExplicitFactorNormal lam q.1).eval q.2

/-- The joint returned endpoint normal factors through the joint
returned-core chart and the explicit endpoint-normal chart. -/
theorem sixNodeExternalReturnedNormalJointEval_eq_comp
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) :
    sixNodeExternalReturnedNormalJointEval lam eta =
      sixNodeExplicitFactorNormalJointEval lam ∘
        (fun q : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta q, q.1.2)) := by
  rfl

/-- The full joint returned endpoint-normal map is smooth on the joint
regular locus. -/
theorem contDiffAt_sixNodeExternalReturnedNormalJointEval
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedJointRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedNormalJointEval lam eta) p := by
  have hchart : ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreJointChart lam eta) p :=
    contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular
  have hpair : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        (sixNodeExternalReturnedCoreJointChart lam eta q, q.1.2)) p :=
    hchart.prodMk (by fun_prop)
  have houter : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam)
      (sixNodeExternalReturnedCoreJointChart lam eta p, p.1.2) := by
    exact contDiffAt_sixNodeExplicitFactorNormal_jointEval hlam
      hregular.2.2.2.2.1 hregular.2.2.2.2.2.1
        hregular.2.2.2.2.2.2
  have hcomp : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalJointEval lam ∘
        (fun q : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta q, q.1.2))) p :=
    houter.comp p hpair
  have heq : sixNodeExternalReturnedNormalJointEval lam eta =ᶠ[nhds p]
      sixNodeExplicitFactorNormalJointEval lam ∘
        (fun q : SixNodeExternalReturnPoint κ ↦
          (sixNodeExternalReturnedCoreJointChart lam eta q, q.1.2)) :=
    Filter.Eventually.of_forall
      (congrFun (sixNodeExternalReturnedNormalJointEval_eq_comp lam eta))
  exact hcomp.congr_of_eventuallyEq heq

end

end ProofProject
