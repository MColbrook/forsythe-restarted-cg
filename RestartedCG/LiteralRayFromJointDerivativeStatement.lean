module

public import RestartedCG.QuarticExampleLiteralNewtonStatement
public import RestartedCG.HopfRayArgumentStatement

@[expose] public section


namespace ForsytheCG

/-- The state derivative appearing in the ray integral is the joint derivative restricted to the
state direction. -/
def LiteralRayFromJointDerivative : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q μ : ℝ) (v : Z) (L : (ℝ × Z) →L[ℝ] Z),
      HasFDerivAt (fun u : ℝ × Z ↦ G u.1 u.2) L (q+μ,z (q+μ)+v) →
      fderiv ℝ (prescribedTranslatedField G z q μ) v = L.comp (ContinuousLinearMap.inr ℝ ℝ Z)

end ForsytheCG
