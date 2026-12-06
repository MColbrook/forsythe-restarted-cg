module

public import RestartedCG.QuarticExampleRealFourierSpaceStatement

@[expose] public section


namespace ForsytheCG

/-- Real normalized Fourier data of finite H¹ energy give a point of
the exact complete gauge space, with its Sobolev norm. -/
def PrescribedGaugeRealization : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (κ : E →L[ℝ] E) (a : E →L[ℝ] ℂ) (u : ℤ → E),
    (∀ k, u (-k) = κ (u k)) → a (u 1) = 0 →
    Summable (fun k : ℤ ↦ (1+(k : ℝ)^2)*‖u k‖^2) →
    ∃ h : (realPeriodicFirstMode κ a).ker,
      (∀ k, periodicDecodedCoefficient periodicH1Weight (h.val.val) k = u k) ∧
      ‖h‖ = Real.sqrt ((2*Real.pi)*∑' k : ℤ, (1+(k : ℝ)^2)*‖u k‖^2)

end ForsytheCG
