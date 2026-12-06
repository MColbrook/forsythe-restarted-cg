module

public import RestartedCG.QuarticExampleRawResidualStatement

@[expose] public section


namespace ForsytheCG

/-- The exact normalized signed extension of a four-step CG weight update. -/
noncomputable def prescribedRawUpdate (nodes w : Fin 8 → ℝ) (c : Fin 4 → ℝ) (i : Fin 8) : ℝ :=
  prescribedRawNumerator nodes w c i / prescribedRawNormalization nodes w c

/-- Fixed-node stability of the normalized update and the admissible
second-restart radius when the first weights are in (S.4.3). -/
def PrescribedRawUpdateStability : Prop :=
  ∀ (nodes w₀ w : Fin 8 → ℝ) (c₀ c : Fin 4 → ℝ),
    (∀ i, nodes i ∈ Set.Ioo 1 10) → (∀ i, 0 ≤ w₀ i ∧ w₀ i ≤ 1) →
    ‖w - w₀‖ ≤ supplementDyadic (-900000) →
    ‖c₀‖ ≤ supplementDyadic 65 → ‖c‖ ≤ supplementDyadic 65 →
    ‖c - c₀‖ ≤ supplementDyadic 144 * ‖w - w₀‖ →
    (∀ i, supplementDyadic (-30) < |prescribedRawFactor c₀ (nodes i)|) →
    supplementDyadic (-79) < prescribedRawNormalization nodes w₀ c₀ →
    ‖prescribedRawUpdate nodes w c - prescribedRawUpdate nodes w₀ c₀‖ ≤
      supplementDyadic 325 * ‖w - w₀‖ ∧
    (‖w - w₀‖ ≤ 4 * supplementDyadic (-1000000) →
      ‖prescribedRawUpdate nodes w c - prescribedRawUpdate nodes w₀ c₀‖ <
        supplementDyadic (-900000))

end ForsytheCG