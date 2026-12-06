module

public import RestartedCG.UnipotentBlockBranchesStatement
public import RestartedCG.UnipotentInverse
public import RestartedCG.UniformInverseBranches

@[expose] public section


open scoped NNReal

namespace ForsytheCG

theorem unipotentBlockBranches : UnipotentBlockBranches := by
  intro E _ _ _ _ G N K C θ hK hθ₀ hθ₁ h
  obtain ⟨l, hl, hSmall⟩ := inverseBlockLength (C : ℝ) θ hθ₀ hθ₁
  let M : NNReal := 1 + l * C + ((l : NNReal) * (l + 1) / 2) * C ^ 2
  have hM' : (M : ℝ) = 1 + l * (C : ℝ) + ((l : ℝ) * (l + 1) / 2) * (C : ℝ) ^ 2 := by
    simp [M]
  have hSmall' : 2 * (M : ℝ) * θ ^ l < 1 := by simpa only [hM'] using hSmall
  refine ⟨l, hl, hSmall', ?_⟩
  classical
  let unitAt (p : E) (hp : p ∈ K) : (E →L[ℝ] E)ˣ :=
    let hInv := unipotentInversePowers (E →L[ℝ] E) (N p) (h p hp).2.2.1
    ⟨1 + N p, 1 - N p + (N p) ^ 2, hInv.2.1, hInv.1⟩
  let A (p : E) : E ≃L[ℝ] E :=
    if hp : p ∈ K then ContinuousLinearEquiv.ofUnit (unitAt p hp ^ l)
    else ContinuousLinearEquiv.refl ℝ E
  apply uniformLocalInverseBranches E (G^[l]) A K M hK
  intro p hp
  have hpA : A p = ContinuousLinearEquiv.ofUnit (unitAt p hp ^ l) := dif_pos hp
  have hpDer : (A p : E →L[ℝ] E) = (1 + N p) ^ l := by
    rw [hpA]
    change (↑(unitAt p hp ^ l) : E →L[ℝ] E) = (1 + N p) ^ l
    simp [unitAt]
  have hpInv : ((A p).symm : E →L[ℝ] E) = (1 - N p + (N p) ^ 2) ^ l := by
    rw [hpA]
    change (↑((unitAt p hp ^ l)⁻¹) : E →L[ℝ] E) = (1 - N p + (N p) ^ 2) ^ l
    simp [unitAt, inv_pow]
  refine ⟨by rw [hpDer]; exact (h p hp).2.1.iterate (h p hp).1 l, ?_⟩
  rw [hpInv]
  apply NNReal.coe_le_coe.1
  rw [hM']
  have hN : ‖N p‖ ≤ (C : ℝ) := by exact_mod_cast (h p hp).2.2.2
  refine (unipotentInverseNormBound (E →L[ℝ] E) (N p) (h p hp).2.2.1 l).trans ?_
  gcongr

end ForsytheCG
