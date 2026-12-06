module

public import ProofProject.TwoStepUniform
public import ProofProject.GeneralDoubleOrthogonality

@[expose] public section


/-!
# Double orthogonality for two successive restart-two blocks

The degree-specific content in this module is only orthogonality against an
affine test.  The two-update algebra is delegated to
`general_double_orthogonality` and is shared with restart three.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem twoMonic_orthogonal_affine {lam w : ι → ℝ}
    (hdet : twoMomentDet lam w ≠ 0) (c d : ℝ) :
    ∑ i, w i * twoMonicEval lam w (lam i) * (c * lam i + d) = 0 := by
  have h0 := twoMonic_orthogonal_zero (lam := lam) (w := w) hdet
  have h1 := twoMonic_orthogonal_one (lam := lam) (w := w) hdet
  calc
    ∑ i, w i * twoMonicEval lam w (lam i) * (c * lam i + d) =
        c * (∑ i, w i * twoMonicEval lam w (lam i) * lam i) +
          d * (∑ i, w i * twoMonicEval lam w (lam i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h0, h1]; ring

theorem twoStep_two_weight_update {lam y z u : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u) (i : ι) :
    spectralWeight u i =
      spectralWeight y i *
          twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) ^ 2 /
        (twoMonicEnergy lam (spectralWeight y) *
          twoMonicEnergy lam (spectralWeight z)) := by
  have hyz' := hyz
  have hzu' := hzu
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu'
  have hH := hyz'.2.2.2.1
  have hJ := hzu'.2.2.2.1
  rw [isTwoStepSpectralBlock_weight_update hzu i,
    isTwoStepSpectralBlock_weight_update hyz i]
  unfold twoBlockProduct
  field_simp [hH.ne', hJ.ne']

theorem twoStep_double_orthogonality {lam y z u v : ι → ℝ}
    (hyz : IsTwoStepSpectralBlock lam y z)
    (hzu : IsTwoStepSpectralBlock lam z u)
    (huv : IsTwoStepSpectralBlock lam u v) (c d : ℝ) :
    ∑ i, spectralWeight u i *
        (twoMonicEval lam (spectralWeight u) (lam i) -
          twoMonicEval lam (spectralWeight y) (lam i)) *
        (c * lam i + d) =
      -(twoMonicEnergy lam (spectralWeight y) *
          twoMonicEnergy lam (spectralWeight z))⁻¹ *
        ∑ i, spectralWeight y i *
          twoMonicEval lam (spectralWeight y) (lam i) * (c * lam i + d) *
          (twoBlockProduct lam (spectralWeight y) (spectralWeight z) (lam i) -
            twoMonicEnergy lam (spectralWeight z)) ^ 2 := by
  have hyz' := hyz
  have hzu' := hzu
  have huv' := huv
  dsimp [IsTwoStepSpectralBlock] at hyz' hzu' huv'
  let w₀ := spectralWeight y
  let w₁ := spectralWeight z
  let w₂ := spectralWeight u
  let p₀ : ι → ℝ := fun i ↦ twoMonicEval lam w₀ (lam i)
  let p₁ : ι → ℝ := fun i ↦ twoMonicEval lam w₁ (lam i)
  let p₂ : ι → ℝ := fun i ↦ twoMonicEval lam w₂ (lam i)
  let phi : ι → ℝ := fun i ↦ c * lam i + d
  let H₀ := twoMonicEnergy lam w₀
  let H₁ := twoMonicEnergy lam w₁
  have hupdate₀ (i : ι) : w₁ i = w₀ i * p₀ i ^ 2 / H₀ := by
    simpa [w₀, w₁, p₀, H₀] using isTwoStepSpectralBlock_weight_update hyz i
  have hupdate₁ (i : ι) : w₂ i = w₁ i * p₁ i ^ 2 / H₁ := by
    simpa [w₁, w₂, p₁, H₁] using isTwoStepSpectralBlock_weight_update hzu i
  have horth₀ : ∑ i, w₀ i * p₀ i * phi i = 0 := by
    simpa [w₀, p₀, phi] using twoMonic_orthogonal_affine hyz'.2.1 c d
  have horth₁ : ∑ i, w₁ i * p₁ i * phi i = 0 := by
    simpa [w₁, p₁, phi] using twoMonic_orthogonal_affine hzu'.2.1 c d
  have horth₂ : ∑ i, w₂ i * p₂ i * phi i = 0 := by
    simpa [w₂, p₂, phi] using twoMonic_orthogonal_affine huv'.2.1 c d
  have h := general_double_orthogonality hupdate₀ hupdate₁
    hyz'.2.2.2.1.ne' hzu'.2.2.2.1.ne' horth₀ horth₁ horth₂
  simpa [w₀, w₁, w₂, p₀, p₁, p₂, phi, H₀, H₁, twoBlockProduct] using h

end

end ProofProject
