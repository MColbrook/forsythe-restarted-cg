module

public import RestartedCG.FiniteComplexSpectralSplitStatement
public import RestartedCG.PolynomialRootSeparation
public import RestartedCG.PolynomialSpectralSplit

@[expose] public section


namespace ForsytheCG

open Polynomial

private theorem smul_cancel_complex {E : Type*} [AddCommGroup E] [Module ℂ E]
    {a : ℂ} (ha : a ≠ 0) {x y : E} (h : a • x = a • y) : x = y := by
  apply_fun fun z : E ↦ a⁻¹ • z at h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h

theorem finiteComplexSpectralSplitting : FiniteComplexSpectralSplitting.{u} := by
  intro E _ _ _ L α hα hα1
  obtain ⟨ρ, p, q, hαρ, hρ1, hp, hq, hf, hpq, hXq, hInner, hOuter⟩ :=
    polynomialRootSeparation L.charpoly α hα hα1 L.charpoly_monic
  have hAnn : aeval L (p * q) = 0 := hf ▸ L.aeval_self_charpoly
  obtain ⟨S⟩ := polynomialSpectralSplitting ℂ (Module.End ℂ E) L p q hpq hXq hAnn
  refine ⟨ρ, p, q, S, hαρ, hρ1, ?_, ?_, hInner, hOuter⟩
  · intro μ hμ
    by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    apply Or.inr
    obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_mem_spectrum).2 hμ).exists_hasEigenvector
    have hxEval : (L * S.stable) x = μ • x := Module.End.mem_eigenspace_iff.1 hx.1
    have hProd : S.stable * (L * S.stable) = L * S.stable := by
      calc
        S.stable * (L * S.stable) = (S.stable * L) * S.stable := (mul_assoc _ _ _).symm
        _ = L * S.stable := by
          rw [← S.commute_stable.eq, mul_assoc, S.stable_idem]
    have hPx : S.stable x = x := by
      have h' := DFunLike.congr_fun hProd x
      change S.stable ((L * S.stable) x) = (L * S.stable) x at h'
      rw [hxEval, map_smul] at h'
      exact smul_cancel_complex hμ0 h'
    have hLx : L x = μ • x := by simpa only [Module.End.mul_apply, hPx] using hxEval
    have h' := DFunLike.congr_fun S.stable_annihilator x
    change aeval L p (S.stable x) = 0 at h'
    rw [hPx, Module.End.aeval_apply_of_mem_apply_eq_smul hLx] at h'
    exact (smul_eq_zero.1 h').resolve_right hx.2
  · intro μ hμ
    by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    apply Or.inr
    obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_mem_spectrum).2 hμ).exists_hasEigenvector
    have hxEval : S.backward x = μ • x := Module.End.mem_eigenspace_iff.1 hx.1
    have hQx : S.unstable x = x := by
      have h' := DFunLike.congr_fun S.backward_range x
      change S.unstable (S.backward x) = S.backward x at h'
      rw [hxEval, map_smul] at h'
      exact smul_cancel_complex hμ0 h'
    have hLx : L x = μ⁻¹ • x := by
      have h' := DFunLike.congr_fun S.backward_right x
      change L (S.backward x) = S.unstable x at h'
      rw [hxEval, map_smul, hQx] at h'
      exact smul_cancel_complex hμ0 (by rwa [smul_smul, mul_inv_cancel₀ hμ0, one_smul])
    have h' := DFunLike.congr_fun S.unstable_annihilator x
    change aeval L q (S.unstable x) = 0 at h'
    rw [hQx, Module.End.aeval_apply_of_mem_apply_eq_smul hLx] at h'
    exact (smul_eq_zero.1 h').resolve_right hx.2

end ForsytheCG
