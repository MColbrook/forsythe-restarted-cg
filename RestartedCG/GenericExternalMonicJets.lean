module

public import RestartedCG.GenericExternalMonicJetsStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

private theorem finiteKernelMoments {ι : Type} [Fintype ι] (s : ℕ) (ξ w : ι → ℝ) (g : ℝ)
    (hs : 0 < s) (hdet : (finiteMomentGram s ξ w).det ≠ 0) :
    ∃ K : ℝ[X], K.natDegree < s ∧
      ∀ j : Fin s, ∑ i, w i * K.eval (ξ i) * ξ i ^ (j : ℕ) = g ^ (j : ℕ) := by
  let k := finiteReproducingKernelCoefficients s ξ w g
  refine ⟨twoRestartLowerVariationPolynomial k,
    twoRestartLowerVariationPolynomial_natDegree_lt hs k, ?_⟩
  intro j
  simp only [twoRestartLowerVariationPolynomial_eval]
  exact finiteReproducingKernelCoefficients_moment s ξ w g hdet j

/-- Arbitrary-degree inverse-Gram Uvarov identities are reused from
`ProofProject.TwoRestartGenericExternalUvarov`. -/
theorem genericExternalMonicJets : GenericExternalMonicJets := by
  intro ι _ _ s ξ w g ν wRaw wQ P Q z p q pOut qOut hs hν _ hdetP hdetQ hCore hNeutral
  obtain ⟨KP, hKP, hMP⟩ := finiteKernelMoments s ξ w (ξ g) hs hdetP
  obtain ⟨Kraw, hKraw, hMraw⟩ := finiteKernelMoments s ξ wRaw (ξ g) hs hdetQ
  let KQ := C ν * Kraw
  have hKQ : KQ.natDegree < s :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt hKraw
  have hMQ (j : Fin s) : ∑ i, wQ i * KQ.eval (ξ i) * ξ i ^ (j : ℕ) = ξ g ^ (j : ℕ) := by
    rw [← hMraw j]
    apply Finset.sum_congr rfl
    intro i _
    simp only [wQ, KQ, eval_mul, eval_C]
    field_simp [hν.ne']
  have hp : p = C (-P.eval (ξ g)) * KP :=
    twoRestartPolynomial_eq_smul_kernel_of_moments ξ w p KP (ξ g) (-P.eval (ξ g))
      hdetP (twoRestartGeneralMonicVariation_natDegree_lt hs _ _ _) hKP
      (by simpa only [p, z, P, neg_mul] using
        twoRestartGeneralMonicVariation_externalInsertion g hdetP) hMP
  have hq : q = C (3 * ν * P.eval (ξ g)) * Kraw :=
    twoRestartPolynomial_eq_smul_kernel_of_moments ξ wRaw q Kraw (ξ g)
      (3 * ν * P.eval (ξ g)) hdetQ (twoRestartGeneralMonicVariation_natDegree_lt hs _ _ _)
      hKraw (twoRestartGeneralMonicVariation_next_externalInsertion g hdetP hdetQ hCore hNeutral) hMraw
  have hpOut : pOut = C (-4 * P.eval (ξ g)) * KP :=
    twoRestartGeneralMonicVariation_returnedCore_eq_kernel hs g KP hν.ne'
      hdetP hdetQ hCore hNeutral hKP hMP
  have hqOut : qOut = C (4 * ν * P.eval (ξ g)) * Kraw :=
    twoRestartGeneralMonicVariation_returnedPartner_eq_kernel hs g Kraw hν.ne'
      hdetP hdetQ hCore hNeutral hKraw hMraw
  refine ⟨KP, KQ, hKP, hKQ, hMP, hMQ, hp, ?_, hpOut, ?_⟩
  · change q = C (3 * P.eval (ξ g)) * (C ν * Kraw)
    rw [hq, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring
  · change qOut = C (4 * P.eval (ξ g)) * (C ν * Kraw)
    rw [hqOut, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring

end RestartedCG
