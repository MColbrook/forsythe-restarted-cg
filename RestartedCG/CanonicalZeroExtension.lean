module

public import RestartedCG.CanonicalZeroExtensionStatement
public import ProofProject.ThreeStepPersistentSupport

@[expose] public section


open Polynomial ProofProject
open scoped BigOperators

namespace RestartedCG

private theorem extendWeightsByZero_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ↥S → ℝ) (f : ι → ℝ) :
    (∑ i, extendWeightsByZero S v i * f i) = ∑ i : ↥S, v i * f i := by
  have h := sum_subtype_eq_sum_of_eq_zero_outside S
    (fun i ↦ extendWeightsByZero S v i * f i)
    (fun i hi ↦ by simp [extendWeightsByZero, hi])
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendWeightsByZero, i.property]

private theorem canonicalZeroExtensionPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (s : ℕ) (lam : ι → ℝ) (v : ↥S → ℝ) :
    let E := extendWeightsByZero S
    let mu := fun i : ↥S ↦ lam i
    finiteMomentGram s lam (E v) = finiteMomentGram s mu v ∧
    generalMonicCoefficients s lam (E v) = generalMonicCoefficients s mu v ∧
    canonicalMonicPolynomial s lam (E v) = canonicalMonicPolynomial s mu v ∧
    canonicalResidualPolynomial s lam (E v) = canonicalResidualPolynomial s mu v ∧
    canonicalMonicEnergy s lam (E v) = canonicalMonicEnergy s mu v ∧
    canonicalResidualEnergy s lam (E v) = canonicalResidualEnergy s mu v ∧
    generalSquaredWeightMap s lam (E v) = E (generalSquaredWeightMap s mu v) := by
  intro E mu
  have hGram : finiteMomentGram s lam (E v) = finiteMomentGram s mu v := by
    ext j k
    exact extendWeightsByZero_sum S v (fun i ↦ lam i ^ ((j : ℕ) + (k : ℕ)))
  have hTail : generalMonicMomentTail s lam (E v) = generalMonicMomentTail s mu v := by
    funext j
    exact extendWeightsByZero_sum S v (fun i ↦ lam i ^ (s + (j : ℕ)))
  have hCoeff : generalMonicCoefficients s lam (E v) = generalMonicCoefficients s mu v := by
    simp only [generalMonicCoefficients, hGram, hTail]
  have hP : canonicalMonicPolynomial s lam (E v) = canonicalMonicPolynomial s mu v := by
    simp only [canonicalMonicPolynomial, hCoeff]
  have hR : canonicalResidualPolynomial s lam (E v) = canonicalResidualPolynomial s mu v := by
    simp only [canonicalResidualPolynomial, hP]
  have hH : canonicalMonicEnergy s lam (E v) = canonicalMonicEnergy s mu v := by
    simp only [canonicalMonicEnergy, hP]
    exact extendWeightsByZero_sum S v (fun i ↦ (canonicalMonicPolynomial s mu v).eval (lam i) ^ 2)
  have hE : canonicalResidualEnergy s lam (E v) = canonicalResidualEnergy s mu v := by
    simp only [canonicalResidualEnergy, hR]
    exact extendWeightsByZero_sum S v
      (fun i ↦ (canonicalResidualPolynomial s mu v).eval (lam i) ^ 2)
  refine ⟨hGram, hCoeff, hP, hR, hH, hE, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp [E, generalSquaredWeightMap, extendWeightsByZero, hi, hR, hE, mu]
  · simp [E, generalSquaredWeightMap, extendWeightsByZero, hi]

theorem canonicalZeroExtension.{u} : CanonicalZeroExtension.{u} := by
  intro ι _ _ S s lam v E mu T T'
  obtain ⟨hGram, hCoeff, hP, hR, hH, hE, hT⟩ := canonicalZeroExtensionPhase S s lam v
  have hNext := (canonicalZeroExtensionPhase S s lam (T' v)).2.2.2.2.2.2
  refine ⟨extendWeightsByZero_sum S v, hGram, hCoeff, hP, hR, hH, hE, hT, ?_⟩
  rw [show T (E v) = E (T' v) from hT]
  exact hNext

end RestartedCG
