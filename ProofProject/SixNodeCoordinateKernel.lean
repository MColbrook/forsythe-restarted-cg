module

public import ProofProject.SixNodeSplitMassPreservation
public import ProofProject.SixNodeSmoothRecoveredCoordinates
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-!
# The clean six-node coordinate kernel

This module treats the finite-dimensional kernel argument in the linearized factor identity. A small simplification is available on the probability simplex:
instead of invoking stationarity of the energy gain to kill the scalar next-
energy variation, differentiated mass normalization kills it directly.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- If a cubic variation satisfies the scalar split
`Q*p + P*q = eta` on a clean fixed sheet, its differentiated mass is exactly
`eta` times the fixed mass, after clearing the factor `C^2`.

The proof is again a six-node coefficient calculation.  Pointwise,
`K*p*Q^2 = eta*K*Q - C*K*q`, and the nodal-weighted sum of `K*q` vanishes
because it has degree at most four. -/
theorem sixNode_scalarSplit_mass_identity
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K p q : Polynomial ℝ} {C eta : ℝ}
    (hC : C ≠ 0)
    (hKdeg : K.natDegree ≤ 2)
    (hqdeg : q.natDegree ≤ 2)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C)
    (hscalar : Q * p + P * q = Polynomial.C eta) :
    C ^ 2 *
        (∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
          p.eval (lam i) / P.eval (lam i) ^ 2) =
      eta * (∑ i : Fin 6, sixNodeNodalWeight lam i *
        K.eval (lam i) * Q.eval (lam i)) := by
  rw [sixNode_fixedSheet_mass_denominator_clearing hC hfixed]
  let T : Polynomial ℝ := K * q
  have hTdeg : T.natDegree < 5 := by
    have hmul : (K * q).natDegree ≤ 4 := by
      calc
        (K * q).natDegree ≤ K.natDegree + q.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 + 2 := Nat.add_le_add hKdeg hqdeg
        _ = 4 := by norm_num
    simpa [T] using hmul.trans_lt (by omega : 4 < 5)
  have hTsum :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * T.eval (lam i) = 0 :=
    lagrange_six_weighted_eval_eq_zero_of_natDegree_lt_five hlam hTdeg
  calc
    (∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) * Q.eval (lam i) ^ 2) =
      ∑ i : Fin 6,
        (eta * (sixNodeNodalWeight lam i * K.eval (lam i) *
            Q.eval (lam i)) -
          C * (sixNodeNodalWeight lam i * T.eval (lam i))) := by
      apply Finset.sum_congr rfl
      intro i _
      have hfixedEval := congrArg
        (fun F : Polynomial ℝ ↦ F.eval (lam i)) hfixed
      have hscalarEval := congrArg
        (fun F : Polynomial ℝ ↦ F.eval (lam i)) hscalar
      simp only [Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C] at hfixedEval hscalarEval
      rw [sixNodeNodalPolynomial_eval_node] at hfixedEval
      have hPQ : P.eval (lam i) * Q.eval (lam i) = C := by
        simpa using hfixedEval
      have hQp : Q.eval (lam i) * p.eval (lam i) =
          eta - P.eval (lam i) * q.eval (lam i) := by
        linarith
      calc
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) *
              Q.eval (lam i) ^ 2 =
            sixNodeNodalWeight lam i * K.eval (lam i) *
              Q.eval (lam i) *
                (Q.eval (lam i) * p.eval (lam i)) := by ring
        _ = sixNodeNodalWeight lam i * K.eval (lam i) *
              Q.eval (lam i) *
                (eta - P.eval (lam i) * q.eval (lam i)) := by rw [hQp]
        _ = eta * (sixNodeNodalWeight lam i * K.eval (lam i) *
              Q.eval (lam i)) -
            (P.eval (lam i) * Q.eval (lam i)) *
              (sixNodeNodalWeight lam i * T.eval (lam i)) := by
          simp only [T, Polynomial.eval_mul]
          ring
        _ = eta * (sixNodeNodalWeight lam i * K.eval (lam i) *
              Q.eval (lam i)) -
            C * (sixNodeNodalWeight lam i * T.eval (lam i)) := by rw [hPQ]
    _ = eta * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i)) -
        C * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          T.eval (lam i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = eta * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i)) := by rw [hTsum]; ring

/-- Exact injectivity of the clean fixed-sheet coordinate differential.

The hypotheses encode a tangent vector in the kernel of `(H,K,U)`:

* `hmassTangent` is differentiated probability normalization when `dH=dK=0`;
* `hfactor` is the differentiated factor identity when `dK=dU=0`;
* `k₁` and `p,q` have the degrees forced by monicity.

Reduction modulo the monic quadratic first kills `k₁`.  Differentiated
mass normalization then kills `eta` via `sixNode_scalarSplit_mass_identity`,
and coprimality kills the two cubic variations. -/
theorem sixNode_cleanFixedSheet_coordinateKernel
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K p q k₁ : Polynomial ℝ} {C eta : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q)
    (hK : Polynomial.IsMonicOfDegree K 2)
    (hpdeg : p.natDegree ≤ 2)
    (hqdeg : q.natDegree ≤ 2)
    (hk₁deg : k₁.natDegree ≤ 1)
    (hC : C ≠ 0)
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C)
    (hmass : ∑ i : Fin 6, sixNodeNodalWeight lam i *
      K.eval (lam i) * Q.eval (lam i) = 1)
    (hmassTangent : ∑ i : Fin 6, sixNodeNodalWeight lam i *
      K.eval (lam i) * p.eval (lam i) / P.eval (lam i) ^ 2 = 0)
    (hfactor : K * (Q * p + P * q) =
      Polynomial.C eta * K + Polynomial.C C * k₁) :
    p = 0 ∧ q = 0 ∧ k₁ = 0 ∧ eta = 0 := by
  have hk₁dvd : K ∣ Polynomial.C C * k₁ := by
    refine ⟨Q * p + P * q - Polynomial.C eta, ?_⟩
    calc
      Polynomial.C C * k₁ =
          K * (Q * p + P * q) - Polynomial.C eta * K := by
        rw [hfactor]
        ring
      _ = K * (Q * p + P * q - Polynomial.C eta) := by ring
  have hCk₁zero : Polynomial.C C * k₁ = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hk₁dvd
    rw [hK.natDegree_eq]
    exact (Polynomial.natDegree_C_mul_le C k₁).trans_lt
      (hk₁deg.trans_lt (by omega))
  have hk₁ : k₁ = 0 :=
    (mul_eq_zero.mp hCk₁zero).resolve_left (Polynomial.C_ne_zero.mpr hC)
  have hscalar : Q * p + P * q = Polynomial.C eta := by
    apply mul_left_cancel₀ hK.monic.ne_zero
    calc
      K * (Q * p + P * q) =
          Polynomial.C eta * K + Polynomial.C C * k₁ := hfactor
      _ = K * Polynomial.C eta := by rw [hk₁]; ring
  have hmassIdentity := sixNode_scalarSplit_mass_identity hlam hC
    (by rw [hK.natDegree_eq]) hqdeg hfixed hscalar
  have heta : eta = 0 := by
    rw [hmassTangent, hmass] at hmassIdentity
    simpa using hmassIdentity.symm
  have hsplitZero : Q * p + P * q = 0 := by
    rw [hscalar, heta, Polynomial.C_0]
  have hPdvd : P ∣ p := by
    apply hcoprime.dvd_of_dvd_mul_left
    refine ⟨-q, ?_⟩
    linear_combination hsplitZero
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hPdvd
    rw [hP.natDegree_eq]
    omega
  have hQdvd : Q ∣ q := by
    apply hcoprime.symm.dvd_of_dvd_mul_left
    refine ⟨-p, ?_⟩
    linear_combination hsplitZero
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hQdvd
    rw [hQ.natDegree_eq]
    omega
  exact ⟨hp, hq, hk₁, heta⟩

/-- The linear functional cutting out the tangent space of the probability
simplex. -/
def sixNodeWeightSumLinear : (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin 6, v i
  map_add' v z := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Finset.mul_sum]

/-- The five-dimensional tangent space to the six-node probability
simplex. -/
abbrev SixNodeProbabilityTangent : Type :=
  LinearMap.ker sixNodeWeightSumLinear

/-- The target space of the differential of
`sixNodeExplicitFactorCoordinates`: one energy, two free quadratic
coefficients, and two affine-normal coefficients. -/
abbrev SixNodeFactorCoordinateSpace : Type :=
  ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)

theorem sixNodeWeightSumLinear_ne_zero : sixNodeWeightSumLinear ≠ 0 := by
  intro hzero
  have h := LinearMap.congr_fun hzero (fun _ : Fin 6 ↦ (1 : ℝ))
  norm_num [sixNodeWeightSumLinear] at h

theorem sixNodeProbabilityTangent_finrank :
    Module.finrank ℝ SixNodeProbabilityTangent = 5 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero
    (f := sixNodeWeightSumLinear) sixNodeWeightSumLinear_ne_zero
  change Module.finrank ℝ SixNodeProbabilityTangent + 1 =
      Module.finrank ℝ (Fin 6 → ℝ) at h
  rw [Module.finrank_pi] at h
  norm_num at h
  omega

theorem sixNodeFactorCoordinateSpace_finrank :
    Module.finrank ℝ SixNodeFactorCoordinateSpace = 5 := by
  simp [SixNodeFactorCoordinateSpace]

/-- Once injectivity of the actual coordinate differential on the
sum-zero tangent has been established, equal finite dimensions promote it
to surjectivity. -/
theorem sixNode_coordinateLinearMap_surjective_of_injective
    (L : SixNodeProbabilityTangent →ₗ[ℝ] SixNodeFactorCoordinateSpace)
    (hL : Function.Injective L) :
    Function.Surjective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hL
  rw [sixNodeProbabilityTangent_finrank,
    sixNodeFactorCoordinateSpace_finrank]

/-- The corresponding linear equivalence, ready for the inverse-function
theorem after the actual `fderiv` is identified with `L`. -/
noncomputable def sixNode_coordinateLinearEquivOfInjective
    (L : SixNodeProbabilityTangent →ₗ[ℝ] SixNodeFactorCoordinateSpace)
    (hL : Function.Injective L) :
    SixNodeProbabilityTangent ≃ₗ[ℝ] SixNodeFactorCoordinateSpace :=
  LinearEquiv.ofBijective L
    ⟨hL, sixNode_coordinateLinearMap_surjective_of_injective L hL⟩

/-- The actual derivative of the explicit `(H,K,U)` coordinate map,
restricted to the probability-simplex tangent. -/
def sixNodeExplicitFactorCoordinateTangentFDeriv
    (lam w : Fin 6 → ℝ) :
    SixNodeProbabilityTangent →L[ℝ] SixNodeFactorCoordinateSpace :=
  (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w).comp
    (LinearMap.ker sixNodeWeightSumLinear).subtypeL

/-- Smoothness proved for the explicit coordinate formulas supplies their
actual Fréchet derivative on every positive regular chart. -/
theorem hasFDerivAt_sixNodeExplicitFactorCoordinates_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    HasFDerivAt (sixNodeExplicitFactorCoordinates lam)
  (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) w :=
  ((contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
    hlam hw heval).differentiableAt (by simp)).hasFDerivAt

/-- Conditional inverse derivative for the explicit coordinate chart.  The
only remaining input is injectivity of the displayed actual restricted
`fderiv`; the finite-dimensional promotion itself is now automatic. -/
noncomputable def sixNodeExplicitFactorCoordinateTangentLinearEquiv
    (lam w : Fin 6 → ℝ)
    (hinj : Function.Injective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w)) :
    SixNodeProbabilityTangent ≃ₗ[ℝ] SixNodeFactorCoordinateSpace :=
  sixNode_coordinateLinearEquivOfInjective
    (sixNodeExplicitFactorCoordinateTangentFDeriv lam w).toLinearMap hinj

end

end ProofProject
