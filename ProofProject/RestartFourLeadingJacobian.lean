module

public import ProofProject.RestartFourLeadingField

@[expose] public section


/-!
# Linearization of the restart-four leading field

The quadratic intrinsic-normal terms disappear at the critical equilibrium.
This module identifies the derivative of the actual seven-dimensional leading
field with the exact matrix whose spectrum is certified in the specified target.
-/

namespace ProofProject

noncomputable section

open scoped ContDiff

private theorem hasFDerivAt_mul_sq_of_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f u : X → ℝ} {x : X} {u' : X →L[ℝ] ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : HasFDerivAt u u' x)
    (hux : u x = 0) :
    HasFDerivAt (fun y ↦ f y * u y ^ 2) (0 : X →L[ℝ] ℝ) x := by
  have hraw := hf.hasFDerivAt.mul (hu.pow 2)
  have hfun : (fun y ↦ f y * u y ^ 2) = f * fun y ↦ u y ^ 2 := by
    funext y
    rfl
  rw [hfun]
  apply hraw.congr_fderiv
  ext v
  simp [hux]

private def restartFourBIndex : Fin 3 → Fin 7 := ![2, 3, 4]

private def restartFourPhiIndex : Fin 2 → Fin 7 := ![5, 6]

/-- Regularity hypotheses for the scalar coefficients that do not occur in
the specified Jacobian formula. -/
structure RestartFourLeadingCoefficientRegularity
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q a : ℝ) : Prop where
  beta : DifferentiableAt ℝ beta a
  qTwo : ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ qTwo x j) a
  kappa : DifferentiableAt ℝ (restartFourKappa d q) a
  normal : ∀ g : Fin 2,
    HasDerivAt (fun x ↦ restartFourNormalCoeff d q x g)
      (deriv (fun x ↦ restartFourNormalCoeff d q x g) a) a
  tangent : ∀ g : Fin 2, ∀ j : Fin 3,
    HasDerivAt (fun x ↦ d.tangent q x g j)
      (deriv (fun x ↦ d.tangent q x g j) a) a
  ell : ∀ g : Fin 2,
    DifferentiableAt ℝ (fun x ↦ restartFourEll d q x g) a

/-- At a critical equilibrium, the Fréchet derivative of the scalar leading
field is exactly the specified scalar Jacobian. -/
theorem restartFourLeadingField_hasFDerivAt_equilibrium
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    (hcritical : RestartFourCriticalEquations d q (d.alpha q)
      (d.amplitude q))
    (hreg : RestartFourLeadingCoefficientRegularity d beta qTwo q (d.alpha q)) :
    HasFDerivAt (restartFourLeadingField d beta qTwo q)
      ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap
      (restartFourLeadingEquilibrium d q) := by
  let zBase := restartFourLeadingEquilibrium d q
  let proj (j : Fin 7) : (Fin 7 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj j
  have hTangent (j : Fin 3) : HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        x (restartFourBIndex j) + qTwo (x 0) j * x 1 ^ 2 +
          (d.amplitude q 0 * Real.exp (x 5) * d.tangent q (x 0) 0 j +
            d.amplitude q 1 * Real.exp (x 6) * d.tangent q (x 0) 1 j))
      ((proj (restartFourBIndex j)) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase := by
    have ha : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 0) (proj 0) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 zBase
    have hu : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 1) (proj 1) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 zBase
    have hB : HasFDerivAt
        (fun x : Fin 7 → ℝ ↦ x (restartFourBIndex j))
        (proj (restartFourBIndex j)) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) (restartFourBIndex j) zBase
    have hphi₀ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 5) (proj 5) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 5 zBase
    have hphi₁ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 6) (proj 6) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 6 zBase
    have hq : DifferentiableAt ℝ
        (fun x : Fin 7 → ℝ ↦ qTwo (x 0) j) zBase := by
      change DifferentiableAt ℝ
        ((fun a ↦ qTwo a j) ∘ fun x : Fin 7 → ℝ ↦ x 0) zBase
      exact (hreg.qTwo j).comp zBase ha.differentiableAt
    have hquad : HasFDerivAt
        (fun x : Fin 7 → ℝ ↦ qTwo (x 0) j * x 1 ^ 2) 0 zBase :=
      hasFDerivAt_mul_sq_of_eq_zero hq hu (by
        simp [zBase, restartFourLeadingEquilibrium])
    have ht₀ := (hreg.tangent 0 j).hasFDerivAt.comp zBase ha
    have ht₁ := (hreg.tangent 1 j).hasFDerivAt.comp zBase ha
    have he₀ := (Real.hasDerivAt_exp (zBase 5)).hasFDerivAt.comp zBase hphi₀
    have he₁ := (Real.hasDerivAt_exp (zBase 6)).hasFDerivAt.comp zBase hphi₁
    have hext₀ := (he₀.mul ht₀).const_mul (d.amplitude q 0)
    have hext₁ := (he₁.mul ht₁).const_mul (d.amplitude q 1)
    have hcalc := (hB.add hquad).add (hext₀.add hext₁)
    have hfun :
        (fun x : Fin 7 → ℝ ↦
          x (restartFourBIndex j) + qTwo (x 0) j * x 1 ^ 2 +
            (d.amplitude q 0 * Real.exp (x 5) * d.tangent q (x 0) 0 j +
              d.amplitude q 1 * Real.exp (x 6) * d.tangent q (x 0) 1 j))
          =ᶠ[nhds zBase]
        (((fun x : Fin 7 → ℝ ↦ x (restartFourBIndex j)) +
            fun x ↦ qTwo (x 0) j * x 1 ^ 2) +
          ((fun y ↦ d.amplitude q 0 *
              ((Real.exp ∘ fun x : Fin 7 → ℝ ↦ x 5) *
                ((fun a ↦ d.tangent q a 0 j) ∘
                  fun x : Fin 7 → ℝ ↦ x 0)) y) +
            fun y ↦ d.amplitude q 1 *
              ((Real.exp ∘ fun x : Fin 7 → ℝ ↦ x 6) *
                ((fun a ↦ d.tangent q a 1 j) ∘
                  fun x : Fin 7 → ℝ ↦ x 0)) y)) := by
      filter_upwards [] with x
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      ring
    apply ((hcalc.congr_of_eventuallyEq hfun).congr_fderiv)
    ext v
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    fin_cases j <;>
      simp [zBase, proj, restartFourBIndex,
        restartFourLeadingEquilibrium, restartFourScalarJacobian,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Fin.sum_univ_two] <;>
      ring
  have hExternal (h : Fin 2) : HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        2 + restartFourEll d q (x 0) h * x 1 +
          restartFourDApply d q h ![x 2, x 3, x 4])
      ((proj (restartFourPhiIndex h)) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase := by
    have ha : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 0) (proj 0) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 zBase
    have hu : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 1) (proj 1) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 zBase
    have hB₀ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 2) (proj 2) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 2 zBase
    have hB₁ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 3) (proj 3) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 3 zBase
    have hB₂ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 4) (proj 4) zBase :=
      hasFDerivAt_apply (𝕜 := ℝ) 4 zBase
    have hell : DifferentiableAt ℝ
        (fun x : Fin 7 → ℝ ↦ restartFourEll d q (x 0) h) zBase := by
      change DifferentiableAt ℝ
        ((fun a ↦ restartFourEll d q a h) ∘
          fun x : Fin 7 → ℝ ↦ x 0) zBase
      exact (hreg.ell h).comp zBase ha.differentiableAt
    have hEllU := hell.hasFDerivAt.mul hu
    let xh := restartFourExternalRoot d q h
    let delta := (restartFourDelta d q).eval xh
    have hDcalc :=
      (((hB₂.mul_const xh).add hB₁).mul_const delta |>.add
        (hB₀.mul_const 2)).const_mul (-2 / restartFourC)
    have hDfun :
        (fun x : Fin 7 → ℝ ↦ restartFourDApply d q h ![x 2, x 3, x 4])
          =ᶠ[nhds zBase]
        (fun y ↦ (-2 / restartFourC) *
          ((((fun x : Fin 7 → ℝ ↦ x 4) *
                fun _ : Fin 7 → ℝ ↦ xh) +
              fun x : Fin 7 → ℝ ↦ x 3) y * delta +
            ((fun x : Fin 7 → ℝ ↦ x 2) *
              fun _ : Fin 7 → ℝ ↦ (2 : ℝ)) y)) := by
      filter_upwards [] with x
      simp [restartFourDApply, xh, delta]
      left
      ring
    have hD := hDcalc.congr_of_eventuallyEq hDfun
    have hcalc := (hEllU.const_add 2).add hD
    have hfun :
        (fun x : Fin 7 → ℝ ↦
          2 + restartFourEll d q (x 0) h * x 1 +
            restartFourDApply d q h ![x 2, x 3, x 4]) =ᶠ[nhds zBase]
        ((fun x : Fin 7 → ℝ ↦
            2 + restartFourEll d q (x 0) h * x 1) +
          fun x ↦ restartFourDApply d q h ![x 2, x 3, x 4]) := by
      filter_upwards [] with x
      simp only [Pi.add_apply]
    apply (hcalc.congr_of_eventuallyEq hfun).congr_fderiv
    ext v
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    fin_cases h <;>
      simp [zBase, proj, restartFourPhiIndex, xh, delta,
        restartFourLeadingEquilibrium, restartFourScalarJacobian,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦ restartFourKappa d q (x 0) * x 1)
      ((ContinuousLinearMap.proj 0 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      (restartFourLeadingEquilibrium d q)
    have hk : DifferentiableAt ℝ
        (fun x : Fin 7 → ℝ ↦ restartFourKappa d q (x 0))
        (restartFourLeadingEquilibrium d q) := by
      change DifferentiableAt ℝ
        (restartFourKappa d q ∘ fun x : Fin 7 → ℝ ↦ x 0)
        (restartFourLeadingEquilibrium d q)
      exact hreg.kappa.comp (restartFourLeadingEquilibrium d q)
        (differentiableAt_apply 0 (restartFourLeadingEquilibrium d q))
    have hu : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 1)
        (ContinuousLinearMap.proj 1 : (Fin 7 → ℝ) →L[ℝ] ℝ)
        (restartFourLeadingEquilibrium d q) :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 _
    have hmul := hk.hasFDerivAt.mul hu
    have hlin :
        (ContinuousLinearMap.proj 0 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
            ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap =
          restartFourKappa d q (restartFourLeadingEquilibrium d q 0) •
              (ContinuousLinearMap.proj 1 : (Fin 7 → ℝ) →L[ℝ] ℝ) +
            restartFourLeadingEquilibrium d q 1 •
              fderiv ℝ (fun x : Fin 7 → ℝ ↦
                restartFourKappa d q (x 0))
                (restartFourLeadingEquilibrium d q) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      simp [restartFourLeadingEquilibrium, restartFourScalarJacobian,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [hlin]
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [Pi.mul_apply, Pi.sub_apply] using hmul.isLittleOTVS
  · let z₀ := restartFourLeadingEquilibrium d q
    let p (j : Fin 7) : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj j
    have ha : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 0) (p 0) z₀ :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 z₀
    have hu : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 1) (p 1) z₀ :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 z₀
    have hphi₀ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 5) (p 5) z₀ :=
      hasFDerivAt_apply (𝕜 := ℝ) 5 z₀
    have hphi₁ : HasFDerivAt (fun x : Fin 7 → ℝ ↦ x 6) (p 6) z₀ :=
      hasFDerivAt_apply (𝕜 := ℝ) 6 z₀
    have hbeta : DifferentiableAt ℝ (fun x : Fin 7 → ℝ ↦ beta (x 0)) z₀ := by
      change DifferentiableAt ℝ (beta ∘ fun x : Fin 7 → ℝ ↦ x 0) z₀
      exact hreg.beta.comp z₀ ha.differentiableAt
    have hquad : HasFDerivAt
        (fun x : Fin 7 → ℝ ↦ beta (x 0) * x 1 ^ 2) 0 z₀ :=
      hasFDerivAt_mul_sq_of_eq_zero hbeta hu (by
        simp [z₀, restartFourLeadingEquilibrium])
    have hn₀ := (hreg.normal 0).hasFDerivAt.comp z₀ ha
    have hn₁ := (hreg.normal 1).hasFDerivAt.comp z₀ ha
    have he₀ := (Real.hasDerivAt_exp (z₀ 5)).hasFDerivAt.comp z₀ hphi₀
    have he₁ := (Real.hasDerivAt_exp (z₀ 6)).hasFDerivAt.comp z₀ hphi₁
    have ht₀ := (he₀.mul hn₀).const_mul (d.amplitude q 0)
    have ht₁ := (he₁.mul hn₁).const_mul (d.amplitude q 1)
    have hcalc := (hu.add hquad).add (ht₀.add ht₁)
    have hcalcD : HasFDerivAt
        (fun x : Fin 7 → ℝ ↦
          x 1 + beta (x 0) * x 1 ^ 2 +
            (d.amplitude q 0 * Real.exp (x 5) *
                restartFourNormalCoeff d q (x 0) 0 +
              d.amplitude q 1 * Real.exp (x 6) *
                restartFourNormalCoeff d q (x 0) 1))
        ((ContinuousLinearMap.proj 1 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
          ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
        z₀ := by
      have hfun :
          (fun x : Fin 7 → ℝ ↦
            x 1 + beta (x 0) * x 1 ^ 2 +
              (d.amplitude q 0 * Real.exp (x 5) *
                  restartFourNormalCoeff d q (x 0) 0 +
                d.amplitude q 1 * Real.exp (x 6) *
                  restartFourNormalCoeff d q (x 0) 1)) =ᶠ[nhds z₀]
            (((fun x : Fin 7 → ℝ ↦ x 1) +
                fun x ↦ beta (x 0) * x 1 ^ 2) +
              ((fun y ↦ d.amplitude q 0 *
                  ((Real.exp ∘ fun x : Fin 7 → ℝ ↦ x 5) *
                    ((fun a ↦ restartFourNormalCoeff d q a 0) ∘
                      fun x : Fin 7 → ℝ ↦ x 0)) y) +
                fun y ↦ d.amplitude q 1 *
                  ((Real.exp ∘ fun x : Fin 7 → ℝ ↦ x 6) *
                    ((fun a ↦ restartFourNormalCoeff d q a 1) ∘
                      fun x : Fin 7 → ℝ ↦ x 0)) y)) := by
        filter_upwards [] with x
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
        ring
      apply (hcalc.congr_of_eventuallyEq hfun).congr_fderiv
      ext v
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      simp [z₀, p, restartFourLeadingEquilibrium,
        restartFourScalarJacobian, restartFourPLinear,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Fin.sum_univ_two]
      ring
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        x 1 + beta (x 0) * x 1 ^ 2 +
          ∑ g : Fin 2, d.amplitude q g *
            Real.exp (![x 5, x 6] g) *
              restartFourNormalCoeff d q (x 0) g)
      ((ContinuousLinearMap.proj 1 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap) z₀
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      using hcalcD.isLittleOTVS
  · simp [restartFourLeadingField]
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        x 2 + qTwo (x 0) 0 * x 1 ^ 2 +
          (d.amplitude q 0 * Real.exp (x 5) * d.tangent q (x 0) 0 0 +
            d.amplitude q 1 * Real.exp (x 6) * d.tangent q (x 0) 1 0))
      ((ContinuousLinearMap.proj 2 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase
    apply HasFDerivAt.of_isLittleOTVS
    simpa [zBase, proj, restartFourBIndex]
      using (hTangent 0).isLittleOTVS
  · simp [restartFourLeadingField]
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        x 3 + qTwo (x 0) 1 * x 1 ^ 2 +
          (d.amplitude q 0 * Real.exp (x 5) * d.tangent q (x 0) 0 1 +
            d.amplitude q 1 * Real.exp (x 6) * d.tangent q (x 0) 1 1))
      ((ContinuousLinearMap.proj 3 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase
    apply HasFDerivAt.of_isLittleOTVS
    simpa [zBase, proj, restartFourBIndex]
      using (hTangent 1).isLittleOTVS
  · simp [restartFourLeadingField]
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        x 4 + qTwo (x 0) 2 * x 1 ^ 2 +
          (d.amplitude q 0 * Real.exp (x 5) * d.tangent q (x 0) 0 2 +
            d.amplitude q 1 * Real.exp (x 6) * d.tangent q (x 0) 1 2))
      ((ContinuousLinearMap.proj 4 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase
    apply HasFDerivAt.of_isLittleOTVS
    simpa [zBase, proj, restartFourBIndex]
      using (hTangent 2).isLittleOTVS
  · simp [restartFourLeadingField]
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        2 + restartFourEll d q (x 0) 0 * x 1 +
          restartFourDApply d q 0 ![x 2, x 3, x 4])
      ((ContinuousLinearMap.proj 5 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase
    apply HasFDerivAt.of_isLittleOTVS
    simpa [zBase, proj, restartFourPhiIndex]
      using (hExternal 0).isLittleOTVS
  · simp [restartFourLeadingField]
    change HasFDerivAt
      (fun x : Fin 7 → ℝ ↦
        2 + restartFourEll d q (x 0) 1 * x 1 +
          restartFourDApply d q 1 ![x 2, x 3, x 4])
      ((ContinuousLinearMap.proj 6 : (Fin 7 → ℝ) →L[ℝ] ℝ) ∘L
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap)
      zBase
    apply HasFDerivAt.of_isLittleOTVS
    simpa [zBase, proj, restartFourPhiIndex]
      using (hExternal 1).isLittleOTVS

end

end ProofProject
