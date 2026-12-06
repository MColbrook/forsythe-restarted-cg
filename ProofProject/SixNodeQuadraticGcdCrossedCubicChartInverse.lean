module

public import ProofProject.SixNodeQuadraticGcdCrossedCubicChart
public import ProofProject.SixNodeQuadraticGcdAllocationTangents

@[expose] public section


/-!
# Invertibility of the crossed cubic coefficient chart

The two crossing axes are the same and mixed
allocation curves. Translation of the remaining simple root supplies the
third direction. Evaluation at that simple root separates the third
direction, after which transversality of the two allocation tangents gives
invertibility.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The actual derivative chosen in the crossed coefficient chart. -/
theorem hasFDerivAt_crossedIncomingCoefficients
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    HasFDerivAt d.crossedIncomingCoefficients
      d.crossedIncomingCoefficientsFDeriv 0 :=
  d.crossedIncomingCoefficients_contDiffAt.differentiableAt
    (by norm_num) |>.hasFDerivAt

/-- The pure simple-root translation has derivative the negative common
quadratic factor. -/
theorem hasDerivAt_crossedIncomingCoefficients_simple_axis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    HasDerivAt
      (fun z : ℝ ↦ d.crossedIncomingCoefficients ((0, 0), z))
      (fun j : Fin 3 ↦ (-((X - C r₀) * (X - C r₁))).coeff (j : ℕ)) 0 := by
  rw [hasDerivAt_pi]
  intro j
  have h₀ :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ r₀) 0).differentiableAt.hasDerivAt
  have h₁ :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ r₁) 0).differentiableAt.hasDerivAt
  have h₂ :=
    (analyticAt_const.add analyticAt_id :
      AnalyticAt ℝ (fun z : ℝ ↦ a + z) 0).differentiableAt.hasDerivAt
  fin_cases j
  · have hraw := ((h₀.mul h₁).mul h₂).neg
    convert hraw using 1
    · funext z
      simp [crossedIncomingCoefficients, crossedIncomingCubic,
        d.root_zero]
      ring
    · simp [twoLinearFactorProduct_coeff_zero]
  · have hraw := ((h₀.mul h₁).add (h₀.mul h₂)).add
      (h₁.mul h₂)
    convert hraw using 1
    · funext z
      simp [crossedIncomingCoefficients, crossedIncomingCubic,
        d.root_zero, ← map_add]
    · simp [twoLinearFactorProduct_coeff_one]
  · have hraw := ((h₀.add h₁).add h₂).neg
    convert hraw using 1
    · funext z
      simp [crossedIncomingCoefficients, crossedIncomingCubic,
        d.root_zero, ← map_add]
    · simp [twoLinearFactorProduct_coeff_two]

/-- The crossed coefficient differential on the same-allocation basis
vector. -/
theorem crossedIncomingCoefficientsFDeriv_same_basis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedIncomingCoefficientsFDeriv (((1, 0), 0)) =
      fun j : Fin 3 ↦ (-d.sameIncomingTangent).coeff (j : ℕ) := by
  have hline : HasDerivAt
      ((fun q : ℝ ↦ ((q, 0), 0)) :
        ℝ → SixNodeQuadraticGcdCrossedCubicParameter)
      ((1, 0), 0) 0 := by
    exact ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).prodMk
      (hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ)))).prodMk
        (hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ)))
  have hcomp : HasDerivAt
      (d.crossedIncomingCoefficients ∘
        ((fun q : ℝ ↦ ((q, 0), 0)) :
          ℝ → SixNodeQuadraticGcdCrossedCubicParameter))
      (d.crossedIncomingCoefficientsFDeriv ((1, 0), 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      d.hasFDerivAt_crossedIncomingCoefficients hline rfl
  have haxis : HasDerivAt
      (fun q : ℝ ↦ d.crossedIncomingCoefficients ((q, 0), 0))
      (fun j : Fin 3 ↦ (-d.sameIncomingTangent).coeff (j : ℕ)) 0 := by
    convert d.hasDerivAt_sameLeft_coefficients using 1
    · funext q j
      change (d.crossedIncomingCubic ((q, 0), 0)).coeff (j : ℕ) = _
      rw [d.crossedIncomingCubic_same_axis]
  change HasDerivAt
    (fun q : ℝ ↦ d.crossedIncomingCoefficients ((q, 0), 0))
    (d.crossedIncomingCoefficientsFDeriv ((1, 0), 0)) 0 at hcomp
  exact hcomp.deriv.symm.trans haxis.deriv

/-- The crossed coefficient differential on the mixed-allocation basis
vector. -/
theorem crossedIncomingCoefficientsFDeriv_mixed_basis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedIncomingCoefficientsFDeriv (((0, 1), 0)) =
      fun j : Fin 3 ↦ (-d.mixedIncomingTangent).coeff (j : ℕ) := by
  have hline : HasDerivAt
      ((fun q : ℝ ↦ ((0, q), 0)) :
        ℝ → SixNodeQuadraticGcdCrossedCubicParameter)
      ((0, 1), 0) 0 := by
    exact ((hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))).prodMk
        (hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ)))
  have hcomp : HasDerivAt
      (d.crossedIncomingCoefficients ∘
        ((fun q : ℝ ↦ ((0, q), 0)) :
          ℝ → SixNodeQuadraticGcdCrossedCubicParameter))
      (d.crossedIncomingCoefficientsFDeriv ((0, 1), 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      d.hasFDerivAt_crossedIncomingCoefficients hline rfl
  have haxis : HasDerivAt
      (fun q : ℝ ↦ d.crossedIncomingCoefficients ((0, q), 0))
      (fun j : Fin 3 ↦ (-d.mixedIncomingTangent).coeff (j : ℕ)) 0 := by
    convert d.hasDerivAt_mixedLeft_coefficients using 1
    · funext q j
      change (d.crossedIncomingCubic ((0, q), 0)).coeff (j : ℕ) = _
      rw [d.crossedIncomingCubic_mixed_axis]
  change HasDerivAt
    (fun q : ℝ ↦ d.crossedIncomingCoefficients ((0, q), 0))
    (d.crossedIncomingCoefficientsFDeriv ((0, 1), 0)) 0 at hcomp
  exact hcomp.deriv.symm.trans haxis.deriv

/-- The crossed coefficient differential on the simple-root translation
basis vector. -/
theorem crossedIncomingCoefficientsFDeriv_simple_basis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedIncomingCoefficientsFDeriv (((0, 0), 1)) =
      fun j : Fin 3 ↦ (-((X - C r₀) * (X - C r₁))).coeff (j : ℕ) := by
  have hline : HasDerivAt
      ((fun z : ℝ ↦ ((0, 0), z)) :
        ℝ → SixNodeQuadraticGcdCrossedCubicParameter)
      ((0, 0), 1) 0 := by
    exact ((hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      (hasDerivAt_const (𝕜 := ℝ) (x := (0 : ℝ)) (c := (0 : ℝ)))).prodMk
        (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
  have hcomp : HasDerivAt
      (d.crossedIncomingCoefficients ∘
        ((fun z : ℝ ↦ ((0, 0), z)) :
          ℝ → SixNodeQuadraticGcdCrossedCubicParameter))
      (d.crossedIncomingCoefficientsFDeriv ((0, 0), 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      d.hasFDerivAt_crossedIncomingCoefficients hline rfl
  change HasDerivAt
    (fun z : ℝ ↦ d.crossedIncomingCoefficients ((0, 0), z))
    (d.crossedIncomingCoefficientsFDeriv ((0, 0), 1)) 0 at hcomp
  exact hcomp.deriv.symm.trans
    d.hasDerivAt_crossedIncomingCoefficients_simple_axis.deriv

/-- The crossed coefficient differential is injective.  The simple-root
translation is detected by evaluation at `a`; after it vanishes, the same
and mixed allocation tangents are separated by their tied-root values. -/
theorem crossedIncomingCoefficientsFDeriv_injective
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    Function.Injective d.crossedIncomingCoefficientsFDeriv := by
  let L := d.crossedIncomingCoefficientsFDeriv
  let eU : SixNodeQuadraticGcdCrossedCubicParameter := ((1, 0), 0)
  let eV : SixNodeQuadraticGcdCrossedCubicParameter := ((0, 1), 0)
  let eZ : SixNodeQuadraticGcdCrossedCubicParameter := ((0, 0), 1)
  have hker (p : SixNodeQuadraticGcdCrossedCubicParameter)
      (hp : L p = 0) : p = 0 := by
    have hpdecomp :
        p = p.1.1 • eU + p.1.2 • eV + p.2 • eZ := by
      rcases p with ⟨⟨u, v⟩, z⟩
      ext <;> simp [eU, eV, eZ]
    have hvector :
        p.1.1 • (fun j : Fin 3 ↦ (-d.sameIncomingTangent).coeff (j : ℕ)) +
          p.1.2 • (fun j : Fin 3 ↦ (-d.mixedIncomingTangent).coeff (j : ℕ)) +
            p.2 • (fun j : Fin 3 ↦
              (-((X - C r₀) * (X - C r₁))).coeff (j : ℕ)) = 0 := by
      calc
        _ = L (p.1.1 • eU + p.1.2 • eV + p.2 • eZ) := by
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          simp only [L, eU, eV, eZ,
            d.crossedIncomingCoefficientsFDeriv_same_basis,
            d.crossedIncomingCoefficientsFDeriv_mixed_basis,
            d.crossedIncomingCoefficientsFDeriv_simple_basis]
        _ = L p := by rw [← hpdecomp]
        _ = 0 := hp
    let T : Polynomial ℝ :=
      C p.1.1 * d.sameIncomingTangent +
        C p.1.2 * d.mixedIncomingTangent +
          C p.2 * ((X - C r₀) * (X - C r₁))
    have hcoeff (j : Fin 3) : T.coeff (j : ℕ) = 0 := by
      have hj := congrFun hvector j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Polynomial.coeff_neg, smul_eq_mul] at hj
      dsimp only [T]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      linarith
    have hsame : (C p.1.1 * d.sameIncomingTangent).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        d.sameIncomingTangent_natDegree_le_two
    have hmixed : (C p.1.2 * d.mixedIncomingTangent).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        d.mixedIncomingTangent_natDegree_le_two
    have hquadratic :
        (C p.2 * ((X - C r₀) * (X - C r₁))).natDegree ≤ 2 := by
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((isMonicOfDegree_X_sub_one r₀).mul
          (isMonicOfDegree_X_sub_one r₁)).natDegree_eq.le
    have hTdegree : T.natDegree ≤ 2 := by
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le hsame hmixed))
          hquadratic)
    have hTzero : T = 0 := by
      have h₀ : T.coeff 0 = 0 := by simpa using hcoeff (0 : Fin 3)
      have h₁ : T.coeff 1 = 0 := by simpa using hcoeff (1 : Fin 3)
      have h₂ : T.coeff 2 = 0 := by simpa using hcoeff (2 : Fin 3)
      rw [polynomial_eq_coeff_two_one_zero_of_natDegree_le_two hTdegree,
        h₂, h₁, h₀]
      simp
    have heval := congrArg (fun R : Polynomial ℝ ↦ R.eval a) hTzero
    have hzprod : p.2 * ((a - r₀) * (a - r₁)) = 0 := by
      simpa [T, sameIncomingTangent, mixedIncomingTangent] using heval
    have hfactor : (a - r₀) * (a - r₁) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hr₀a.symm)
        (sub_ne_zero.mpr hr₁a.symm)
    have hz : p.2 = 0 :=
      (mul_eq_zero.mp hzprod).resolve_right hfactor
    have huvpoly :
        C p.1.1 * d.sameIncomingTangent +
          C p.1.2 * d.mixedIncomingTangent = 0 := by
      simpa [T, hz] using hTzero
    have huv := d.allocationTangents_linearCombination_eq_zero
      hr₀r₁ hr₀a hr₁a huvpoly
    rcases p with ⟨⟨u, v⟩, z⟩
    simp only [Prod.fst, Prod.snd] at huv hz ⊢
    simp [huv.1, huv.2, hz]
  intro p q hpq
  have hzero : L (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  exact sub_eq_zero.mp (hker (p - q) hzero)

/-- The crossed coefficient differential as a continuous linear
equivalence. -/
noncomputable def crossedIncomingCoefficientsLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    SixNodeQuadraticGcdCrossedCubicParameter ≃L[ℝ] (Fin 3 → ℝ) := by
  let L := d.crossedIncomingCoefficientsFDeriv
  have hinj : Function.Injective L :=
    d.crossedIncomingCoefficientsFDeriv_injective hr₀r₁ hr₀a hr₁a
  have hdim : Module.finrank ℝ SixNodeQuadraticGcdCrossedCubicParameter =
      Module.finrank ℝ (Fin 3 → ℝ) := by
    simp [SixNodeQuadraticGcdCrossedCubicParameter]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem crossedIncomingCoefficientsLinearEquiv_coe
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    (d.crossedIncomingCoefficientsLinearEquiv hr₀r₁ hr₀a hr₁a :
      SixNodeQuadraticGcdCrossedCubicParameter →L[ℝ] (Fin 3 → ℝ)) =
        d.crossedIncomingCoefficientsFDeriv := by
  rfl

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
