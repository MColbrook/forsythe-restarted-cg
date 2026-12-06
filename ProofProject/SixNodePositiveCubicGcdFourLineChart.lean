module

public import ProofProject.SixNodePositiveCubicGcdAllocationActual
public import ProofProject.FourLineAllBranchSquareDivision

@[expose] public section


/-!
# Four-line coordinates at a positive cubic-gcd collision

The three signed Morse parameters have four factor-allocation lines,
modulo interchange of the two cubic factors.  The linear coordinates used
here send those four lines to the two coordinate axes in each of the faces
`a = 0` and `b = 0`, where `a = b-c-d`.  The two recovered-quadratic
coefficients are passive parameters.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- Two passive recovered-quadratic coefficients followed by the
four-line coordinates `(c,d,b)`. -/
abbrev SixNodeCubicGcdFourLineSource :=
  ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ)

/-- The linear four-line coordinates expressed as signed-root/`K`
coordinates.  Thus

`q₀=c+d`, `q₁=c-d`, `q₂=2b-c-d`.

The four lines are consequently `+++`, `+-+`, `+--`, and `++-`.
-/
def sixNodeCubicGcdFourLineToRootK
    (x : SixNodeCubicGcdFourLineSource) :
    SixNodeCubicGcdPositiveRootKSource :=
  (![x.1.1.2 + x.1.2,
      x.1.1.2 - x.1.2,
      2 * x.2 - x.1.1.2 - x.1.2], x.1.1.1)

/-- The four-line coordinates are an invertible linear reparameterization
of the signed-root/`K` coordinates.  The inverse reads

`c=(q₀+q₁)/2`, `d=(q₀-q₁)/2`, and `b=(q₂+q₀)/2`.

This packages the local-chart step needed to transport the four-line
ordinary-square result back to the positive probability tangent chart. -/
noncomputable def sixNodeCubicGcdFourLineRootKLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeCubicGcdPositiveRootKSource :=
  ({
    toFun := sixNodeCubicGcdFourLineToRootK
    invFun := fun p ↦
      (((p.2, (p.1 0 + p.1 1) / 2),
          (p.1 0 - p.1 1) / 2),
        (p.1 2 + p.1 0) / 2)
    left_inv := by
      intro x
      ext <;> simp [sixNodeCubicGcdFourLineToRootK] <;> ring
    right_inv := by
      intro p
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeCubicGcdFourLineToRootK] <;> ring
      · rfl
    map_add' := by
      intro x y
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeCubicGcdFourLineToRootK] <;> ring
      · rfl
    map_smul' := by
      intro c x
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeCubicGcdFourLineToRootK] <;> ring
      · rfl
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      SixNodeCubicGcdPositiveRootKSource).toContinuousLinearEquiv

@[simp]
theorem sixNodeCubicGcdFourLineRootKLinearEquiv_apply
    (x : SixNodeCubicGcdFourLineSource) :
    sixNodeCubicGcdFourLineRootKLinearEquiv x =
      sixNodeCubicGcdFourLineToRootK x := rfl

theorem hasFDerivAt_sixNodeCubicGcdFourLineToRootK :
    HasFDerivAt sixNodeCubicGcdFourLineToRootK
      (sixNodeCubicGcdFourLineRootKLinearEquiv :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeCubicGcdPositiveRootKSource) 0 := by
  exact sixNodeCubicGcdFourLineRootKLinearEquiv.hasFDerivAt

@[simp]
theorem sixNodeCubicGcdFourLineToRootK_zero :
    sixNodeCubicGcdFourLineToRootK 0 = 0 := by
  ext i <;> fin_cases i <;>
    simp [sixNodeCubicGcdFourLineToRootK]

theorem contDiff_sixNodeCubicGcdFourLineToRootK
    (n : WithTop ℕ∞) :
    ContDiff ℝ n sixNodeCubicGcdFourLineToRootK := by
  have hq : ContDiff ℝ n (fun x : SixNodeCubicGcdFourLineSource ↦
      ![x.1.1.2 + x.1.2,
        x.1.1.2 - x.1.2,
        2 * x.2 - x.1.1.2 - x.1.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hk : ContDiff ℝ n
      (fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1) := by
    fun_prop
  exact hq.prodMk hk

/-- The complementary cubic obtained by choosing the opposite signed
Morse branch in each tied pair. -/
def SixNodeCubicGcdSplitRootData.oppositeCubic
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) : Polynomial ℝ :=
  d.positiveCubic (-q)

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The first jet of the positive probability-tangent chart in the
four-line coordinates. -/
noncomputable def positiveFourLineProbabilityTangentLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeProbabilityTangent := by
  let L : SixNodeCubicGcdFourLineSource →L[ℝ]
      SixNodeProbabilityTangent :=
    (d.positiveRootKProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed :
      SixNodeCubicGcdPositiveRootKSource →L[ℝ]
        SixNodeProbabilityTangent).comp
      (sixNodeCubicGcdFourLineRootKLinearEquiv :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeCubicGcdPositiveRootKSource)
  have hinj : Function.Injective L :=
    (d.positiveRootKProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed).injective.comp
      sixNodeCubicGcdFourLineRootKLinearEquiv.injective
  have hsurj : Function.Surjective L :=
    (d.positiveRootKProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed).surjective.comp
      sixNodeCubicGcdFourLineRootKLinearEquiv.surjective
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem positiveFourLineProbabilityTangentLinearEquiv_coe
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    (d.positiveFourLineProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed :
      SixNodeCubicGcdFourLineSource →L[ℝ]
        SixNodeProbabilityTangent) =
      (d.positiveRootKProbabilityTangentLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hbasePos hbaseSum hbaseFixed :
        SixNodeCubicGcdPositiveRootKSource →L[ℝ]
          SixNodeProbabilityTangent).comp
        (sixNodeCubicGcdFourLineRootKLinearEquiv :
          SixNodeCubicGcdFourLineSource →L[ℝ]
            SixNodeCubicGcdPositiveRootKSource) := by
  rfl

/-- The composite four-line probability-tangent chart has the displayed
invertible derivative at the tied collision. -/
theorem hasFDerivAt_positiveFourLineProbabilityTangentChart_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (fun x : SixNodeCubicGcdFourLineSource ↦
        d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK x))
      (d.positiveFourLineProbabilityTangentLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hbasePos hbaseSum hbaseFixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeProbabilityTangent) 0 := by
  have houter :=
    d.hasFDerivAt_positiveRootKProbabilityTangentChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed
  have houter' : HasFDerivAt
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveRootKProbabilityTangentLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hbasePos hbaseSum hbaseFixed :
        SixNodeCubicGcdPositiveRootKSource →L[ℝ]
          SixNodeProbabilityTangent)
      (sixNodeCubicGcdFourLineToRootK 0) := by
    simpa only [sixNodeCubicGcdFourLineToRootK_zero] using houter
  have hcomp := houter'.comp
    (f := sixNodeCubicGcdFourLineToRootK) 0
    hasFDerivAt_sixNodeCubicGcdFourLineToRootK
  rw [d.positiveFourLineProbabilityTangentLinearEquiv_coe
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hbasePos hbaseSum hbaseFixed]
  simpa only [Function.comp_def] using hcomp

theorem oppositeCubic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) :
    (d.oppositeCubic q).IsMonicOfDegree 3 :=
  d.positiveCubic_isMonicOfDegree (-q)

@[simp]
theorem oppositeCubic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.oppositeCubic 0 = d.positiveCubic 0 := by
  simp [oppositeCubic]

private theorem positiveCubic_mul_oppositeCubic_ac
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (t : ℝ) :
    d.positiveCubic ![t, t, t] *
        d.oppositeCubic ![t, t, t] =
      ∏ i : Fin 6, (X - C (d.root t i)) := by
  obtain ⟨h₀, h₁, h₂⟩ := d.tied_oppositeBranches t
  simp [positiveCubic, oppositeCubic, h₀, h₁, h₂,
    Fin.prod_univ_succ]
  ring

private theorem positiveCubic_mul_oppositeCubic_ad
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (t : ℝ) :
    d.positiveCubic ![t, -t, t] *
        d.oppositeCubic ![t, -t, t] =
      ∏ i : Fin 6, (X - C (d.root t i)) := by
  obtain ⟨h₀, h₁, h₂⟩ := d.tied_oppositeBranches t
  simp [positiveCubic, oppositeCubic, h₀, h₁, h₂,
    Fin.prod_univ_succ]
  ring

private theorem positiveCubic_mul_oppositeCubic_bd
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (t : ℝ) :
    d.positiveCubic ![t, -t, -t] *
        d.oppositeCubic ![t, -t, -t] =
      ∏ i : Fin 6, (X - C (d.root t i)) := by
  obtain ⟨h₀, h₁, h₂⟩ := d.tied_oppositeBranches t
  simp [positiveCubic, oppositeCubic, h₀, h₁, h₂,
    Fin.prod_univ_succ]
  ring

private theorem positiveCubic_mul_oppositeCubic_bc
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (t : ℝ) :
    d.positiveCubic ![t, t, -t] *
        d.oppositeCubic ![t, t, -t] =
      ∏ i : Fin 6, (X - C (d.root t i)) := by
  obtain ⟨h₀, h₁, h₂⟩ := d.tied_oppositeBranches t
  simp [positiveCubic, oppositeCubic, h₀, h₁, h₂,
    Fin.prod_univ_succ]
  ring

/-- Fixed-product identity on the `a=0,d=0` allocation line. -/
theorem eventually_fourLineAC_fixedProduct
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      let x : SixNodeCubicGcdFourLineSource :=
        (((kt.1, kt.2), 0), kt.2)
      d.positiveCubic (sixNodeCubicGcdFourLineToRootK x).1 *
          d.oppositeCubic (sixNodeCubicGcdFourLineToRootK x).1 =
        D + C (C₀ - kt.2 ^ 2) := by
  have ht : Tendsto (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually d.eventually_fixedProduct] with kt hprod
  have hq :
      (sixNodeCubicGcdFourLineToRootK
        (((kt.1, kt.2), 0), kt.2)).1 = ![kt.2, kt.2, kt.2] := by
    funext i
    fin_cases i <;> simp [sixNodeCubicGcdFourLineToRootK] <;> ring
  dsimp only
  rw [hq, positiveCubic_mul_oppositeCubic_ac, ← hprod]

/-- Fixed-product identity on the `a=0,c=0` allocation line. -/
theorem eventually_fourLineAD_fixedProduct
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      let x : SixNodeCubicGcdFourLineSource :=
        (((kt.1, 0), kt.2), kt.2)
      d.positiveCubic (sixNodeCubicGcdFourLineToRootK x).1 *
          d.oppositeCubic (sixNodeCubicGcdFourLineToRootK x).1 =
        D + C (C₀ - kt.2 ^ 2) := by
  have ht : Tendsto (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually d.eventually_fixedProduct] with kt hprod
  have hq :
      (sixNodeCubicGcdFourLineToRootK
        (((kt.1, 0), kt.2), kt.2)).1 = ![kt.2, -kt.2, kt.2] := by
    funext i
    fin_cases i <;> simp [sixNodeCubicGcdFourLineToRootK] <;> ring
  dsimp only
  rw [hq, positiveCubic_mul_oppositeCubic_ad, ← hprod]

/-- Fixed-product identity on the `b=0,c=0` allocation line. -/
theorem eventually_fourLineBD_fixedProduct
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      let x : SixNodeCubicGcdFourLineSource :=
        (((kt.1, 0), kt.2), 0)
      d.positiveCubic (sixNodeCubicGcdFourLineToRootK x).1 *
          d.oppositeCubic (sixNodeCubicGcdFourLineToRootK x).1 =
        D + C (C₀ - kt.2 ^ 2) := by
  have ht : Tendsto (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually d.eventually_fixedProduct] with kt hprod
  have hq :
      (sixNodeCubicGcdFourLineToRootK
        (((kt.1, 0), kt.2), 0)).1 = ![kt.2, -kt.2, -kt.2] := by
    funext i
    fin_cases i <;> simp [sixNodeCubicGcdFourLineToRootK] <;> ring
  dsimp only
  rw [hq, positiveCubic_mul_oppositeCubic_bd, ← hprod]

/-- Fixed-product identity on the `b=0,d=0` allocation line. -/
theorem eventually_fourLineBC_fixedProduct
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      let x : SixNodeCubicGcdFourLineSource :=
        (((kt.1, kt.2), 0), 0)
      d.positiveCubic (sixNodeCubicGcdFourLineToRootK x).1 *
          d.oppositeCubic (sixNodeCubicGcdFourLineToRootK x).1 =
        D + C (C₀ - kt.2 ^ 2) := by
  have ht : Tendsto (fun kt : (Fin 2 → ℝ) × ℝ ↦ kt.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  filter_upwards [ht.eventually d.eventually_fixedProduct] with kt hprod
  have hq :
      (sixNodeCubicGcdFourLineToRootK
        (((kt.1, kt.2), 0), 0)).1 = ![kt.2, kt.2, -kt.2] := by
    funext i
    fin_cases i <;> simp [sixNodeCubicGcdFourLineToRootK] <;> ring
  dsimp only
  rw [hq, positiveCubic_mul_oppositeCubic_bc, ← hprod]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
