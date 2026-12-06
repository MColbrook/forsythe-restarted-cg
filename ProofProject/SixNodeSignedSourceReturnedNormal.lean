module

public import ProofProject.SixNodeSignedSourceActualColonAdapter
public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter
public import ProofProject.SixNodeBoundarySingleNormalFixedReturn
public import ProofProject.FiveNodeCompletionTransverseUnforced

@[expose] public section


/-!
# Collision-safe returned moving normals in the raw signed source

The two functions below are the phase-two normals of the boundary estimates,
evaluated on the polynomial signed-endpoint weight chart. Their definitions
do not use a factor-chart inverse and therefore remain meaningful at a
proper common-factor collision.

This file first records the formal part of the returned-germ construction:
smoothness, signed reflection symmetry, the zero-section value, and the
endpoint-safe first jet of `returned - current`. The last first-jet theorem
is the collision-safe ambient form of the boundary estimates; promotion from the ambient
square jet to the square of the two moving-normal generators is the separate
local-ring/colon step.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- A separated monic quadratic is the product of its labelled
quadratic-formula roots.  Kept private here to avoid importing the
coprime moving-normal chart merely for this elementary identity. -/
private theorem monicQuadratic_eq_factored_labelled_roots
    {K : Polynomial ℝ} (hK : K.IsMonicOfDegree 2)
    (horder :
      sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i) <
        sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i)) :
    K =
      (Polynomial.X - Polynomial.C
        (sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) *
      (Polynomial.X - Polynomial.C
        (sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) := by
  let k : Fin 2 → ℝ := fun i ↦ K.coeff i
  let rho := sixNodeLowerRootOfCoefficients k
  let sigma := sixNodeUpperRootOfCoefficients k
  have hsqrtPos : 0 < Real.sqrt (sixNodeQuadraticDiscriminant k) := by
    rw [← sixNodeUpperRoot_sub_lowerRoot]
    exact sub_pos.mpr horder
  have hdisc : 0 ≤ sixNodeQuadraticDiscriminant k :=
    (Real.sqrt_pos.1 hsqrtPos).le
  have hrho : K.eval rho = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeLowerRootOfCoefficients_equation hdisc
  have hsigma : K.eval sigma = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeUpperRootOfCoefficients_equation hdisc
  simpa [k, rho, sigma] using
    (monicQuadratic_eq_of_returnedRootPair hK
      ⟨hrho, hsigma, ne_of_lt horder⟩)

/-- The actual returned affine normal evaluated at its returned lower
labelled root, pulled back to the raw signed endpoint chart. -/
def sixNodeSignedEndpointReturnedLowerMovingNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeActualWeightMovingLowerRootNormalReturn lam
    (sixNodeSignedEndpointWeight base gamma beta pivot p)

/-- The reflected returned upper moving-root normal. -/
def sixNodeSignedEndpointReturnedUpperMovingNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  sixNodeActualWeightMovingUpperRootNormalReturn lam
    (sixNodeSignedEndpointWeight base gamma beta pivot p)

/-- The returned lower moving normal is smooth at every regular separated
two-face fixed base, including common-factor collisions. -/
theorem contDiffAt_sixNodeSignedEndpointReturnedLowerMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  let rho := sixNodeSignedEndpointReturnedLowerRoot
    lam base gamma beta pivot
  let UC := fun p ↦ sixNodeExplicitFactorNormalCoefficients lam (R p)
  have hR : ContDiffAt ℝ ⊤ R origin :=
    contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturn : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hUC (j : Fin 2) : ContDiffAt ℝ ⊤ (fun p ↦ UC p j) origin := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      simpa [hreturn] using houter
    simpa [UC, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp origin hR
  have hrho : ContDiffAt ℝ ⊤ rho origin :=
    contDiffAt_sixNodeSignedEndpointReturnedLowerRoot
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  change ContDiffAt ℝ ⊤ (fun p ↦ UC p 1 * rho p + UC p 0) origin
  exact ((hUC 1).mul hrho).add (hUC 0)

/-- Reflected smoothness of the returned upper moving normal. -/
theorem contDiffAt_sixNodeSignedEndpointReturnedUpperMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  let sigma := sixNodeSignedEndpointReturnedUpperRoot
    lam base gamma beta pivot
  let UC := fun p ↦ sixNodeExplicitFactorNormalCoefficients lam (R p)
  have hR : ContDiffAt ℝ ⊤ R origin :=
    contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturn : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hUC (j : Fin 2) : ContDiffAt ℝ ⊤ (fun p ↦ UC p j) origin := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      simpa [hreturn] using houter
    simpa [UC, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp origin hR
  have hsigma : ContDiffAt ℝ ⊤ sigma origin :=
    contDiffAt_sixNodeSignedEndpointReturnedUpperRoot
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  change ContDiffAt ℝ ⊤ (fun p ↦ UC p 1 * sigma p + UC p 0) origin
  exact ((hUC 1).mul hsigma).add (hUC 0)

/-! ## Analytic returned germs -/

/-- The returned lower moving normal is real analytic at every
regular separated two-face fixed base, including a proper common-factor
collision. -/
theorem analyticAt_sixNodeSignedEndpointReturnedLowerMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  let rho := sixNodeSignedEndpointReturnedLowerRoot
    lam base gamma beta pivot
  let UC := fun p ↦ sixNodeExplicitFactorNormalCoefficients lam (R p)
  have hR : AnalyticAt ℝ R origin :=
    analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturn : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hUC (j : Fin 2) : AnalyticAt ℝ (fun p ↦ UC p j) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      simpa [hreturn] using houter
    simpa [UC, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp hR
  have hrho : AnalyticAt ℝ rho origin :=
    analyticAt_sixNodeSignedEndpointReturnedLowerRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  change AnalyticAt ℝ (fun p ↦ UC p 1 * rho p + UC p 0) origin
  exact ((hUC 1).mul hrho).add (hUC 0)

/-- Reflected analytic regularity of the returned upper moving normal. -/
theorem analyticAt_sixNodeSignedEndpointReturnedUpperMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  let sigma := sixNodeSignedEndpointReturnedUpperRoot
    lam base gamma beta pivot
  let UC := fun p ↦ sixNodeExplicitFactorNormalCoefficients lam (R p)
  have hR : AnalyticAt ℝ R origin :=
    analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturn : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hUC (j : Fin 2) : AnalyticAt ℝ (fun p ↦ UC p j) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      simpa [hreturn] using houter
    simpa [UC, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp hR
  have hsigma : AnalyticAt ℝ sigma origin :=
    analyticAt_sixNodeSignedEndpointReturnedUpperRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  change AnalyticAt ℝ (fun p ↦ UC p 1 * sigma p + UC p 0) origin
  exact ((hUC 1).mul hsigma).add (hUC 0)

/-- Both returned-minus-current germs are analytic after reordering
the polynomial signed source into the raw chart. This is the exact ambient
analytic datum to which the intrinsic square-ideal promotion applies. -/
theorem
    analyticAt_sixNodeSignedEndpointParameterizedReturnedMovingNormalIncrements
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
        ((fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
          sixNodeSignedEndpointReturnedLowerMovingNormal
              lam base gamma beta pivot (p.2, p.1)) -
          (fun p ↦ sixNodeSignedEndpointCurrentLowerMovingNormal
              lam base gamma beta pivot (p.2, p.1))) 0 ∧
      AnalyticAt ℝ
        ((fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
          sixNodeSignedEndpointReturnedUpperMovingNormal
              lam base gamma beta pivot (p.2, p.1)) -
          (fun p ↦ sixNodeSignedEndpointCurrentUpperMovingNormal
              lam base gamma beta pivot (p.2, p.1))) 0 := by
  let raw : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta := fun p ↦ (p.2, p.1)
  have hraw : AnalyticAt ℝ raw 0 := by
    dsimp only [raw]
    exact analyticAt_snd.prod analyticAt_fst
  have hraw0 : raw 0 = sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hlowerReturned :=
    analyticAt_sixNodeSignedEndpointReturnedLowerMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hlowerCurrent :=
    analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hupperReturned :=
    analyticAt_sixNodeSignedEndpointReturnedUpperMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hupperCurrent :=
    analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hlowerReturned' : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot) (raw 0) := by
    rw [hraw0]
    exact hlowerReturned
  have hlowerCurrent' : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot) (raw 0) := by
    rw [hraw0]
    exact hlowerCurrent
  have hupperReturned' : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot) (raw 0) := by
    rw [hraw0]
    exact hupperReturned
  have hupperCurrent' : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot) (raw 0) := by
    rw [hraw0]
    exact hupperCurrent
  constructor
  · simpa only [raw, Function.comp_def] using
      (hlowerReturned'.comp hraw).sub (hlowerCurrent'.comp hraw)
  · simpa only [raw, Function.comp_def] using
      (hupperReturned'.comp hraw).sub (hupperCurrent'.comp hraw)

/-- Both returned moving normals are invariant under lower signed reflection. -/
theorem sixNodeSignedEndpointReturnedMovingNormals_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot (v, (-x, y)) =
      sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot (v, (x, y)) ∧
    sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot (v, (-x, y)) =
      sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot (v, (x, y)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointReturnedLowerMovingNormal,
      sixNodeSignedEndpointReturnedUpperMovingNormal] <;>
    rw [sixNodeSignedEndpointWeight_neg_lower]

/-- Both returned moving normals are invariant under upper signed reflection. -/
theorem sixNodeSignedEndpointReturnedMovingNormals_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot (v, (x, -y)) =
      sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot (v, (x, y)) ∧
    sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot (v, (x, -y)) =
      sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot (v, (x, y)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointReturnedLowerMovingNormal,
      sixNodeSignedEndpointReturnedUpperMovingNormal] <;>
    rw [sixNodeSignedEndpointWeight_neg_upper]

/-- The two returned moving normals vanish at the fixed two-face origin. -/
theorem sixNodeSignedEndpointReturnedMovingNormals_origin_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    sixNodeSignedEndpointReturnedLowerMovingNormal
          lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 ∧
      sixNodeSignedEndpointReturnedUpperMovingNormal
          lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 := by
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hU : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair hfixed hK
  constructor <;>
    simp [sixNodeSignedEndpointReturnedLowerMovingNormal,
      sixNodeSignedEndpointReturnedUpperMovingNormal,
      sixNodeActualWeightMovingLowerRootNormalReturn,
      sixNodeActualWeightMovingUpperRootNormalReturn,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hreturn, hU]

/-! ## Collision-safe ambient first jet -/

/-- Elementary calculus behind the moving-root form of the ambient first
jet.  The returned coefficient drift has zero complete first derivative;
the remaining root-motion term is a product of two functions vanishing at
the base. -/
private theorem fderiv_affineMovingNormalDrift_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g u : E → Fin 2 → ℝ} {rPlus dr : E → ℝ}
    (hg : DifferentiableAt ℝ g x) (hfg : fderiv ℝ g x = 0)
    (hu : DifferentiableAt ℝ u x)
    (hrPlus : DifferentiableAt ℝ rPlus x)
    (hdr : DifferentiableAt ℝ dr x)
    (hg0 : g x = 0) (hu0 : u x = 0) (hdr0 : dr x = 0) :
    fderiv ℝ (fun p ↦
      g p 1 * rPlus p + g p 0 + u p 1 * dr p) x = 0 := by
  have hgCoord (j : Fin 2) :
      HasFDerivAt (fun p ↦ g p j) (0 : E →L[ℝ] ℝ) x := by
    have hgj : DifferentiableAt ℝ (fun p ↦ g p j) x :=
      (differentiableAt_pi.mp hg) j
    have hgjF : fderiv ℝ (fun p ↦ g p j) x = 0 := by
      rw [fderiv_apply hg j, hfg]
      simp
    rw [← hgjF]
    exact hgj.hasFDerivAt
  have hfirst : HasFDerivAt ((fun p ↦ g p 1) * rPlus)
      (0 : E →L[ℝ] ℝ) x := by
    simpa [hg0] using (hgCoord 1).mul hrPlus.hasFDerivAt
  have hthird : HasFDerivAt ((fun p ↦ u p 1) * dr)
      (0 : E →L[ℝ] ℝ) x := by
    have hu1 : DifferentiableAt ℝ (fun p ↦ u p 1) x :=
      (differentiableAt_pi.mp hu) 1
    simpa [hu0, hdr0] using hu1.hasFDerivAt.mul hdr.hasFDerivAt
  have hsum := (hfirst.add (hgCoord 0)).add hthird
  change fderiv ℝ
    ((((fun p ↦ g p 1) * rPlus) + (fun p ↦ g p 0)) +
      ((fun p ↦ u p 1) * dr)) x = 0
  simpa using hsum.fderiv

/-- Pulling the returned-minus-current affine-normal coefficient vector back
to the polynomial signed source kills its complete first derivative at a
regular two-face fixed base. The conclusion is valid at a proper
common-factor collision: it uses the boundary fixed-sheet first-return
identity, not a factor-chart inverse.

This is intentionally the ambient signed-source statement. Promoting it
to membership in the square of the intrinsic normal ideal is the separate
reduced-ideal step of the two-face return. -/
theorem
    fderiv_sixNodeSignedEndpointParameterizedFactorNormalReturnIncrement_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    fderiv ℝ (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam
            (sixNodeSignedEndpointParameterizedWeight
              base gamma beta pivot p)) -
        sixNodeExplicitFactorNormalCoefficients lam
          (sixNodeSignedEndpointParameterizedWeight
            base gamma beta pivot p)) 0 = 0 := by
  let W := sixNodeSignedEndpointParameterizedWeight
    base gamma beta pivot
  let R := threeStepWeightReturn lam
  let UC := sixNodeExplicitFactorNormalCoefficients lam
  let G : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun w ↦
    UC (R w) - UC w
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    by_cases hib : i = beta
    · subst i
      rw [hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have henergyPos : 0 < threeStepWeightEnergy lam base := by
    have henergyNonneg : 0 ≤ threeStepWeightEnergy lam base := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hbaseNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne henergyNonneg henergy.symm
  have hnextNonneg : ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbaseNonneg i
  have henergyNextPos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
    have henergyNextNonneg :
        0 ≤ threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hnextNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne henergyNextNonneg henergyNext.symm
  have hreturn : R base = base := by
    simpa only [R] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hW : HasFDerivAt W
      (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta) 0 := by
    simpa only [W] using
      hasFDerivAt_sixNodeSignedEndpointParameterizedWeight_zero
        base gamma beta pivot
  have hR : DifferentiableAt ℝ R base :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext
      henergyNext).differentiableAt (by simp [R])
  have hUC : DifferentiableAt ℝ UC base := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt (by simp [UC])
  have hUCR : DifferentiableAt ℝ (UC ∘ R) base := by
    have houter : DifferentiableAt ℝ UC (R base) := by
      rw [hreturn]
      exact hUC
    exact houter.comp base hR
  have hG : DifferentiableAt ℝ G base := by
    exact hUCR.sub hUC
  have hGAt : DifferentiableAt ℝ G (W 0) := by
    simpa [W] using hG
  have hcomp := fderiv_comp 0 hGAt hW.differentiableAt
  change fderiv ℝ (G ∘ W) 0 = 0
  rw [hcomp, hW.fderiv]
  apply ContinuousLinearMap.ext
  intro dp
  have hzsum : ∑ i : Fin 6, dp.2.1 i = 0 := dp.2.2.1
  have hzeroTangent : ∀ i, base i = 0 → dp.2.1 i = 0 := by
    intro i hi
    by_cases hig : i = gamma
    · subst i
      exact dp.2.2.2.1
    by_cases hib : i = beta
    · subst i
      exact dp.2.2.2.2
    exact False.elim ((hbaseRetained i hig hib).ne' hi)
  have hzero :=
    sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
      (z := dp.2.1) hlam hbaseNonneg hzeroTangent hsum hzsum hdet
        henergyPos hdetNext henergyNextPos hfixed
  simp only [ContinuousLinearMap.comp_apply,
    sixNodeSignedEndpointParameterizedWeightFDeriv_apply,
    zero_apply]
  rw [show W 0 = base by simp [W]]
  simpa only [G, R, UC] using hzero

/-- Moving-normal form of the same collision-safe first jet. Both
returned moving-root normals, minus their current counterparts, have zero
complete first derivative on the actual polynomial signed source. No
coprime factor chart is used. -/
theorem
    fderiv_sixNodeSignedEndpointParameterizedReturnedMovingNormalIncrements_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    fderiv ℝ
          (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
            sixNodeSignedEndpointReturnedLowerMovingNormal
                lam base gamma beta pivot (p.2, p.1) -
              sixNodeSignedEndpointCurrentLowerMovingNormal
                lam base gamma beta pivot (p.2, p.1)) 0 = 0 ∧
      fderiv ℝ
          (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
            sixNodeSignedEndpointReturnedUpperMovingNormal
                lam base gamma beta pivot (p.2, p.1) -
              sixNodeSignedEndpointCurrentUpperMovingNormal
                lam base gamma beta pivot (p.2, p.1)) 0 = 0 := by
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let raw : Source → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.2, p.1)
  let W : Source → Fin 6 → ℝ :=
    sixNodeSignedEndpointParameterizedWeight base gamma beta pivot
  let R : Source → Fin 6 → ℝ := fun p ↦
    threeStepWeightReturn lam (W p)
  let U : Source → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (W p)
  let UPlus : Source → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (R p)
  let G : Source → Fin 2 → ℝ := fun p ↦ UPlus p - U p
  let rho : Source → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (raw p)
  let rhoPlus : Source → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedLowerRoot
      lam base gamma beta pivot (raw p)
  let sigma : Source → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (raw p)
  let sigmaPlus : Source → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedUpperRoot
      lam base gamma beta pivot (raw p)
  let dRho : Source → ℝ := fun p ↦ rhoPlus p - rho p
  let dSigma : Source → ℝ := fun p ↦ sigmaPlus p - sigma p
  have hraw : ContDiffAt ℝ ⊤ raw 0 := by
    dsimp only [raw]
    fun_prop
  have hraw0 : raw 0 = origin := rfl
  have hrawT : Tendsto raw (nhds 0) (nhds origin) := by
    have h := hraw.continuousAt.tendsto
    simpa only [hraw0] using h
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    exact (contDiff_sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot).contDiffAt
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hR : ContDiffAt ℝ ⊤ R 0 := by
    have hrawReturn :=
      contDiffAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
        lam base gamma beta pivot hdet henergy hdetNext henergyNext
    have hrawReturn' : ContDiffAt ℝ ⊤
        (fun p ↦ threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p))
        (raw 0) := by
      rw [hraw0]
      exact hrawReturn
    have hcomp := hrawReturn'.comp 0 hraw
    simpa only [R, W, raw, sixNodeSignedEndpointParameterizedWeight,
      Function.comp_def] using hcomp
  have hUCoord (j : Fin 2) :
      ContDiffAt ℝ ⊤ (fun p ↦ U p j) 0 := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W 0) := by
      simpa [W] using houter
    simpa only [U, W, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp 0 hW
  have hUPlusCoord (j : Fin 2) :
      ContDiffAt ℝ ⊤ (fun p ↦ UPlus p j) 0 := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R 0) := by
      simpa [R, W, hreturn] using houter
    simpa only [UPlus, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houter'.comp 0 hR
  have hUDiff : DifferentiableAt ℝ U 0 := by
    rw [differentiableAt_pi]
    exact fun j ↦ (hUCoord j).differentiableAt (by simp)
  have hUPlusDiff : DifferentiableAt ℝ UPlus 0 := by
    rw [differentiableAt_pi]
    exact fun j ↦ (hUPlusCoord j).differentiableAt (by simp)
  have hGDiff : DifferentiableAt ℝ G 0 := hUPlusDiff.sub hUDiff
  have hGDeriv : fderiv ℝ G 0 = 0 := by
    simpa only [G, UPlus, U, R, W] using
      fderiv_sixNodeSignedEndpointParameterizedFactorNormalReturnIncrement_eq_zero
        hlam hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
          hdetNext henergyNext hfixed
  have hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hUNormal : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair hfixed hK
  have hU0 : U 0 = 0 := by
    funext j
    simp [U, W, sixNodeExplicitFactorNormalCoefficients, hUNormal]
  have hUPlus0 : UPlus 0 = 0 := by
    funext j
    simp [UPlus, R, W, hreturn,
      sixNodeExplicitFactorNormalCoefficients, hUNormal]
  have hG0 : G 0 = 0 := by simp [G, hU0, hUPlus0]
  have hrho : DifferentiableAt ℝ rho 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hroot' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (raw 0) := by
      rw [hraw0]
      exact hroot
    exact (hroot'.comp 0 hraw).differentiableAt (by simp [rho])
  have hrhoPlus : DifferentiableAt ℝ rhoPlus 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointReturnedLowerRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
    have hroot' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointReturnedLowerRoot
          lam base gamma beta pivot) (raw 0) := by
      rw [hraw0]
      exact hroot
    exact (hroot'.comp 0 hraw).differentiableAt (by simp [rhoPlus])
  have hsigma : DifferentiableAt ℝ sigma 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hroot' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (raw 0) := by
      rw [hraw0]
      exact hroot
    exact (hroot'.comp 0 hraw).differentiableAt (by simp [sigma])
  have hsigmaPlus : DifferentiableAt ℝ sigmaPlus 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointReturnedUpperRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
    have hroot' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointReturnedUpperRoot
          lam base gamma beta pivot) (raw 0) := by
      rw [hraw0]
      exact hroot
    exact (hroot'.comp 0 hraw).differentiableAt (by simp [sigmaPlus])
  have hdRho : DifferentiableAt ℝ dRho 0 := hrhoPlus.sub hrho
  have hdSigma : DifferentiableAt ℝ dSigma 0 := hsigmaPlus.sub hsigma
  have hW0 : W 0 = base := by simp [W]
  have hR0 : R 0 = base := by simp [R, hW0, hreturn]
  have hdRho0 : dRho 0 = 0 := by
    dsimp only [dRho, rhoPlus, rho]
    simp only [sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    change sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (R 0)) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (W 0)) = 0
    rw [hR0, hW0]
    ring
  have hdSigma0 : dSigma 0 = 0 := by
    dsimp only [dSigma, sigmaPlus, sigma]
    simp only [sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    change sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (R 0)) -
        sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam (W 0)) = 0
    rw [hR0, hW0]
    ring
  have hlowerAlgebra : fderiv ℝ (fun p ↦
      G p 1 * rhoPlus p + G p 0 + U p 1 * dRho p) 0 = 0 :=
    fderiv_affineMovingNormalDrift_eq_zero hGDiff hGDeriv hUDiff
      hrhoPlus hdRho hG0 hU0 hdRho0
  have hupperAlgebra : fderiv ℝ (fun p ↦
      G p 1 * sigmaPlus p + G p 0 + U p 1 * dSigma p) 0 = 0 :=
    fderiv_affineMovingNormalDrift_eq_zero hGDiff hGDeriv hUDiff
      hsigmaPlus hdSigma hG0 hU0 hdSigma0
  have hregular := hrawT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext)
  have hlowerLocal :
      (fun p : Source ↦
        sixNodeSignedEndpointReturnedLowerMovingNormal
            lam base gamma beta pivot (raw p) -
          sixNodeSignedEndpointCurrentLowerMovingNormal
            lam base gamma beta pivot (raw p)) =ᶠ[nhds 0]
        (fun p ↦
          G p 1 * rhoPlus p + G p 0 + U p 1 * dRho p) := by
    filter_upwards [hregular] with p hp
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    unfold sixNodeSignedEndpointReturnedLowerMovingNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
      sixNodeActualWeightMovingLowerRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UPlus, U, rhoPlus, rho, dRho, R, W, raw,
      Pi.sub_apply, sixNodeSignedEndpointParameterizedWeight,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  have hupperLocal :
      (fun p : Source ↦
        sixNodeSignedEndpointReturnedUpperMovingNormal
            lam base gamma beta pivot (raw p) -
          sixNodeSignedEndpointCurrentUpperMovingNormal
            lam base gamma beta pivot (raw p)) =ᶠ[nhds 0]
        (fun p ↦
          G p 1 * sigmaPlus p + G p 0 + U p 1 * dSigma p) := by
    filter_upwards [hregular] with p hp
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    unfold sixNodeSignedEndpointReturnedUpperMovingNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UPlus, U, sigmaPlus, sigma, dSigma, R, W, raw,
      Pi.sub_apply, sixNodeSignedEndpointParameterizedWeight,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  constructor
  · have hlocal :
        fderiv ℝ (fun p : Source ↦
          sixNodeSignedEndpointReturnedLowerMovingNormal
              lam base gamma beta pivot (raw p) -
            sixNodeSignedEndpointCurrentLowerMovingNormal
              lam base gamma beta pivot (raw p)) 0 =
          fderiv ℝ (fun p ↦
            G p 1 * rhoPlus p + G p 0 + U p 1 * dRho p) 0 :=
      hlowerLocal.fderiv_eq
    simpa only [raw] using hlocal.trans hlowerAlgebra
  · have hlocal :
        fderiv ℝ (fun p : Source ↦
          sixNodeSignedEndpointReturnedUpperMovingNormal
              lam base gamma beta pivot (raw p) -
            sixNodeSignedEndpointCurrentUpperMovingNormal
              lam base gamma beta pivot (raw p)) 0 =
          fderiv ℝ (fun p ↦
            G p 1 * sigmaPlus p + G p 0 + U p 1 * dSigma p) 0 :=
      hupperLocal.fderiv_eq
    simpa only [raw] using hlocal.trans hupperAlgebra

/-! ## The two exact deleted-face returned germs -/

/-- On the face where the upper endpoint mass is deleted, zero current
lower moving normal makes the two-block return exactly fixed. Hence the
returned lower moving normal is zero. This is the collision-safe
five-node-face incidence. -/
theorem eventually_sixNodeSignedEndpointReturnedLowerMovingNormal_eq_zero_on_upperFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeSignedEndpointUpperPassive gamma beta in nhds 0,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot (p.1, (p.2, 0)) = 0 →
        sixNodeSignedEndpointReturnedLowerMovingNormal
          lam base gamma beta pivot (p.1, (p.2, 0)) = 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : SixNodeSignedEndpointUpperPassive gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (p.2, 0))
  let lower := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let upper := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := rfl
  have hembed : ContinuousAt embed 0 := by fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := hembedT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext)
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower origin :=
    contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hupperSmooth : ContDiffAt ℝ ⊤ upper origin :=
    contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  obtain ⟨hcoeff0, hcoeff1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower0 : lower origin = lam gamma := by
    exact sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hupper0 : upper origin = lam beta := by
    exact sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hrootOrderRaw : ∀ᶠ q in nhds origin, lower q < upper q := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [hupper0, hlower0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
    exact sub_pos.mp hq
  have hlowerBetaRaw : ∀ᶠ q in nhds origin, lower q < lam beta := by
    have hbase : lower origin < lam beta := by rw [hlower0]; exact horder
    exact hlowerSmooth.continuousAt (eventually_lt_nhds hbase)
  have hrootOrder := hembedT.eventually hrootOrderRaw
  have hlowerBeta := hembedT.eventually hlowerBetaRaw
  filter_upwards [hregular, hrootOrder, hlowerBeta] with p hreg hord hlb
  intro hnormal
  let q := embed p
  let w := sixNodeSignedEndpointWeight base gamma beta pivot q
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hwZero : w beta = 0 := by
    simpa [w, q, embed] using
      sixNodeSignedEndpointWeight_beta
        hbaseBeta hgb hbp (p.1, (p.2, 0))
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C (lower q)) *
        (Polynomial.X - Polynomial.C (upper q)) := by
    exact monicQuadratic_eq_factored_labelled_roots hKmonic hord
  have hbetaRoot : K.eval (lam beta) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      (w := w) hlam hreg.1 hreg.2.1 beta
    rw [hwZero, zero_mul] at hrec
    have hcoeff : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
  have hupperEq : upper q = lam beta := by
    have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam beta))
      hKroots
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [hbetaRoot] at heval
    have hmul : (lam beta - lower q) * (lam beta - upper q) = 0 := by
      simpa using heval.symm
    have hleft : lam beta - lower q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlb)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hleft)).symm
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot q
  have hnormal' :
      (sixNodeExplicitFactorNormal lam w).eval (lower q) = 0 := by
    simpa [q, w, lower,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hnormal
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hupperEq.symm (by simpa [K, hupperEq] using hKroots) hnormal'
  have hUdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  rw [affinePolynomial_eval_eq_coefficients hUdegree] at hnormal'
  change sixNodeActualWeightMovingLowerRootNormalReturn lam w = 0
  unfold sixNodeActualWeightMovingLowerRootNormalReturn
  rw [hreturn]
  simpa [sixNodeAffineCoefficientEval_apply,
    sixNodeExplicitFactorCoordinates,
    sixNodeExplicitFactorNormalCoefficients, q, w, lower,
    sixNodeSignedEndpointCurrentLowerRoot,
    sixNodeSignedEndpointCurrentQuadraticCoefficients] using hnormal'

/-- Reflected face incidence: deleting the lower endpoint and
vanishing the current upper moving normal fixes the return. -/
theorem eventually_sixNodeSignedEndpointReturnedUpperMovingNormal_eq_zero_on_lowerFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeSignedEndpointLowerPassive gamma beta in nhds 0,
      sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot (p.1, (0, p.2)) = 0 →
        sixNodeSignedEndpointReturnedUpperMovingNormal
          lam base gamma beta pivot (p.1, (0, p.2)) = 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let embed : SixNodeSignedEndpointLowerPassive gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ (p.1, (0, p.2))
  let lower := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let upper := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  have hembed0 : embed 0 = origin := rfl
  have hembed : ContinuousAt embed 0 := by fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := hembedT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext)
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower origin :=
    contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hupperSmooth : ContDiffAt ℝ ⊤ upper origin :=
    contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  obtain ⟨hcoeff0, hcoeff1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower0 : lower origin = lam gamma := by
    exact sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hupper0 : upper origin = lam beta := by
    exact sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hrootOrderRaw : ∀ᶠ q in nhds origin, lower q < upper q := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [hupper0, hlower0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
    exact sub_pos.mp hq
  have hgammaUpperRaw : ∀ᶠ q in nhds origin, lam gamma < upper q := by
    have hbase : lam gamma < upper origin := by rw [hupper0]; exact horder
    exact hupperSmooth.continuousAt (eventually_gt_nhds hbase)
  have hrootOrder := hembedT.eventually hrootOrderRaw
  have hgammaUpper := hembedT.eventually hgammaUpperRaw
  filter_upwards [hregular, hrootOrder, hgammaUpper] with p hreg hord hgu
  intro hnormal
  let q := embed p
  let w := sixNodeSignedEndpointWeight base gamma beta pivot q
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hwZero : w gamma = 0 := by
    simpa [w, q, embed] using
      sixNodeSignedEndpointWeight_gamma
        hbaseGamma hgb hgp (p.1, (0, p.2))
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C (lower q)) *
        (Polynomial.X - Polynomial.C (upper q)) := by
    exact monicQuadratic_eq_factored_labelled_roots hKmonic hord
  have hgammaRoot : K.eval (lam gamma) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      (w := w) hlam hreg.1 hreg.2.1 gamma
    rw [hwZero, zero_mul] at hrec
    have hcoeff : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
  have hlowerEq : lower q = lam gamma := by
    have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam gamma))
      hKroots
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [hgammaRoot] at heval
    have hmul : (lam gamma - lower q) * (lam gamma - upper q) = 0 := by
      simpa using heval.symm
    have hright : lam gamma - upper q ≠ 0 :=
      sub_ne_zero.mpr (ne_of_lt hgu)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hright) |>.symm
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot q
  have hnormal' :
      (sixNodeExplicitFactorNormal lam w).eval (upper q) = 0 := by
    simpa [q, w, upper,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hnormal
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hlowerEq.symm (by
          change K = (Polynomial.X - Polynomial.C (upper q)) *
            (Polynomial.X - Polynomial.C (lower q))
          rw [hKroots]
          ring) hnormal'
  have hUdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  rw [affinePolynomial_eval_eq_coefficients hUdegree] at hnormal'
  change sixNodeActualWeightMovingUpperRootNormalReturn lam w = 0
  unfold sixNodeActualWeightMovingUpperRootNormalReturn
  rw [hreturn]
  simpa [sixNodeAffineCoefficientEval_apply,
    sixNodeExplicitFactorCoordinates,
    sixNodeExplicitFactorNormalCoefficients, q, w, upper,
    sixNodeSignedEndpointCurrentUpperRoot,
    sixNodeSignedEndpointCurrentQuadraticCoefficients] using hnormal'

end

end ProofProject
