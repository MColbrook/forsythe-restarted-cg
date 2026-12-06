module

public import ProofProject.SpectralParametricKernelRegularLocus
public import ProofProject.OneStepScalarPhasePositivity

@[expose] public section


/-!
# Phase weights on the punctured elevation chart

The analytic weights used by the Schur extension are identified here with
the actual Lagrange weights of the elevated `(r+3)`-node core measure. The
far atom is kept separate, with its exact phase-dependent power of the
inverse distance.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 3000000

/-- Bounded `P`-phase weight on the enlarged core list. -/
def spectralParametricLiteralBoundedPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qae.1.1
  let a := qae.1.2
  let epsilon := qae.2
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  (root i - a) * (root i - (epsilon⁻¹ + 1)) *
    (source.Q q).eval (root i) *
    Lagrange.nodalWeight Finset.univ (Fin.snoc root right) i.castSucc

/-- Bounded `Q`-phase weight on the enlarged core list. -/
def spectralParametricLiteralBoundedPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qae.1.1
  let a := qae.1.2
  let epsilon := qae.2
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  (root i - a) * (root i - epsilon⁻¹) *
    (source.P q).eval (root i) *
    Lagrange.nodalWeight Finset.univ (Fin.snoc root right) i.castSucc

/-- On the punctured regular locus the analytic bounded `P` weight is the
enlarged-core Lagrange weight. -/
theorem spectralParametricBoundedPhaseWeightP_eq_literal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (i : Fin (r + 2))
    (hepsilon : epsilon ≠ 0)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j) :
    spectralParametricBoundedPhaseWeightP source i
        ((q, a), epsilon) =
      spectralParametricLiteralBoundedPhaseWeightP source i
        ((q, a), epsilon) := by
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  have hnodal := lagrange_nodalWeight_fin_snoc_castSucc
    root right hrootInjective hright i
  have hgap : root i - right ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hright i))
  have hden :
      1 + epsilon *
        (1 + epsilon ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (q, epsilon) - root i) ≠ 0 := by
    have hid :
        1 + epsilon *
            (1 + epsilon ^ (2 * r - 2) *
                spectralParametricRightNewRootDisplacement source
                  (q, epsilon) - root i) =
          -(epsilon * (root i - right)) := by
      dsimp only [right]
      unfold spectralParametricRightNewRoot
      field_simp [hepsilon]
      ring
    rw [hid]
    exact neg_ne_zero.mpr (mul_ne_zero hepsilon hgap)
  have hcorrection :
      (1 + epsilon * (1 - root i)) /
          (1 + epsilon *
            (1 + epsilon ^ (2 * r - 2) *
                spectralParametricRightNewRootDisplacement source
                  (q, epsilon) - root i)) =
        (root i - (epsilon⁻¹ + 1)) / (root i - right) := by
    apply (div_eq_div_iff hden hgap).2
    dsimp only [right]
    unfold spectralParametricRightNewRoot
    field_simp [hepsilon]
    ring
  unfold spectralParametricBoundedPhaseWeightP
    spectralParametricBoundedPhaseCorrectionP
    spectralParametricLiteralBoundedPhaseWeightP
    spectralParametricContinuedPhaseWeightP
    oneStepParametricContinuedPhaseWeight parameterizedPolynomialEval
  dsimp only
  rw [hnodal, hcorrection]
  ring

/-- Bounded-weight identity in the `Q` phase. -/
theorem spectralParametricBoundedPhaseWeightQ_eq_literal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (i : Fin (r + 2))
    (hepsilon : epsilon ≠ 0)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j) :
    spectralParametricBoundedPhaseWeightQ source i
        ((q, a), epsilon) =
      spectralParametricLiteralBoundedPhaseWeightQ source i
        ((q, a), epsilon) := by
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  have hnodal := lagrange_nodalWeight_fin_snoc_castSucc
    root right hrootInjective hright i
  have hgap : root i - right ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hright i))
  have hden :
      1 + epsilon *
        (1 + epsilon ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (q, epsilon) - root i) ≠ 0 := by
    have hid :
        1 + epsilon *
            (1 + epsilon ^ (2 * r - 2) *
                spectralParametricRightNewRootDisplacement source
                  (q, epsilon) - root i) =
          -(epsilon * (root i - right)) := by
      dsimp only [right]
      unfold spectralParametricRightNewRoot
      field_simp [hepsilon]
      ring
    rw [hid]
    exact neg_ne_zero.mpr (mul_ne_zero hepsilon hgap)
  have hcorrection :
      (1 - epsilon * root i) /
          (1 + epsilon *
            (1 + epsilon ^ (2 * r - 2) *
                spectralParametricRightNewRootDisplacement source
                  (q, epsilon) - root i)) =
        (root i - epsilon⁻¹) / (root i - right) := by
    apply (div_eq_div_iff hden hgap).2
    dsimp only [right]
    unfold spectralParametricRightNewRoot
    field_simp [hepsilon]
    ring
  unfold spectralParametricBoundedPhaseWeightQ
    spectralParametricBoundedPhaseCorrectionQ
    spectralParametricLiteralBoundedPhaseWeightQ
    spectralParametricContinuedPhaseWeightQ
    oneStepParametricContinuedPhaseWeight parameterizedPolynomialEval
  dsimp only
  rw [hnodal, hcorrection]
  ring

/-- Weight of the new right node in the `P` phase. -/
def spectralParametricFarPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qae.1.1
  let a := qae.1.2
  let epsilon := qae.2
  let right := spectralParametricRightNewRoot source (q, epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  (right - a) * (right - (epsilon⁻¹ + 1)) *
    (source.Q q).eval right *
    ∏ i : Fin (r + 2), (right - root i)⁻¹

/-- Weight of the new right node in the `Q` phase. -/
def spectralParametricFarPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qae.1.1
  let a := qae.1.2
  let epsilon := qae.2
  let right := spectralParametricRightNewRoot source (q, epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  (right - a) * (right - epsilon⁻¹) * (source.P q).eval right *
    ∏ i : Fin (r + 2), (right - root i)⁻¹

private theorem spectralParametricFarNodalProduct_eq_scaled
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q epsilon : ℝ) (hepsilon : epsilon ≠ 0) :
    let y := spectralParametricRightNewRootDisplacement source
      (q, epsilon)
    let delta := epsilon ^ (2 * r - 2) * y
    let right := epsilon⁻¹ + 1 + delta
    let root := spectralParametricCoreRoot source (q, epsilon)
    (∏ i : Fin (r + 2), (right - root i)⁻¹) =
      epsilon ^ (r + 2) *
        ∏ i : Fin (r + 2),
          (1 + epsilon * (1 + delta - root i))⁻¹ := by
  dsimp only
  let y := spectralParametricRightNewRootDisplacement source
    (q, epsilon)
  let delta := epsilon ^ (2 * r - 2) * y
  let root := spectralParametricCoreRoot source (q, epsilon)
  have hgap (i : Fin (r + 2)) :
      epsilon⁻¹ + 1 + delta - root i =
        epsilon⁻¹ * (1 + epsilon * (1 + delta - root i)) := by
    field_simp [hepsilon]
    ring
  calc
    (∏ i : Fin (r + 2), (epsilon⁻¹ + 1 + delta - root i)⁻¹) =
        ∏ i : Fin (r + 2),
          (epsilon⁻¹ * (1 + epsilon * (1 + delta - root i)))⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _hi
      rw [hgap i]
    _ = ∏ i : Fin (r + 2),
        epsilon * (1 + epsilon * (1 + delta - root i))⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _hi
      simp only [mul_inv, inv_inv]
    _ = (∏ _i : Fin (r + 2), epsilon) *
        ∏ i : Fin (r + 2),
          (1 + epsilon * (1 + delta - root i))⁻¹ := by
      exact Finset.prod_mul_distrib
    _ = epsilon ^ (r + 2) *
        ∏ i : Fin (r + 2),
          (1 + epsilon * (1 + delta - root i))⁻¹ := by
      simp

/-- Exact far-node scaling in the `P` phase. -/
theorem spectralParametricFarPhaseWeightP_eq_pow_mul_scaled
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (hQdeg : (source.Q q).natDegree ≤ r) :
    spectralParametricFarPhaseWeightP source ((q, a), epsilon) =
      epsilon ^ (2 * r - 1) *
        spectralParametricScaledFarPhaseWeightP source
          ((q, a), epsilon) := by
  let y := spectralParametricRightNewRootDisplacement source
    (q, epsilon)
  let delta := epsilon ^ (2 * r - 2) * y
  let right := epsilon⁻¹ + 1 + delta
  let root := spectralParametricCoreRoot source (q, epsilon)
  have hnodal := spectralParametricFarNodalProduct_eq_scaled
    source q epsilon hepsilon
  have hrecover : right - a =
      epsilon⁻¹ * (1 + epsilon * (1 + delta - a)) := by
    dsimp only [right]
    field_simp [hepsilon]
    ring
  have hnewGap : right - (epsilon⁻¹ + 1) =
      epsilon ^ (2 * r - 2) * y := by
    simp [right, delta]
  have hhom := oneStepHomogenizedEval_eq_scaled_eval
    hQdeg hepsilon (1 + delta)
  have hhom' :
      spectralParametricHomogenizedEvalQ source
          ((q, epsilon), 1 + delta) =
        epsilon ^ r * (source.Q q).eval right := by
    unfold spectralParametricHomogenizedEvalQ
    simpa [right, add_assoc] using hhom
  change (right - a) * (right - (epsilon⁻¹ + 1)) *
      (source.Q q).eval right *
        (∏ i : Fin (r + 2), (right - root i)⁻¹) =
    epsilon ^ (2 * r - 1) *
      ((1 + epsilon * (1 + delta - a)) * y *
        spectralParametricHomogenizedEvalQ source
          ((q, epsilon), 1 + delta) *
        ∏ i : Fin (r + 2),
          (1 + epsilon * (1 + delta - root i))⁻¹)
  rw [hrecover, hnewGap, hnodal, hhom']
  field_simp [hepsilon]
  have hfarPow : epsilon ^ (2 * r - 1) =
      epsilon ^ (2 * r - 2) * epsilon := by
    calc
      epsilon ^ (2 * r - 1) = epsilon ^ ((2 * r - 2) + 1) := by
        congr 1
        have hr := source.restart_ge_four
        omega
      _ = epsilon ^ (2 * r - 2) * epsilon := by rw [pow_succ]
  have hcorePow : epsilon ^ (r + 2) = epsilon ^ r * epsilon ^ 2 :=
    pow_add epsilon r 2
  dsimp only [delta, root]
  rw [hfarPow, hcorePow]
  ring

/-- Exact far-node scaling in the `Q` phase. -/
theorem spectralParametricFarPhaseWeightQ_eq_mul_scaled
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (hPdeg : (source.P q).natDegree ≤ r) :
    spectralParametricFarPhaseWeightQ source ((q, a), epsilon) =
      epsilon *
        spectralParametricScaledFarPhaseWeightQ source
          ((q, a), epsilon) := by
  let y := spectralParametricRightNewRootDisplacement source
    (q, epsilon)
  let delta := epsilon ^ (2 * r - 2) * y
  let right := epsilon⁻¹ + 1 + delta
  let root := spectralParametricCoreRoot source (q, epsilon)
  have hnodal := spectralParametricFarNodalProduct_eq_scaled
    source q epsilon hepsilon
  have hrecover : right - a =
      epsilon⁻¹ * (1 + epsilon * (1 + delta - a)) := by
    dsimp only [right]
    field_simp [hepsilon]
    ring
  have hphaseGap : right - epsilon⁻¹ = 1 + delta := by
    dsimp only [right]
    ring
  have hhom := oneStepHomogenizedEval_eq_scaled_eval
    hPdeg hepsilon (1 + delta)
  have hhom' :
      spectralParametricHomogenizedEvalP source
          ((q, epsilon), 1 + delta) =
        epsilon ^ r * (source.P q).eval right := by
    unfold spectralParametricHomogenizedEvalP
    simpa [right, add_assoc] using hhom
  change (right - a) * (right - epsilon⁻¹) *
      (source.P q).eval right *
        (∏ i : Fin (r + 2), (right - root i)⁻¹) =
    epsilon *
      ((1 + epsilon * (1 + delta - a)) * (1 + delta) *
        spectralParametricHomogenizedEvalP source
          ((q, epsilon), 1 + delta) *
        ∏ i : Fin (r + 2),
          (1 + epsilon * (1 + delta - root i))⁻¹)
  rw [hrecover, hphaseGap, hnodal, hhom']
  field_simp [hepsilon]
  have hcorePow : epsilon ^ (r + 2) = epsilon ^ r * epsilon ^ 2 :=
    pow_add epsilon r 2
  dsimp only [delta, root]
  rw [hcorePow]
  ring

end

end ProofProject
