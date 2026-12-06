module

public import ProofProject.SixNodeOneFaceEndpointTransverseProductLimit
public import ProofProject.SixNodeQuadraticGcdAllocationReconstruction

@[expose] public section


/-!
# Coprime continuation to a one-face endpoint

For a coprime boundary fixed pair, keep the two cubic factors fixed and add
a scalar `q²` perturbation to the recovered monic quadratic. Fixed-factor
reconstruction then gives an actual positive fixed-sheet path whose missing
weight is exactly `q²`. In signed one-face coordinates its first jet is
the pure amplitude direction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology BigOperators

set_option maxHeartbeats 7000000

/-- Nodal denominator which normalizes the missing reconstructed weight to
`q²`. -/
def sixNodeOneFaceEndpointFixedDenominator
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)).eval
      (lam alpha)

/-- Constant perturbation of the recovered monic quadratic. -/
def sixNodeOneFaceEndpointFixedQuadraticCurve
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam base +
    C (q ^ 2 / sixNodeOneFaceEndpointFixedDenominator lam base alpha)

/-- Reconstructed actual weight on the fixed cubic sheet. -/
def sixNodeOneFaceEndpointFixedWeightCurve
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodeOneFaceEndpointFixedQuadraticCurve lam base alpha q)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))

/-- The fixed-sheet cubic value at the deleted node makes the normalizing
denominator nonzero. -/
theorem sixNodeOneFaceEndpointFixedDenominator_ne_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    sixNodeOneFaceEndpointFixedDenominator lam base alpha ≠ 0 := by
  apply mul_ne_zero (sixNode_nodalWeight_ne_zero hlam alpha)
  intro hzero
  have hnode := sixNode_product_at_nodes_of_fixedSheet hfixed alpha
  rw [hzero, mul_zero] at hnode
  exact henergy hnode.symm

/-- Every member of the quadratic curve remains monic of degree two. -/
theorem sixNodeOneFaceEndpointFixedQuadraticCurve_isMonicOfDegree
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (q : ℝ) :
    IsMonicOfDegree
      (sixNodeOneFaceEndpointFixedQuadraticCurve lam base alpha q) 2 := by
  apply (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy).add_right
  simp

/-- At `q = 0` the reconstructed path is exactly the supplied base weight. -/
theorem sixNodeOneFaceEndpointFixedWeightCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    sixNodeOneFaceEndpointFixedWeightCurve lam base alpha 0 = base := by
  simpa [sixNodeOneFaceEndpointFixedWeightCurve,
    sixNodeOneFaceEndpointFixedQuadraticCurve] using
      (sixNodeFixedFactorWeight_explicit_eq_of_regular
        hlam hdet henergy hfixed)

/-- The deleted coordinate is normalized to exactly the square of the path
parameter. -/
theorem sixNodeOneFaceEndpointFixedWeightCurve_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hsigma : sigma = lam alpha) (q : ℝ) :
    sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q alpha = q ^ 2 := by
  have hden := sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed
  unfold sixNodeOneFaceEndpointFixedWeightCurve
    sixNodeOneFaceEndpointFixedQuadraticCurve sixNodeFixedFactorWeight
  simp only [eval_add, eval_C]
  rw [hK, hsigma]
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
    zero_add]
  unfold sixNodeOneFaceEndpointFixedDenominator at hden ⊢
  have hcancel := mul_div_cancel_right₀ (q ^ 2) hden
  convert hcancel using 1
  · ring

/-- The same normalized coordinate identity when the deleted node is the
lower root of the recovered quadratic. -/
theorem sixNodeOneFaceEndpointFixedWeightCurve_alpha_of_lowerRoot
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho = lam alpha) (q : ℝ) :
    sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q alpha = q ^ 2 := by
  have hden := sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed
  unfold sixNodeOneFaceEndpointFixedWeightCurve
    sixNodeOneFaceEndpointFixedQuadraticCurve sixNodeFixedFactorWeight
  simp only [eval_add, eval_C]
  rw [hK, hrho]
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    zero_add]
  unfold sixNodeOneFaceEndpointFixedDenominator at hden ⊢
  have hcancel := mul_div_cancel_right₀ (q ^ 2) hden
  convert hcancel using 1
  · ring

/-- First-order weight direction of the normalized path. -/
def sixNodeOneFaceEndpointFixedWeightDirection
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) : Fin 6 → ℝ :=
  fun i ↦
    sixNodeNodalWeight lam i *
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)).eval (lam i) /
        sixNodeOneFaceEndpointFixedDenominator lam base alpha

/-- The fixed weight path is exactly quadratic in `q`. -/
theorem sixNodeOneFaceEndpointFixedWeightCurve_eq_base_add
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (q : ℝ) :
    sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q =
      base + q ^ 2 •
        sixNodeOneFaceEndpointFixedWeightDirection lam base alpha := by
  have hbase := sixNodeOneFaceEndpointFixedWeightCurve_zero
    (alpha := alpha) hlam hdet henergy hfixed
  funext i
  have hi := congrFun hbase i
  unfold sixNodeOneFaceEndpointFixedWeightCurve
    sixNodeOneFaceEndpointFixedQuadraticCurve sixNodeFixedFactorWeight at hi ⊢
  unfold sixNodeOneFaceEndpointFixedWeightDirection
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_add, eval_C]
  norm_num at hi ⊢
  rw [← hi]
  ring

/-- The normalized direction has value one at the deleted coordinate. -/
theorem sixNodeOneFaceEndpointFixedWeightDirection_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    sixNodeOneFaceEndpointFixedWeightDirection lam base alpha alpha = 1 := by
  have hden := sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed
  unfold sixNodeOneFaceEndpointFixedWeightDirection
    sixNodeOneFaceEndpointFixedDenominator at hden ⊢
  exact div_self hden

/-- The normalized direction has zero total mass. -/
theorem sum_sixNodeOneFaceEndpointFixedWeightDirection_eq_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hsum : ∑ i : Fin 6, base i = 1) :
    ∑ i : Fin 6,
      sixNodeOneFaceEndpointFixedWeightDirection lam base alpha i = 0 := by
  have hmass : ∑ i : Fin 6,
      sixNodeOneFaceEndpointFixedWeightCurve lam base alpha 1 i = 1 :=
    sum_sixNodeFixedFactorWeight_eq_one hlam
      (sixNodeOneFaceEndpointFixedQuadraticCurve_isMonicOfDegree
        (alpha := alpha) hlam hdet henergy 1)
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base))
  rw [sixNodeOneFaceEndpointFixedWeightCurve_eq_base_add
    hlam hdet henergy hfixed] at hmass
  simp only [one_pow, one_smul, Pi.add_apply,
    Finset.sum_add_distrib, hsum] at hmass
  linarith

/-- The normalized fixed-factor path has a signed one-face lift with pure
vertical first jet. -/
theorem exists_sixNodeOneFaceEndpointFixedSignedPath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (_hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      ∀ q,
        sixNodeOneFaceWeight base alpha pivot (p q) =
          sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q := by
  let delta : Fin 6 → ℝ :=
    sixNodeOneFaceEndpointFixedWeightDirection lam base alpha
  have hdeltaSum : ∑ i : Fin 6, delta i = 0 := by
    simpa only [delta] using
      sum_sixNodeOneFaceEndpointFixedWeightDirection_eq_zero
        (alpha := alpha) hlam hdet henergy hfixed hsum
  have hdeltaAlpha : delta alpha = 1 := by
    simpa only [delta] using
      sixNodeOneFaceEndpointFixedWeightDirection_alpha
        (alpha := alpha) hlam henergy hfixed
  let v : sixNodeOneFaceRetainedTangent alpha :=
    ⟨delta - Pi.single alpha (1 : ℝ) + Pi.single pivot (1 : ℝ), by
      constructor
      · simp only [Pi.add_apply, Pi.sub_apply,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hdeltaSum]
        simp
      · simp [hdeltaAlpha, hap]⟩
  let p : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun q ↦
    (q ^ 2 • v, q)
  refine ⟨p, ?_, ?_, fun q ↦ rfl, ?_⟩
  · simp [p, sixNodeOneFaceWeightChartOrigin]
  · have hsq : HasDerivAt (fun q : ℝ ↦ q ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have hfirst : HasDerivAt (fun q : ℝ ↦ q ^ 2 • v) 0 0 := by
      simpa using hsq.smul_const v
    simpa only [p, id_eq] using
      hfirst.prodMk (hasDerivAt_id (x := (0 : ℝ)))
  · intro q
    rw [sixNodeOneFaceEndpointFixedWeightCurve_eq_base_add
      hlam hdet henergy hfixed]
    funext i
    unfold sixNodeOneFaceWeight
    simp only [p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Submodule.coe_smul, smul_eq_mul]
    change base i + q ^ 2 *
          ((delta - Pi.single alpha (1 : ℝ) +
            Pi.single pivot (1 : ℝ) : Fin 6 → ℝ) i) +
          (Pi.single alpha (q ^ 2) : Fin 6 → ℝ) i -
          (Pi.single pivot (q ^ 2) : Fin 6 → ℝ) i =
        base i + q ^ 2 * delta i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring

/-- Pointwise data supplied by the punctured normalized path. -/
structure SixNodeOneFaceEndpointCoprimePathPointData
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : Prop where
  positive : ∀ i, 0 < sixNodeOneFaceWeight base alpha pivot p i
  weight_sum : ∑ i : Fin 6,
    sixNodeOneFaceWeight base alpha pivot p i = 1
  regular :
    (finiteMomentGram 3 lam
        (sixNodeOneFaceWeight base alpha pivot p)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (sixNodeOneFaceWeight base alpha pivot p) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (sixNodeOneFaceWeight base alpha pivot p))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (sixNodeOneFaceWeight base alpha pivot p)) ≠ 0
  roots_order :
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p <
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p
  recovered_factor :
    sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p) =
      (X - C (sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot p)) *
      (X - C (sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot p))
  fixed_sheet :
    sixNodeCanonicalCubic lam
          (sixNodeOneFaceWeight base alpha pivot p) *
        sixNodeCanonicalCubic lam
          (threeStepWeightMap lam
            (sixNodeOneFaceWeight base alpha pivot p)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam
          (sixNodeOneFaceWeight base alpha pivot p))
  coprime : IsCoprime
    (sixNodeCanonicalCubic lam
      (sixNodeOneFaceWeight base alpha pivot p))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (sixNodeOneFaceWeight base alpha pivot p)))
  factor_normal_zero :
    sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p) = 0

/-- The signed lift of the fixed-quadratic path is punctured-positive and
remains on the same coprime fixed cubic sheet. -/
theorem exists_sixNodeOneFaceEndpointCoprimePath_of_deletedRoot
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hdeleted : rho = lam alpha ∨ sigma = lam alpha) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      (∀ q, sixNodeOneFaceWeight base alpha pivot (p q) =
        sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q) ∧
      ∀ᶠ q in nhds 0, 0 < q →
        SixNodeOneFaceEndpointCoprimePathPointData
          lam base alpha pivot (p q) := by
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceEndpointFixedSignedPath
      (alpha := alpha) (pivot := pivot) hlam hbaseAlpha hap hsum hdet
        henergy hfixed
  let W : ℝ → Fin 6 → ℝ := fun q ↦
    sixNodeOneFaceWeight base alpha pivot (p q)
  let lower : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q)
  let upper : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q)
  have hpcont : ContinuousAt p 0 := hpderiv.continuousAt
  have hpT : Tendsto p (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hregular := hpT.eventually
    (eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hWzero : W 0 = base := by
    simpa only [W, hpzero] using
      sixNodeOneFaceWeight_origin base alpha pivot
  have hWcont : ContinuousAt W 0 := by
    exact (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous
      |>.continuousAt.comp hpcont
  have hretainedPos : ∀ᶠ q in nhds (0 : ℝ),
      ∀ i, i ≠ alpha → 0 < W q i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hia : i = alpha
    · exact Eventually.of_forall fun _ hi ↦ (hi hia).elim
    · have hi : Tendsto (fun q ↦ W q i) (nhds 0)
          (nhds (base i)) := by
        have ht := (continuousAt_apply i (W 0)).tendsto.comp hWcont.tendsto
        simpa only [Function.comp_def, hWzero] using ht
      exact (hi.eventually (eventually_gt_nhds (hbaseRetained i hia))).mono
        (fun _ h _ ↦ h)
  obtain ⟨hlowerA, hupperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hlowerCont : ContinuousAt lower 0 := by
    simpa only [lower, Function.comp_def] using
      hlowerA.continuousAt.comp_of_eq hpcont hpzero
  have hupperCont : ContinuousAt upper 0 := by
    simpa only [upper, Function.comp_def] using
      hupperA.continuousAt.comp_of_eq hpcont hpzero
  obtain ⟨hlowerZero, hupperZero⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have hlower0 : lower 0 = rho := by
    simpa only [lower, hpzero] using hlowerZero
  have hupper0 : upper 0 = sigma := by
    simpa only [upper, hpzero] using hupperZero
  have hrootOrder : ∀ᶠ q in nhds (0 : ℝ), lower q < upper q := by
    have hdiff : ContinuousAt (fun q ↦ upper q - lower q) 0 :=
      hupperCont.sub hlowerCont
    have hpos : 0 < upper 0 - lower 0 := by
      rw [hlower0, hupper0]
      exact sub_pos.mpr hrs
    exact (hdiff.tendsto.eventually (eventually_gt_nhds hpos)).mono
      (fun _ h ↦ sub_pos.mp h)
  refine ⟨p, hpzero, hpderiv, hpsnd, hweight, ?_⟩
  filter_upwards [hregular, hretainedPos, hrootOrder] with
    q hreg hretained horder
  intro hq
  let K := sixNodeOneFaceEndpointFixedQuadraticCurve lam base alpha q
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let C₀ := threeStepWeightEnergy lam base
  have hWfixed : W q = sixNodeFixedFactorWeight lam K Q := by
    simpa only [W, K, Q, sixNodeOneFaceEndpointFixedWeightCurve] using
      hweight q
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeOneFaceEndpointFixedQuadraticCurve_isMonicOfDegree
      (alpha := alpha) hlam hdet henergy q
  have hPmonic : P.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQmonic : Q.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  have hdetW : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K Q)).det ≠ 0 := by
    simpa only [← hWfixed] using hreg.1
  have hmap : threeStepWeightMap lam (W q) =
      sixNodeFixedFactorWeight lam K P := by
    rw [hWfixed]
    exact threeStepWeightMap_fixedFactorWeight
      hlam hPmonic hQmonic hKmonic (by simpa only [C₀] using henergy)
        (by simpa only [P, Q, C₀] using hfixed) hdetW
  have hdetSwap : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K P)).det ≠ 0 := by
    rw [← hmap]
    exact hreg.2.2.1
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam hPmonic hQmonic hKmonic
      (by simpa only [C₀] using henergy)
      (by simpa only [P, Q, C₀] using hfixed) hdetW hdetSwap
  dsimp only at hactual
  rcases hactual with ⟨hmass, _hmassSwap, hcanonical,
    hcanonicalSwap, henergyW, _henergySwap, hmap', hrecover,
    _hrecoverSwap, hnormal⟩
  have hmapEq : threeStepWeightMap lam (W q) =
      sixNodeFixedFactorWeight lam K P := by
    exact hmap
  have hcanonicalW : sixNodeCanonicalCubic lam (W q) = P := by
    rw [hWfixed]
    exact hcanonical
  have hcanonicalNext : sixNodeCanonicalCubic lam
      (threeStepWeightMap lam (W q)) = Q := by
    rw [hmapEq]
    exact hcanonicalSwap
  have henergyEq : threeStepWeightEnergy lam (W q) = C₀ := by
    rw [hWfixed]
    exact henergyW
  have hnormalW : sixNodeExplicitFactorNormal lam (W q) = 0 := by
    rw [hWfixed]
    exact hnormal
  have hpositive : ∀ i, 0 < W q i := by
    intro i
    by_cases hia : i = alpha
    · subst i
      change 0 < sixNodeOneFaceWeight base alpha pivot (p q) alpha
      rw [hweight q]
      rcases hdeleted with hrho | hsigma
      · rw [sixNodeOneFaceEndpointFixedWeightCurve_alpha_of_lowerRoot
          hlam henergy hfixed hK hrho]
        exact sq_pos_of_pos hq
      · rw [sixNodeOneFaceEndpointFixedWeightCurve_alpha
          hlam henergy hfixed hK hsigma]
        exact sq_pos_of_pos hq
    · exact hretained i hia
  have hfactor : sixNodeExplicitRecoveredQuadratic lam (W q) =
      (X - C (lower q)) * (X - C (upper q)) := by
    change sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot (p q)) =
      (X - C (sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot (p q))) *
      (X - C (sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot (p q)))
    exact monicQuadratic_eq_factored_formula_roots
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hreg.1 hreg.2.1) horder
  have hfixedW : sixNodeCanonicalCubic lam (W q) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam (W q)) := by
    rw [hcanonicalW, hcanonicalNext, henergyEq]
    simpa only [P, Q, C₀] using hfixed
  have hcoprimeW : IsCoprime (sixNodeCanonicalCubic lam (W q))
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q))) := by
    rw [hcanonicalW, hcanonicalNext]
    simpa only [P, Q] using hcoprime
  refine {
    positive := by simpa only [W] using hpositive
    weight_sum := by simpa only [W, hWfixed] using hmass
    regular := hreg
    roots_order := by simpa only [lower, upper] using horder
    recovered_factor := by simpa only [W, lower, upper] using hfactor
    fixed_sheet := by simpa only [W] using hfixedW
    coprime := by simpa only [W] using hcoprimeW
    factor_normal_zero := by simpa only [W] using hnormalW }

/-- Upper-deleted specialization of the normalized coprime endpoint path. -/
theorem exists_sixNodeOneFaceEndpointCoprimePath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      (∀ q, sixNodeOneFaceWeight base alpha pivot (p q) =
        sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q) ∧
      ∀ᶠ q in nhds 0, 0 < q →
        SixNodeOneFaceEndpointCoprimePathPointData
          lam base alpha pivot (p q) := by
  exact exists_sixNodeOneFaceEndpointCoprimePath_of_deletedRoot
    hlam hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hcoprime hK hrs (Or.inr hsigma)

/-- Lower-deleted specialization of the normalized coprime endpoint path. -/
theorem exists_sixNodeOneFaceLowerEndpointCoprimePath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      (∀ q, sixNodeOneFaceWeight base alpha pivot (p q) =
        sixNodeOneFaceEndpointFixedWeightCurve lam base alpha q) ∧
      ∀ᶠ q in nhds 0, 0 < q →
        SixNodeOneFaceEndpointCoprimePathPointData
          lam base alpha pivot (p q) := by
  exact exists_sixNodeOneFaceEndpointCoprimePath_of_deletedRoot
    hlam hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hcoprime hK hrs (Or.inl hrho)

/-- The endpoint coefficient argument only uses a punctured coprime
fixed-sheet path. In particular, the limiting cubic pair itself need not
be coprime. This path form is the common continuation theorem used
at the collision strata. -/
theorem sixNodeOneFace_upperDeleted_endpointCoefficientSigns_of_path
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (p : ℝ → SixNodeOneFaceWeightChartSpace alpha)
    (hpzero : p 0 = sixNodeOneFaceWeightChartOrigin alpha)
    (hpderiv : HasDerivAt p (0, 1) 0)
    (hpsnd : ∀ q, (p q).2 = q)
    (hpdata : ∀ᶠ q in nhds 0, 0 < q →
      SixNodeOneFaceEndpointCoprimePathPointData
        lam base alpha pivot (p q))
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * colonPrimary p) :
    0 < fderiv ℝ colonAmp
          (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      0 < square.upperResidual
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let W : ℝ → Fin 6 → ℝ := fun q ↦
    sixNodeOneFaceWeight base alpha pivot (p q)
  let lower : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q)
  let upper : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q)
  let lowerReg : ℝ → ℝ := fun q ↦
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam (W q))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
        (threeStepWeightEnergy lam (W q)) (lower q) (upper q)
  let upperReg : ℝ → ℝ := fun q ↦
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam (W q))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
        (threeStepWeightEnergy lam (W q)) (lower q) (upper q)
  let unit : ℝ → ℝ := fun q ↦
    sixNodeExplicitUpperEndpointRecoveryUnit alpha lam
      (W q) (lower q) (upper q)
  let a : ℝ → ℝ := fun q ↦ lowerReg q / unit q
  let b : ℝ → ℝ := fun q ↦
    sixNodeLowerRootGapWeight lam (lower q) * upperReg q
  have hpcont : ContinuousAt p 0 := hpderiv.continuousAt
  have hpT : Tendsto p (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hWcont : ContinuousAt W 0 :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous
      |>.continuousAt.comp hpcont
  have hWzero : W 0 = base := by
    simpa only [W, hpzero] using
      sixNodeOneFaceWeight_origin base alpha pivot
  obtain ⟨hlowerA, hupperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hK hrs
  have hlowerCont : ContinuousAt lower 0 := by
    simpa only [lower, Function.comp_def] using
      hlowerA.continuousAt.comp_of_eq hpcont hpzero
  have hupperCont : ContinuousAt upper 0 := by
    simpa only [upper, Function.comp_def] using
      hupperA.continuousAt.comp_of_eq hpcont hpzero
  obtain ⟨hlowerZero, hupperZero⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have hlower0 : lower 0 = rho := by
    simpa only [lower, hpzero] using hlowerZero
  have hupper0 : upper 0 = sigma := by
    simpa only [upper, hpzero] using hupperZero
  have hsigmaMem : sigma ∈ Icc (lam 3) (lam 4) := by
    rw [hsigma]
    rcases halpha with h | h
    · subst alpha
      exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · subst alpha
      exact ⟨hord.2.2.2.1.le, le_rfl⟩
  let sigmaMid : ℝ := (lam 3 + lam 4) / 2
  have hsigmaMid : sigmaMid ∈ Ioo (lam 3) (lam 4) := by
    dsimp only [sigmaMid]
    constructor <;> linarith [hord.2.2.2.1]
  obtain ⟨hPrho, hQrho, _hPMid, _hQMid⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord henergy hfixed hPsign hQsign hrho hsigmaMid
  have hPsigma :
      (sixNodeCanonicalCubic lam base).eval sigma ≠ 0 := by
    rw [hsigma]
    rcases halpha with h | h
    · subst alpha
      exact hPsign.2.2.2.1.ne
    · subst alpha
      exact hPsign.2.2.2.2.1.ne
  have hQsigma :
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam base)).eval sigma ≠ 0 := by
    rw [hsigma]
    rcases halpha with h | h
    · subst alpha
      exact hQsign.2.2.2.1.ne
    · subst alpha
      exact hQsign.2.2.2.2.1.ne
  have hlowerRegCont : ContinuousAt lowerReg 0 := by
    apply continuousAt_sixNodeLowerReturnedNormalRegularized_comp
      hWcont hlowerCont hupperCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy.ne'
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hlower0] using hPrho.ne'
    · simpa only [hWzero, hlower0] using hQrho.ne'
    · simpa only [hlower0, hupper0] using
        sub_ne_zero.mpr hrs.ne'
  have hupperRegCont : ContinuousAt upperReg 0 := by
    apply continuousAt_sixNodeUpperReturnedNormalRegularized_comp
      hWcont hlowerCont hupperCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy.ne'
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hupper0] using hPsigma
    · simpa only [hWzero, hupper0] using hQsigma
    · simpa only [hlower0, hupper0] using
        sub_ne_zero.mpr hrs.ne'
  have hstateCont : ContinuousAt
      (fun q ↦ (W q, (lower q, upper q))) 0 :=
    hWcont.prodMk (hlowerCont.prodMk hupperCont)
  have hstateZero : (W 0, (lower 0, upper 0)) =
      (base, (rho, lam alpha)) := by
    rw [hWzero, hlower0, hupper0, hsigma]
  have hunitCont : ContinuousAt unit 0 := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord halpha hdet hPsign (rho := rho)
    rw [← hstateZero] at houter
    have hcomp := houter.continuousAt.comp
      (f := fun q ↦ (W q, (lower q, upper q))) hstateCont
    change ContinuousAt (fun q ↦
      sixNodeExplicitUpperEndpointRecoveryUnit alpha lam (W q)
        (lower q) (upper q)) 0 at hcomp
    exact hcomp
  have hunit0Pos : 0 < unit 0 := by
    have hpos :=
      sixNodeExplicitUpperEndpointRecoveryUnit_oneFace_base_pos
        hord halpha henergy hPsign hrho
    simpa only [unit, hWzero, hlower0, hupper0, hsigma] using hpos
  have hlowerReg0Pos : 0 < lowerReg 0 := by
    have hpos :=
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_pos
        hord henergy hsigmaMem hrs hPrho hQrho
          (by
            rw [hsigma]
            rcases halpha with h | h
            · subst alpha; exact hPsign.2.2.2.1
            · subst alpha; exact hPsign.2.2.2.2.1)
          (by
            rw [hsigma]
            rcases halpha with h | h
            · subst alpha; exact hQsign.2.2.2.1
            · subst alpha; exact hQsign.2.2.2.2.1)
    simpa only [lowerReg, hWzero, hlower0, hupper0] using hpos
  have hupperReg0Pos : 0 < upperReg 0 := by
    have hpos :=
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_pos
        hord henergy ⟨hrho.1.le, hrho.2.le⟩ hrs hPrho hQrho
          (by
            rw [hsigma]
            rcases halpha with h | h
            · subst alpha; exact hPsign.2.2.2.1
            · subst alpha; exact hPsign.2.2.2.2.1)
          (by
            rw [hsigma]
            rcases halpha with h | h
            · subst alpha; exact hQsign.2.2.2.1
            · subst alpha; exact hQsign.2.2.2.2.1)
    simpa only [upperReg, hWzero, hlower0, hupper0] using hpos
  have haCont : ContinuousAt a 0 := by
    exact hlowerRegCont.div hunitCont hunit0Pos.ne'
  have ha0Pos : 0 < a 0 := by
    exact div_pos hlowerReg0Pos hunit0Pos
  have hbCont : ContinuousAt b 0 := by
    unfold b sixNodeLowerRootGapWeight
    exact ((hlowerCont.sub continuousAt_const).mul
      (continuousAt_const.sub hlowerCont)).mul hupperRegCont
  have hb0Pos : 0 < b 0 := by
    change 0 < sixNodeLowerRootGapWeight lam (lower 0) * upperReg 0
    apply mul_pos
    · rw [hlower0]
      exact sixNodeLowerRootGapWeight_pos hrho
    · exact hupperReg0Pos
  rcases mem_nhds_iff.mp square.lower_square with
    ⟨lowerOpen, hlowerSub, hlowerOpen, horiginLower⟩
  rcases mem_nhds_iff.mp square.upper_square with
    ⟨upperOpen, hupperSub, hupperOpen, horiginUpper⟩
  have hlowerOpenPath : ∀ᶠ q in nhds (0 : ℝ), p q ∈ lowerOpen :=
    hpT.eventually (hlowerOpen.mem_nhds horiginLower)
  have hupperOpenPath : ∀ᶠ q in nhds (0 : ℝ), p q ∈ upperOpen :=
    hpT.eventually (hupperOpen.mem_nhds horiginUpper)
  have hcolonPath := hpT.eventually hcolon
  have hlowerResidualSmooth := hpT.eventually
    (square.lowerResidual_contDiffAt.eventually (by norm_num))
  have hupperResidualSmooth := hpT.eventually
    (square.upperResidual_contDiffAt.eventually (by norm_num))
  have hunitNe : ∀ᶠ q in nhds (0 : ℝ), unit q ≠ 0 := by
    filter_upwards [hunitCont.eventually
      (eventually_gt_nhds hunit0Pos)] with q hq
    exact hq.ne'
  have hlowerFactor : ∀ᶠ q in nhds (0 : ℝ), 0 < q →
      colonAmp (p q) = q * a q := by
    filter_upwards [hpdata, hlowerOpenPath, hcolonPath,
      hlowerResidualSmooth, hunitNe] with
      q hdata hlowerIn hcolonQ hlowerSmooth hunitQ
    intro hq
    have d := hdata hq
    have hsource : sixNodeOneFaceSourceOfWeight
        base alpha pivot hbaseAlpha hap hsum (W q) d.weight_sum = p q := by
      simpa only [W] using
        (sixNodeOneFaceSourceOfWeight_weight_eq_self
          hbaseAlpha hap hsum (p q) (by simpa only [hpsnd q] using hq.le))
    let R : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun x ↦
      1 + sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot x * square.lowerQuad x +
        sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot x * square.lowerCross x
    have hcanonical : ∀ᶠ x in nhds (p q),
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot x =
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot x *
              R x +
            sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot x ^ 2 * square.lowerResidual x := by
      filter_upwards [hlowerOpen.mem_nhds hlowerIn] with x hx
      have hsquare := hlowerSub hx
      dsimp only [R]
      calc
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot x =
            sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot x +
              (sixNodeOneFaceReturnedLowerMovingNormal
                  lam base alpha pivot x -
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot x) := by ring
        _ = _ := by rw [hsquare]; ring
    have hcoefficient :=
      lower_oneFace_squareCoefficient_eq_upperGap_mul_regularized
        (R := R) (Q := square.lowerResidual)
        hord hbaseAlpha hap hsum d.positive d.weight_sum d.fixed_sheet
          d.coprime d.recovered_factor d.roots_order
          (by rw [hsource]; exact hlowerSmooth.continuousAt)
          (by rw [hsource]; exact hcanonical)
    rw [hsource] at hcoefficient
    have hresidual : square.lowerResidual (p q) =
        sixNodeUpperRootGapWeight lam (upper q) * lowerReg q := by
      simpa only [W, lower, upper, lowerReg] using hcoefficient
    have hlowerCurrent : sixNodeOneFaceCurrentLowerMovingNormal
        lam base alpha pivot (p q) = 0 := by
      unfold sixNodeOneFaceCurrentLowerMovingNormal
      rw [d.factor_normal_zero]
      simp
    have hcolonEq : square.lowerResidual (p q) =
        q * colonAmp (p q) := by
      rw [hcolonQ, hpsnd q, hlowerCurrent, zero_mul, add_zero]
    have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord d.positive d.fixed_sheet d.roots_order d.recovered_factor
    have hcubic : ∀ i,
        (sixNodeCanonicalCubic lam (W q)).eval (lam i) ≠ 0 := by
      intro i
      simpa only [W, sixNodeCanonicalCubic_eval] using
        (sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
          hord.injective d.positive d.fixed_sheet i)
    have hrecovery :=
      weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
        halpha hord.injective d.regular.1 d.regular.2.1
          d.recovered_factor hcubic hroots.2
    have hweightAlpha : W q alpha = q ^ 2 := by
      change sixNodeOneFaceWeight base alpha pivot (p q) alpha = q ^ 2
      rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap, hpsnd q]
    have hqRecovery : q ^ 2 =
        sixNodeUpperRootGapWeight lam (upper q) * unit q := by
      rw [← hweightAlpha]
      simpa only [W, upper, lower, unit] using hrecovery
    change colonAmp (p q) = q * (lowerReg q / unit q)
    rw [show q * (lowerReg q / unit q) =
        (q * lowerReg q) / unit q by ring]
    apply (eq_div_iff hunitQ).2
    apply mul_left_cancel₀ hq.ne'
    calc
      q * (colonAmp (p q) * unit q) =
          (q * colonAmp (p q)) * unit q := by ring
      _ = square.lowerResidual (p q) * unit q := by rw [← hcolonEq]
      _ = (sixNodeUpperRootGapWeight lam (upper q) * lowerReg q) *
          unit q := by rw [hresidual]
      _ = (sixNodeUpperRootGapWeight lam (upper q) * unit q) *
          lowerReg q := by ring
      _ = q ^ 2 * lowerReg q := by rw [← hqRecovery]
      _ = q * (q * lowerReg q) := by ring
  have hupperFactor : ∀ᶠ q in nhds (0 : ℝ), 0 < q →
      square.upperResidual (p q) = b q := by
    filter_upwards [hpdata, hupperOpenPath,
      hupperResidualSmooth] with q hdata hupperIn hupperSmooth
    intro hq
    have d := hdata hq
    have hsource : sixNodeOneFaceSourceOfWeight
        base alpha pivot hbaseAlpha hap hsum (W q) d.weight_sum = p q := by
      simpa only [W] using
        (sixNodeOneFaceSourceOfWeight_weight_eq_self
          hbaseAlpha hap hsum (p q) (by simpa only [hpsnd q] using hq.le))
    let R : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun x ↦
      1 + sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot x * square.upperQuad x +
        sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot x * square.upperCross x
    have hcanonical : ∀ᶠ x in nhds (p q),
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot x =
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot x *
              R x +
            sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot x ^ 2 * square.upperResidual x := by
      filter_upwards [hupperOpen.mem_nhds hupperIn] with x hx
      have hsquare := hupperSub hx
      dsimp only [R]
      calc
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot x =
            sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot x +
              (sixNodeOneFaceReturnedUpperMovingNormal
                  lam base alpha pivot x -
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot x) := by ring
        _ = _ := by rw [hsquare]; ring
    have hcoefficient :=
      upper_oneFace_squareCoefficient_eq_lowerGap_mul_regularized
        (R := R) (Q := square.upperResidual)
        hord hbaseAlpha hap hsum d.positive d.weight_sum d.fixed_sheet
          d.coprime d.recovered_factor d.roots_order
          (by rw [hsource]; exact hupperSmooth.continuousAt)
          (by rw [hsource]; exact hcanonical)
    rw [hsource] at hcoefficient
    simpa only [W, lower, upper, upperReg, b] using hcoefficient
  constructor
  · have hcolonDiff : DifferentiableAt ℝ colonAmp
        (sixNodeOneFaceWeightChartOrigin alpha) :=
      hcolonAmp.differentiableAt (by norm_num)
    exact oneFaceColon_vertical_fderiv_pos_of_right_factor_path
      (alpha := alpha) (colonAmp := colonAmp) (p := p) (a := a)
        hcolonDiff hpderiv hpzero haCont ha0Pos hlowerFactor
  · have hleftCont : ContinuousAt
        (fun q ↦ square.upperResidual (p q)) 0 :=
      square.upperResidual_contDiffAt.continuousAt.comp_of_eq hpcont hpzero
    have hzeroEq := oneFace_rightGerm_eq_at_zero
      hleftCont hbCont hupperFactor
    have hbaseEq : square.upperResidual
        (sixNodeOneFaceWeightChartOrigin alpha) = b 0 := by
      simpa only [hpzero] using hzeroEq
    rw [hbaseEq]
    exact hb0Pos

/-- Coprime boundary specialization of the path endpoint theorem. -/
theorem sixNodeOneFace_upperDeleted_coprime_endpointCoefficientSigns
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * colonPrimary p) :
    0 < fderiv ℝ colonAmp
          (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      0 < square.upperResidual
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨p, hpzero, hpderiv, hpsnd, _hweight, hpdata⟩ :=
    exists_sixNodeOneFaceEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hcoprime hK hrs hsigma
  exact sixNodeOneFace_upperDeleted_endpointCoefficientSigns_of_path
    hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hPsign hQsign hrho hK hrs hsigma p hpzero
        hpderiv hpsnd hpdata square hcolonAmp hcolonPrimary hcolon

/-- Reflected transverse product identities supplies both coefficient signs when the lower
recovered root is the deleted endpoint. -/
theorem sixNodeOneFace_lowerDeleted_endpointCoefficientSigns_of_path
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (p : ℝ → SixNodeOneFaceWeightChartSpace alpha)
    (hpzero : p 0 = sixNodeOneFaceWeightChartOrigin alpha)
    (hpderiv : HasDerivAt p (0, 1) 0)
    (hpsnd : ∀ q, (p q).2 = q)
    (hpdata : ∀ᶠ q in nhds 0, 0 < q →
      SixNodeOneFaceEndpointCoprimePathPointData
        lam base alpha pivot (p q))
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * colonPrimary p) :
    0 < fderiv ℝ colonAmp
          (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      0 < square.lowerResidual
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let W : ℝ → Fin 6 → ℝ := fun q ↦
    sixNodeOneFaceWeight base alpha pivot (p q)
  let lower : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q)
  let upper : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q)
  let lowerReg : ℝ → ℝ := fun q ↦
    sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam (W q))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
        (threeStepWeightEnergy lam (W q)) (lower q) (upper q)
  let upperReg : ℝ → ℝ := fun q ↦
    sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
      lam (sixNodeCanonicalCubic lam (W q))
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
        (threeStepWeightEnergy lam (W q)) (lower q) (upper q)
  let unit : ℝ → ℝ := fun q ↦
    sixNodeExplicitLowerEndpointRecoveryUnit alpha lam
      (W q) (lower q) (upper q)
  let a : ℝ → ℝ := fun q ↦ upperReg q / unit q
  let b : ℝ → ℝ := fun q ↦
    sixNodeUpperRootGapWeight lam (upper q) * lowerReg q
  have hpcont : ContinuousAt p 0 := hpderiv.continuousAt
  have hpT : Tendsto p (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hpzero] using hpcont.tendsto
  have hWcont : ContinuousAt W 0 :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).continuous
      |>.continuousAt.comp hpcont
  have hWzero : W 0 = base := by
    simpa only [W, hpzero] using
      sixNodeOneFaceWeight_origin base alpha pivot
  obtain ⟨hlowerA, hupperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hK hrs
  have hlowerCont : ContinuousAt lower 0 := by
    simpa only [lower, Function.comp_def] using
      hlowerA.continuousAt.comp_of_eq hpcont hpzero
  have hupperCont : ContinuousAt upper 0 := by
    simpa only [upper, Function.comp_def] using
      hupperA.continuousAt.comp_of_eq hpcont hpzero
  obtain ⟨hlowerZero, hupperZero⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have hlower0 : lower 0 = rho := by
    simpa only [lower, hpzero] using hlowerZero
  have hupper0 : upper 0 = sigma := by
    simpa only [upper, hpzero] using hupperZero
  have hrhoMem : rho ∈ Icc (lam 1) (lam 2) := by
    rw [hrho]
    rcases halpha with h | h
    · subst alpha
      exact ⟨le_rfl, hord.2.1.le⟩
    · subst alpha
      exact ⟨hord.2.1.le, le_rfl⟩
  let rhoMid : ℝ := (lam 1 + lam 2) / 2
  have hrhoMid : rhoMid ∈ Ioo (lam 1) (lam 2) := by
    dsimp only [rhoMid]
    constructor <;> linarith [hord.2.1]
  obtain ⟨hPMid, hQMid, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord henergy hfixed hPsign hQsign hrhoMid hsigma
  have hPrho : 0 < (sixNodeCanonicalCubic lam base).eval rho := by
    rw [hrho]
    rcases halpha with h | h
    · subst alpha
      exact hPsign.2.1
    · subst alpha
      exact hPsign.2.2.1
  have hQrho : 0 < (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval rho := by
    rw [hrho]
    rcases halpha with h | h
    · subst alpha
      exact hQsign.2.1
    · subst alpha
      exact hQsign.2.2.1
  have hlowerRegCont : ContinuousAt lowerReg 0 := by
    apply continuousAt_sixNodeLowerReturnedNormalRegularized_comp
      hWcont hlowerCont hupperCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy.ne'
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hlower0] using hPrho.ne'
    · simpa only [hWzero, hlower0] using hQrho.ne'
    · simpa only [hlower0, hupper0] using
        sub_ne_zero.mpr hrs.ne'
  have hupperRegCont : ContinuousAt upperReg 0 := by
    apply continuousAt_sixNodeUpperReturnedNormalRegularized_comp
      hWcont hlowerCont hupperCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy.ne'
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hupper0] using hPsigma.ne
    · simpa only [hWzero, hupper0] using hQsigma.ne
    · simpa only [hlower0, hupper0] using
        sub_ne_zero.mpr hrs.ne'
  have hstateCont : ContinuousAt
      (fun q ↦ (W q, (lower q, upper q))) 0 :=
    hWcont.prodMk (hlowerCont.prodMk hupperCont)
  have hstateZero : (W 0, (lower 0, upper 0)) =
      (base, (lam alpha, sigma)) := by
    rw [hWzero, hlower0, hupper0, hrho]
  have hunitCont : ContinuousAt unit 0 := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord halpha hdet hPsign (sigma := sigma)
    rw [← hstateZero] at houter
    have hcomp := houter.continuousAt.comp
      (f := fun q ↦ (W q, (lower q, upper q))) hstateCont
    change ContinuousAt (fun q ↦
      sixNodeExplicitLowerEndpointRecoveryUnit alpha lam (W q)
        (lower q) (upper q)) 0 at hcomp
    exact hcomp
  have hunit0Pos : 0 < unit 0 := by
    have hpos :=
      sixNodeExplicitLowerEndpointRecoveryUnit_oneFace_base_pos
        hord halpha henergy hPsign hsigma
    simpa only [unit, hWzero, hlower0, hupper0, hrho] using hpos
  have hlowerReg0Pos : 0 < lowerReg 0 := by
    have hpos :=
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient_pos
        hord henergy ⟨hsigma.1.le, hsigma.2.le⟩ hrs hPrho hQrho
          hPsigma hQsigma
    simpa only [lowerReg, hWzero, hlower0, hupper0] using hpos
  have hupperReg0Pos : 0 < upperReg 0 := by
    have hpos :=
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient_pos
        hord henergy hrhoMem hrs hPrho hQrho hPsigma hQsigma
    simpa only [upperReg, hWzero, hlower0, hupper0] using hpos
  have haCont : ContinuousAt a 0 := by
    exact hupperRegCont.div hunitCont hunit0Pos.ne'
  have ha0Pos : 0 < a 0 := by
    exact div_pos hupperReg0Pos hunit0Pos
  have hbCont : ContinuousAt b 0 := by
    unfold b sixNodeUpperRootGapWeight
    exact ((hupperCont.sub continuousAt_const).mul
      (continuousAt_const.sub hupperCont)).mul hlowerRegCont
  have hb0Pos : 0 < b 0 := by
    change 0 < sixNodeUpperRootGapWeight lam (upper 0) * lowerReg 0
    apply mul_pos
    · rw [hupper0]
      exact sixNodeUpperRootGapWeight_pos hsigma
    · exact hlowerReg0Pos
  rcases mem_nhds_iff.mp square.lower_square with
    ⟨lowerOpen, hlowerSub, hlowerOpen, horiginLower⟩
  rcases mem_nhds_iff.mp square.upper_square with
    ⟨upperOpen, hupperSub, hupperOpen, horiginUpper⟩
  have hlowerOpenPath : ∀ᶠ q in nhds (0 : ℝ), p q ∈ lowerOpen :=
    hpT.eventually (hlowerOpen.mem_nhds horiginLower)
  have hupperOpenPath : ∀ᶠ q in nhds (0 : ℝ), p q ∈ upperOpen :=
    hpT.eventually (hupperOpen.mem_nhds horiginUpper)
  have hcolonPath := hpT.eventually hcolon
  have hlowerResidualSmooth := hpT.eventually
    (square.lowerResidual_contDiffAt.eventually (by norm_num))
  have hupperResidualSmooth := hpT.eventually
    (square.upperResidual_contDiffAt.eventually (by norm_num))
  have hunitNe : ∀ᶠ q in nhds (0 : ℝ), unit q ≠ 0 := by
    filter_upwards [hunitCont.eventually
      (eventually_gt_nhds hunit0Pos)] with q hq
    exact hq.ne'
  have hupperFactor : ∀ᶠ q in nhds (0 : ℝ), 0 < q →
      colonAmp (p q) = q * a q := by
    filter_upwards [hpdata, hupperOpenPath, hcolonPath,
      hupperResidualSmooth, hunitNe] with
      q hdata hupperIn hcolonQ hupperSmooth hunitQ
    intro hq
    have d := hdata hq
    have hsource : sixNodeOneFaceSourceOfWeight
        base alpha pivot hbaseAlpha hap hsum (W q) d.weight_sum = p q := by
      simpa only [W] using
        (sixNodeOneFaceSourceOfWeight_weight_eq_self
          hbaseAlpha hap hsum (p q) (by simpa only [hpsnd q] using hq.le))
    let R : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun x ↦
      1 + sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot x * square.upperQuad x +
        sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot x * square.upperCross x
    have hcanonical : ∀ᶠ x in nhds (p q),
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot x =
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot x *
              R x +
            sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot x ^ 2 * square.upperResidual x := by
      filter_upwards [hupperOpen.mem_nhds hupperIn] with x hx
      have hsquare := hupperSub hx
      dsimp only [R]
      calc
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot x =
            sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot x +
              (sixNodeOneFaceReturnedUpperMovingNormal
                  lam base alpha pivot x -
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot x) := by ring
        _ = _ := by rw [hsquare]; ring
    have hcoefficient :=
      upper_oneFace_squareCoefficient_eq_lowerGap_mul_regularized
        (R := R) (Q := square.upperResidual)
        hord hbaseAlpha hap hsum d.positive d.weight_sum d.fixed_sheet
          d.coprime d.recovered_factor d.roots_order
          (by rw [hsource]; exact hupperSmooth.continuousAt)
          (by rw [hsource]; exact hcanonical)
    rw [hsource] at hcoefficient
    have hresidual : square.upperResidual (p q) =
        sixNodeLowerRootGapWeight lam (lower q) * upperReg q := by
      simpa only [W, lower, upper, upperReg] using hcoefficient
    have hupperCurrent : sixNodeOneFaceCurrentUpperMovingNormal
        lam base alpha pivot (p q) = 0 := by
      unfold sixNodeOneFaceCurrentUpperMovingNormal
      rw [d.factor_normal_zero]
      simp
    have hcolonEq : square.upperResidual (p q) =
        q * colonAmp (p q) := by
      rw [hcolonQ, hpsnd q, hupperCurrent, zero_mul, add_zero]
    have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord d.positive d.fixed_sheet d.roots_order d.recovered_factor
    have hcubic : ∀ i,
        (sixNodeCanonicalCubic lam (W q)).eval (lam i) ≠ 0 := by
      intro i
      simpa only [W, sixNodeCanonicalCubic_eval] using
        (sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
          hord.injective d.positive d.fixed_sheet i)
    have hrecovery :=
      weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
        halpha hord.injective d.regular.1 d.regular.2.1
          d.recovered_factor hcubic hroots.1
    have hweightAlpha : W q alpha = q ^ 2 := by
      change sixNodeOneFaceWeight base alpha pivot (p q) alpha = q ^ 2
      rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap, hpsnd q]
    have hqRecovery : q ^ 2 =
        sixNodeLowerRootGapWeight lam (lower q) * unit q := by
      rw [← hweightAlpha]
      simpa only [W, upper, lower, unit] using hrecovery
    change colonAmp (p q) = q * (upperReg q / unit q)
    rw [show q * (upperReg q / unit q) =
        (q * upperReg q) / unit q by ring]
    apply (eq_div_iff hunitQ).2
    apply mul_left_cancel₀ hq.ne'
    calc
      q * (colonAmp (p q) * unit q) =
          (q * colonAmp (p q)) * unit q := by ring
      _ = square.upperResidual (p q) * unit q := by rw [← hcolonEq]
      _ = (sixNodeLowerRootGapWeight lam (lower q) * upperReg q) *
          unit q := by rw [hresidual]
      _ = (sixNodeLowerRootGapWeight lam (lower q) * unit q) *
          upperReg q := by ring
      _ = q ^ 2 * upperReg q := by rw [← hqRecovery]
      _ = q * (q * upperReg q) := by ring
  have hlowerFactor : ∀ᶠ q in nhds (0 : ℝ), 0 < q →
      square.lowerResidual (p q) = b q := by
    filter_upwards [hpdata, hlowerOpenPath,
      hlowerResidualSmooth] with q hdata hlowerIn hlowerSmooth
    intro hq
    have d := hdata hq
    have hsource : sixNodeOneFaceSourceOfWeight
        base alpha pivot hbaseAlpha hap hsum (W q) d.weight_sum = p q := by
      simpa only [W] using
        (sixNodeOneFaceSourceOfWeight_weight_eq_self
          hbaseAlpha hap hsum (p q) (by simpa only [hpsnd q] using hq.le))
    let R : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun x ↦
      1 + sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot x * square.lowerQuad x +
        sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot x * square.lowerCross x
    have hcanonical : ∀ᶠ x in nhds (p q),
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot x =
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot x *
              R x +
            sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot x ^ 2 * square.lowerResidual x := by
      filter_upwards [hlowerOpen.mem_nhds hlowerIn] with x hx
      have hsquare := hlowerSub hx
      dsimp only [R]
      calc
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot x =
            sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot x +
              (sixNodeOneFaceReturnedLowerMovingNormal
                  lam base alpha pivot x -
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot x) := by ring
        _ = _ := by rw [hsquare]; ring
    have hcoefficient :=
      lower_oneFace_squareCoefficient_eq_upperGap_mul_regularized
        (R := R) (Q := square.lowerResidual)
        hord hbaseAlpha hap hsum d.positive d.weight_sum d.fixed_sheet
          d.coprime d.recovered_factor d.roots_order
          (by rw [hsource]; exact hlowerSmooth.continuousAt)
          (by rw [hsource]; exact hcanonical)
    rw [hsource] at hcoefficient
    simpa only [W, lower, upper, lowerReg, b] using hcoefficient
  constructor
  · have hcolonDiff : DifferentiableAt ℝ colonAmp
        (sixNodeOneFaceWeightChartOrigin alpha) :=
      hcolonAmp.differentiableAt (by norm_num)
    exact oneFaceColon_vertical_fderiv_pos_of_right_factor_path
      (alpha := alpha) (colonAmp := colonAmp) (p := p) (a := a)
        hcolonDiff hpderiv hpzero haCont ha0Pos hupperFactor
  · have hleftCont : ContinuousAt
        (fun q ↦ square.lowerResidual (p q)) 0 :=
      square.lowerResidual_contDiffAt.continuousAt.comp_of_eq hpcont hpzero
    have hzeroEq := oneFace_rightGerm_eq_at_zero
      hleftCont hbCont hlowerFactor
    have hbaseEq : square.lowerResidual
        (sixNodeOneFaceWeightChartOrigin alpha) = b 0 := by
      simpa only [hpzero] using hzeroEq
    rw [hbaseEq]
    exact hb0Pos

/-- Coprime boundary specialization of the reflected path endpoint
theorem. -/
theorem sixNodeOneFace_lowerDeleted_coprime_endpointCoefficientSigns
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    {rho sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot)
    {colonAmp colonPrimary : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * colonPrimary p) :
    0 < fderiv ℝ colonAmp
          (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) ∧
      0 < square.lowerResidual
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨p, hpzero, hpderiv, hpsnd, _hweight, hpdata⟩ :=
    exists_sixNodeOneFaceLowerEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hcoprime hK hrs hrho
  exact sixNodeOneFace_lowerDeleted_endpointCoefficientSigns_of_path
    hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hPsign hQsign hsigma hK hrs hrho p hpzero
        hpderiv hpsnd hpdata square hcolonAmp hcolonPrimary hcolon

end

end ProofProject
