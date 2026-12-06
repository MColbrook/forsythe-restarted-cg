module

public import ProofProject.ThreeStepDynamics
public import ProofProject.FiveNodeHermite

@[expose] public section


/-!
# Exact algebra for the restart-three five-node neutral cocycle

This module treats the identities in which do not use Taylor estimates or signed analytic charts.

We use the full squared spectral weights rather than renormalising the
five-node core. With this convention the common core-normalisation term in
disappears exactly: every squared weight is multiplied by the square
of the same two-block multiplier evaluated at its own spectral node.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The exact signed two-block multiplier `P(t) Q(t) / sqrt(H₀ H₁)`. -/
def threeStepTwoBlockMultiplier
    (lam y z : ι → ℝ) (t : ℝ) : ℝ :=
  threeStepBlockProduct lam y z t /
    Real.sqrt (threeStepEnergy lam y * threeStepEnergy lam z)

/-- Coordinate form of the exact restart-three two-block return. -/
theorem threeStep_twoBlock_eq_multiplier_mul
    {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) (i : ι) :
    u i = threeStepTwoBlockMultiplier lam y z (lam i) * y i := by
  have hH : 0 < threeStepEnergy lam y :=
    isThreeStepSpectralBlock_energy_pos hyz
  have hJ : 0 < threeStepEnergy lam z :=
    isThreeStepSpectralBlock_energy_pos hzu
  rw [threeStep_two_block_recurrence hyz hzu i]
  unfold threeStepTwoBlockMultiplier
  field_simp [(Real.sqrt_pos.2 (mul_pos hH hJ)).ne']

/-- Squared-weight form of the exact restart-three two-block return. -/
theorem threeStep_twoBlock_spectralWeight_eq
    {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) (i : ι) :
    spectralWeight u i =
      threeStepTwoBlockMultiplier lam y z (lam i) ^ 2 *
        spectralWeight y i := by
  unfold spectralWeight
  rw [threeStep_twoBlock_eq_multiplier_mul hyz hzu i]
  ring

/-- Exact logarithmic increment of one positive squared spectral weight. -/
theorem log_spectralWeight_threeStep_twoBlock_increment
    {lam y z u : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u) (i : ι)
    (hw : 0 < spectralWeight y i)
    (hM : threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0) :
    Real.log (spectralWeight u i) - Real.log (spectralWeight y i) =
      2 * Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| := by
  have hM2 : 0 < threeStepTwoBlockMultiplier lam y z (lam i) ^ 2 :=
    sq_pos_of_ne_zero hM
  rw [threeStep_twoBlock_spectralWeight_eq hyz hzu i,
    Real.log_mul hM2.ne' hw.ne', Real.log_pow, ← Real.log_abs]
  ring

/-- A logarithmic cocycle formed from one external weight and finitely many
core weights.  In the five-node application `S` is the retained core and
`beta` contains the five Lagrange cardinal values. -/
def threeStepWeightedLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι) (beta : ι → ℝ) : ℝ :=
  Real.log (w external) +
    ∑ i ∈ S, beta i * Real.log (w i)

/-- Exact five-node estimates-type increment using full spectral weights. No separately
normalised-core `S / S⁺` term occurs with this convention. -/
theorem threeStepWeightedLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {beta : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0) :
    threeStepWeightedLogCocycle (spectralWeight u) external S beta -
        threeStepWeightedLogCocycle (spectralWeight y) external S beta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| := by
  have hExternal := log_spectralWeight_threeStep_twoBlock_increment
    hyz hzu external hwExternal hMExternal
  have hCore (i : ι) (hi : i ∈ S) :=
    log_spectralWeight_threeStep_twoBlock_increment
      hyz hzu i (hwCore i hi) (hMCore i hi)
  unfold threeStepWeightedLogCocycle
  have hsumDiff :
      (∑ i ∈ S, beta i * Real.log (spectralWeight u i)) -
          ∑ i ∈ S, beta i * Real.log (spectralWeight y i) =
        ∑ i ∈ S, beta i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum :
      (∑ i ∈ S, beta i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i))) =
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hCore i hi]
    ring
  calc
    Real.log (spectralWeight u external) +
          (∑ i ∈ S, beta i * Real.log (spectralWeight u i)) -
        (Real.log (spectralWeight y external) +
          ∑ i ∈ S, beta i * Real.log (spectralWeight y i)) =
        (Real.log (spectralWeight u external) -
          Real.log (spectralWeight y external)) +
          ((∑ i ∈ S, beta i * Real.log (spectralWeight u i)) -
            ∑ i ∈ S, beta i * Real.log (spectralWeight y i)) := by ring
    _ = (Real.log (spectralWeight u external) -
          Real.log (spectralWeight y external)) +
        ∑ i ∈ S, beta i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i)) := by rw [hsumDiff]
    _ = 2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| := by
      rw [hExternal, hsum]

/-- The distinct-root five-node scalar, written additively.  The extra term
is the logarithm of the gap factor `|alpha - theta| ^ betaAlpha`. -/
def fiveNodeDistinctLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι) (beta : ι → ℝ)
    (betaAlpha alpha theta : ℝ) : ℝ :=
  threeStepWeightedLogCocycle w external S beta +
    betaAlpha * Real.log |alpha - theta|

/-- Exact increment of the distinct-root cocycle before any Taylor
expansion. -/
theorem fiveNodeDistinctLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {beta : ι → ℝ} {betaAlpha alpha theta thetaPlus : ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0) :
    fiveNodeDistinctLogCocycle (spectralWeight u) external S beta
          betaAlpha alpha thetaPlus -
        fiveNodeDistinctLogCocycle (spectralWeight y) external S beta
          betaAlpha alpha theta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        betaAlpha *
          (Real.log |alpha - thetaPlus| - Real.log |alpha - theta|) := by
  have hbase := threeStepWeightedLogCocycle_increment
    (beta := beta) hyz hzu hwExternal hwCore hMExternal hMCore
  unfold fiveNodeDistinctLogCocycle
  calc
    threeStepWeightedLogCocycle (spectralWeight u) external S beta +
          betaAlpha * Real.log |alpha - thetaPlus| -
        (threeStepWeightedLogCocycle (spectralWeight y) external S beta +
          betaAlpha * Real.log |alpha - theta|) =
        (threeStepWeightedLogCocycle (spectralWeight u) external S beta -
          threeStepWeightedLogCocycle (spectralWeight y) external S beta) +
          betaAlpha *
            (Real.log |alpha - thetaPlus| - Real.log |alpha - theta|) := by ring
    _ = 2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        betaAlpha *
          (Real.log |alpha - thetaPlus| - Real.log |alpha - theta|) := by
      rw [hbase]

/-- The confluent scalar, written additively. The exponential
correction becomes the rational term `kappa / (c - theta)`. -/
def fiveNodeConfluentLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι) (hermiteCoeff : ι → ℝ)
    (kappa c theta : ℝ) : ℝ :=
  threeStepWeightedLogCocycle w external S hermiteCoeff +
    kappa / (c - theta)

/-- Exact increment of the confluent cocycle before the Hermite interpolation
and Taylor cancellation are applied. -/
theorem fiveNodeConfluentLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {hermiteCoeff : ι → ℝ} {kappa c theta thetaPlus : ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0) :
    fiveNodeConfluentLogCocycle (spectralWeight u) external S hermiteCoeff
          kappa c thetaPlus -
        fiveNodeConfluentLogCocycle (spectralWeight y) external S hermiteCoeff
          kappa c theta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, hermiteCoeff i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        (kappa / (c - thetaPlus) - kappa / (c - theta)) := by
  have hbase := threeStepWeightedLogCocycle_increment
    (beta := hermiteCoeff) hyz hzu hwExternal hwCore hMExternal hMCore
  unfold fiveNodeConfluentLogCocycle
  calc
    threeStepWeightedLogCocycle (spectralWeight u) external S hermiteCoeff +
          kappa / (c - thetaPlus) -
        (threeStepWeightedLogCocycle (spectralWeight y) external S hermiteCoeff +
          kappa / (c - theta)) =
        (threeStepWeightedLogCocycle (spectralWeight u) external S hermiteCoeff -
          threeStepWeightedLogCocycle (spectralWeight y) external S hermiteCoeff) +
          (kappa / (c - thetaPlus) - kappa / (c - theta)) := by ring
    _ = 2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, hermiteCoeff i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        (kappa / (c - thetaPlus) - kappa / (c - theta)) := by
      rw [hbase]

section SixNodeLagrange

/-- Lagrange cardinal value at `h` for six distinct completion roots. -/
def sixNodeLagrangeCoeff
    (roots : Fin 6 → ℝ) (h : ℝ) (i : Fin 6) : ℝ :=
  (Lagrange.basis Finset.univ roots i).eval h

/-- Degree-at-most-five interpolation at the neutral node. -/
theorem sixNode_lagrange_eval
    {roots : Fin 6 → ℝ} (hroots : Function.Injective roots)
    {f : Polynomial ℝ} (hf : f.degree < (6 : WithBot ℕ)) (h : ℝ) :
    f.eval h = ∑ i : Fin 6,
      sixNodeLagrangeCoeff roots h i * f.eval (roots i) := by
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 6))) (v := roots)
    hroots.injOn (by simpa using hf)
  calc
    f.eval h =
        (Lagrange.interpolate Finset.univ roots
          (fun i ↦ f.eval (roots i))).eval h := by rw [← hinterp]
    _ = ∑ i : Fin 6,
        sixNodeLagrangeCoeff roots h i * f.eval (roots i) := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [sixNodeLagrangeCoeff, mul_comm]

/-- Under neutrality `D(h) = -2 C`, the six-node Lagrange cardinal has the
explicit derivative formula. -/
theorem sixNodeLagrangeCoeff_eq_neutral_derivative
    {roots : Fin 6 → ℝ} {C h : ℝ} (i : Fin 6)
    (hh : (Lagrange.nodal Finset.univ roots).eval h = -2 * C)
    (hhi : h ≠ roots i) :
    sixNodeLagrangeCoeff roots h i =
      2 * C /
        ((Lagrange.nodal Finset.univ roots).derivative.eval (roots i) *
          (roots i - h)) := by
  unfold sixNodeLagrangeCoeff
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) hhi, hh,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  have hsub : h - roots i ≠ 0 := sub_ne_zero.mpr hhi
  have hsub' : roots i - h ≠ 0 := sub_ne_zero.mpr hhi.symm
  field_simp [hsub, hsub']
  ring

/-- The explicit neutral-cardinal version of the five-node estimates. -/
theorem sixNode_neutral_lagrange_eval
    {roots : Fin 6 → ℝ} (hroots : Function.Injective roots)
    {C h : ℝ}
    (hh : (Lagrange.nodal Finset.univ roots).eval h = -2 * C)
    (hhi : ∀ i, h ≠ roots i)
    {f : Polynomial ℝ} (hf : f.degree < (6 : WithBot ℕ)) :
    f.eval h = ∑ i : Fin 6,
      (2 * C /
        ((Lagrange.nodal Finset.univ roots).derivative.eval (roots i) *
          (roots i - h))) * f.eval (roots i) := by
  rw [sixNode_lagrange_eval hroots hf h]
  apply Finset.sum_congr rfl
  intro i _
  rw [sixNodeLagrangeCoeff_eq_neutral_derivative i hh (hhi i)]

end SixNodeLagrange

/-- Neutrality on two nodes on opposite sides of `alpha` cancels the
transverse first-order coefficient. -/
theorem fiveNode_neutral_pair_transverse_cancel
    {C alpha hMinus hPlus dMinus dPlus : ℝ}
    (hMinusNeutral : dMinus * (hMinus - alpha) = -2 * C)
    (hPlusNeutral : dPlus * (hPlus - alpha) = -2 * C) :
    (alpha - hMinus) * dMinus + (hPlus - alpha) * dPlus = 0 := by
  calc
    (alpha - hMinus) * dMinus + (hPlus - alpha) * dPlus =
        -(dMinus * (hMinus - alpha)) + dPlus * (hPlus - alpha) := by ring
    _ = 0 := by rw [hMinusNeutral, hPlusNeutral]; ring

/-- Common-denominator identity in the proof of the five-node estimates. -/
theorem fiveNode_neutral_pair_fraction
    {alpha hMinus hPlus j : ℝ}
    (hjm : j ≠ hMinus) (hjp : j ≠ hPlus) :
    (alpha - hMinus) / (j - hMinus) +
        (hPlus - alpha) / (j - hPlus) =
      (hPlus - hMinus) * (j - alpha) /
        ((j - hMinus) * (j - hPlus)) := by
  field_simp [sub_ne_zero.mpr hjm, sub_ne_zero.mpr hjp]
  ring

/-- The simplified paired endpoint exponent in the five-node estimates. -/
def fiveNodePairedEndpointExponent
    (C dJ j hMinus hPlus : ℝ) : ℝ :=
  2 * C * (hPlus - hMinus) /
    (dJ * (j - hMinus) * (j - hPlus))

/-- Full algebraic reduction of the paired endpoint exponent. -/
theorem fiveNode_neutral_pair_endpoint_exponent
    {C dJ alpha hMinus hPlus j : ℝ}
    (hdJ : dJ ≠ 0) (hja : j ≠ alpha)
    (hjm : j ≠ hMinus) (hjp : j ≠ hPlus) :
    (2 * C / (dJ * (j - alpha))) *
        ((alpha - hMinus) / (j - hMinus) +
          (hPlus - alpha) / (j - hPlus)) =
      fiveNodePairedEndpointExponent C dJ j hMinus hPlus := by
  rw [fiveNode_neutral_pair_fraction hjm hjp]
  unfold fiveNodePairedEndpointExponent
  field_simp [hdJ, sub_ne_zero.mpr hja, sub_ne_zero.mpr hjm,
    sub_ne_zero.mpr hjp]

/-- Between the paired neutral nodes, a positive derivative gives a negative
paired endpoint exponent. -/
theorem fiveNodePairedEndpointExponent_neg_of_derivative_pos
    {C dJ j hMinus hPlus : ℝ}
    (hC : 0 < C) (hdJ : 0 < dJ) (hmj : hMinus < j)
    (hjp : j < hPlus) :
    fiveNodePairedEndpointExponent C dJ j hMinus hPlus < 0 := by
  unfold fiveNodePairedEndpointExponent
  exact div_neg_of_pos_of_neg
    (mul_pos (mul_pos (by positivity) hC) (sub_pos.mpr (hmj.trans hjp)))
    (mul_neg_of_pos_of_neg
      (mul_pos hdJ (sub_pos.mpr hmj)) (sub_neg.mpr hjp))

/-- Between the paired neutral nodes, a negative derivative gives a positive
paired endpoint exponent. -/
theorem fiveNodePairedEndpointExponent_pos_of_derivative_neg
    {C dJ j hMinus hPlus : ℝ}
    (hC : 0 < C) (hdJ : dJ < 0) (hmj : hMinus < j)
    (hjp : j < hPlus) :
    0 < fiveNodePairedEndpointExponent C dJ j hMinus hPlus := by
  unfold fiveNodePairedEndpointExponent
  exact div_pos
    (mul_pos (mul_pos (by positivity) hC) (sub_pos.mpr (hmj.trans hjp)))
    (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos hdJ (sub_pos.mpr hmj)) (sub_neg.mpr hjp))

/-- One distinct-root endpoint exponent, in terms of the derivative of the
degree-six completion polynomial. -/
def fiveNodeEndpointExponent
    (C dCompletion j h : ℝ) : ℝ :=
  2 * C / (dCompletion * (j - h))

theorem fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
    {C dCompletion j h : ℝ}
    (hC : 0 < C) (hd : 0 < dCompletion) (hhj : h < j) :
    0 < fiveNodeEndpointExponent C dCompletion j h := by
  unfold fiveNodeEndpointExponent
  exact div_pos (by positivity) (mul_pos hd (sub_pos.mpr hhj))

theorem fiveNodeEndpointExponent_neg_of_derivative_pos_of_lt_h
    {C dCompletion j h : ℝ}
    (hC : 0 < C) (hd : 0 < dCompletion) (hjh : j < h) :
    fiveNodeEndpointExponent C dCompletion j h < 0 := by
  unfold fiveNodeEndpointExponent
  exact div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg hd (sub_neg.mpr hjh))

theorem fiveNodeEndpointExponent_neg_of_derivative_neg_of_h_lt
    {C dCompletion j h : ℝ}
    (hC : 0 < C) (hd : dCompletion < 0) (hhj : h < j) :
    fiveNodeEndpointExponent C dCompletion j h < 0 := by
  unfold fiveNodeEndpointExponent
  exact div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos hd (sub_pos.mpr hhj))

theorem fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
    {C dCompletion j h : ℝ}
    (hC : 0 < C) (hd : dCompletion < 0) (hjh : j < h) :
    0 < fiveNodeEndpointExponent C dCompletion j h := by
  unfold fiveNodeEndpointExponent
  exact div_pos (by positivity)
    (mul_pos_of_neg_of_neg hd (sub_neg.mpr hjh))

end

end ProofProject
