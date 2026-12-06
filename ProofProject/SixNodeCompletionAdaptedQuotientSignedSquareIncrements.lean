module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEnergy
public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicEllIncrement

@[expose] public section


/-!
# Exact-scale squared-amplitude increments on the exceptional faces

The dynamic expansion already controls the omitted endpoint mass,
which is the square of the corresponding signed chart amplitude. This file
keeps that control at the exact parameter scale instead of weakening
it to an unweighted linear bound.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Scalar form of the exact implication. If
`v⁺ - v = v * ell * q + R`, with `R = O(v*d*|a| + T)`, then the squared
amplitude `v` changes at the parameter scale `d*|a| + v*|q| + T`. -/
theorem abs_exceptional_omittedMassIncrement_le_parameterScale_of_remainder
    {v vPlus ell d a q T Cr L : ℝ}
    (hv : 0 ≤ v) (hvOne : v ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hCr : 0 ≤ Cr) (hL : 0 ≤ L) (hell : |ell| ≤ L)
    (hremainder : |vPlus - v - v * ell * q| ≤
      Cr * (v * d * |a| + T)) :
    |vPlus - v| ≤
      (L + Cr) * (d * |a| + v * |q| + T) := by
  let S := d * |a| + v * |q| + T
  have hdAbs : 0 ≤ d * |a| := mul_nonneg hd (abs_nonneg _)
  have hvAbs : 0 ≤ v * |q| := mul_nonneg hv (abs_nonneg _)
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity
  have hvda : v * d * |a| ≤ d * |a| := by
    calc
      v * d * |a| ≤ 1 * d * |a| := by gcongr
      _ = d * |a| := by ring
  have hsource : v * d * |a| + T ≤ S := by
    dsimp only [S]
    linarith
  have hlinear : |v * ell * q| ≤ L * S := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv]
    calc
      v * |ell| * |q| ≤ v * L * |q| := by gcongr
      _ = L * (v * |q|) := by ring
      _ ≤ L * S := by
        apply mul_le_mul_of_nonneg_left _ hL
        dsimp only [S]
        linarith
  have hrem : |vPlus - v - v * ell * q| ≤ Cr * S :=
    hremainder.trans (mul_le_mul_of_nonneg_left hsource hCr)
  calc
    |vPlus - v| = |v * ell * q + (vPlus - v - v * ell * q)| := by
      congr 1
      ring
    _ ≤ |v * ell * q| + |vPlus - v - v * ell * q| := abs_add_le _ _
    _ ≤ L * S + Cr * S := add_le_add hlinear hrem
    _ = (L + Cr) * (d * |a| + v * |q| + T) := by
      dsimp only [S]
      ring

/-- The upper omitted endpoint mass--the square of the upper signed chart
amplitude--has an increment bounded by the exact upper scale. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalOmittedMassIncrement_le_AdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Cr, hCr, hrem⟩ :=
    factorData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_upperExceptionalDynamicEnergySlope
    hlam hblock completion hcard hsigma
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  let Cv := L + Cr
  have hCv : 0 ≤ Cv := add_nonneg hL hCr
  refine ⟨Cv, hCv, ?_⟩
  filter_upwards [hrem, hell] with n hremn helln
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let ell := sixNodeUpperExceptionalDynamicEnergySlope
    hlam completion hcard factorData n
  let d := sixNodeUpperExceptionalPivotDissipation
    (orderedCompletionSpectrum hlam completion hcard) rho n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let T := sixNodeUpperExceptionalTailEnergy
    hlam completion hcard N factorData n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 4)
  have hd : 0 ≤ d := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have h := abs_exceptional_omittedMassIncrement_le_parameterScale_of_remainder
    (v := v) (vPlus := vPlus) (ell := ell) (d := d) (a := a)
    (q := q) (T := T) (Cr := Cr) (L := L)
    hv hvOne hd hT hCr hL (by simpa only [ell] using helln)
    (by
      simpa only [sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder,
        vPlus, v, ell, d, a, q, T] using hremn)
  simpa only [vPlus, v, d, a, q, T, Cv,
    sixNodeUpperExceptionalAdaptedQuotientParameterScale] using h

/-- Reflected exact-scale increment for the lower omitted endpoint mass. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalOmittedMassIncrement_le_AdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam completion hcard N factorData n := by
  obtain ⟨Cr, hCr, hrem⟩ :=
    factorData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
      hlam hblock hnonzero completion hcard
  have hellT := factorData.tendsto_lowerExceptionalDynamicEnergySlope
    hlam hblock completion hcard hrho
  obtain ⟨L, hL, hell⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellT
  let Cv := L + Cr
  have hCv : 0 ≤ Cv := add_nonneg hL hCr
  refine ⟨Cv, hCv, ?_⟩
  filter_upwards [hrem, hell] with n hremn helln
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let ell := sixNodeLowerExceptionalDynamicEnergySlope
    hlam completion hcard factorData n
  let d := sixNodeLowerExceptionalPivotDissipation
    (orderedCompletionSpectrum hlam completion hcard) sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let T := sixNodeLowerExceptionalTailEnergy
    hlam completion hcard N factorData n
  have hv : 0 ≤ v := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have hvOne : v ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 1)
  have hd : 0 ≤ d := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have h := abs_exceptional_omittedMassIncrement_le_parameterScale_of_remainder
    (v := v) (vPlus := vPlus) (ell := ell) (d := d) (a := a)
    (q := q) (T := T) (Cr := Cr) (L := L)
    hv hvOne hd hT hCr hL (by simpa only [ell] using helln)
    (by
      simpa only [sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder,
        vPlus, v, ell, d, a, q, T] using hremn)
  simpa only [vPlus, v, d, a, q, T, Cv,
    sixNodeLowerExceptionalAdaptedQuotientParameterScale] using h

end

end ProofProject
