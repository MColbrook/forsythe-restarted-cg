module

public import ProofProject.FiveNodeMultiplierSignedChart
public import ProofProject.ThreeStepCoefficientConvergence
public import ProofProject.ThreeStepCompletionPseudoOrbitChord

@[expose] public section


/-!
# The actual coefficient tail and moving factor-root sequences

This module separates the algebraic root-selection question from
the sequence estimates.  The two actual orbit cubics and their exact signed
normalising scale form a finite-dimensional coefficient sequence.  Its
chords are absolutely summable.  Consequently every locally smooth labelled
factor root has summable (hence square-summable) shear along the actual
orbit.  Once an algebraic factor chart identifies the labelled root, no
further sequence estimate is required.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact pair of same-block cubic coefficients and the exact signed
two-block scale on an actual restart-three orbit. -/
def fiveNodeOrbitMultiplierCoefficientPoint
    (lam : ι → ℝ) (y : ℕ → ι → ℝ) (n : ℕ) :
    FiveNodeMultiplierCoefficientPoint :=
  ((threeStepCoefficients lam (y (2 * n)),
      threeStepCoefficients lam (y (2 * n + 1))),
    Real.sqrt
      (threeStepOrbitEnergy lam y (2 * n) *
        threeStepOrbitEnergy lam y (2 * n + 1)))

/-- The limiting coefficient point attached to completion data. -/
def fiveNodeLimitMultiplierCoefficientPoint
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) :
    FiveNodeMultiplierCoefficientPoint :=
  ((data.cEven, data.cOdd), data.energy)

/-- The exact actual coefficient tail converges to the completion point. -/
theorem ThreeStepCompletionData.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) :
    Tendsto (fiveNodeOrbitMultiplierCoefficientPoint lam y) atTop
      (nhds (fiveNodeLimitMultiplierCoefficientPoint data)) := by
  have he : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n)) atTop
      (nhds data.energy) :=
    data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have ho : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n + 1)) atTop
      (nhds data.energy) :=
    data.energy_tendsto.comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have hscale0 : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))) atTop
      (nhds (Real.sqrt (data.energy * data.energy))) :=
    (Real.continuous_sqrt.tendsto _).comp (he.mul ho)
  have hsqrt : Real.sqrt (data.energy * data.energy) = data.energy := by
    rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos data.energy_pos]
  have hscale : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))) atTop
      (nhds data.energy) := by
    simpa [hsqrt] using hscale0
  change Tendsto
    (fun n ↦
      ((threeStepCoefficients lam (y (2 * n)),
          threeStepCoefficients lam (y (2 * n + 1))),
        Real.sqrt
          (threeStepOrbitEnergy lam y (2 * n) *
            threeStepOrbitEnergy lam y (2 * n + 1))))
    atTop (nhds ((data.cEven, data.cOdd), data.energy))
  rw [nhds_prod_eq, nhds_prod_eq]
  exact (data.even_coefficients.prodMk data.odd_coefficients).prodMk hscale

/-- The exact scale is monotone along the even two-block tail. -/
theorem fiveNodeOrbitMultiplierScale_monotone
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Monotone (fun n ↦ Real.sqrt
      (threeStepOrbitEnergy lam y (2 * n) *
        threeStepOrbitEnergy lam y (2 * n + 1))) := by
  intro n m hnm
  apply Real.sqrt_le_sqrt
  have hpos (k : ℕ) : 0 ≤ threeStepOrbitEnergy lam y k :=
    (threeStepOrbit_energy_pos hblock k).le
  have he : threeStepOrbitEnergy lam y (2 * n) ≤
      threeStepOrbitEnergy lam y (2 * m) :=
    threeStepOrbit_energy_mono hblock (by omega)
  have ho : threeStepOrbitEnergy lam y (2 * n + 1) ≤
      threeStepOrbitEnergy lam y (2 * m + 1) :=
    threeStepOrbit_energy_mono hblock (by omega)
  exact mul_le_mul he ho (hpos _) (hpos _)

/-- The scale increments telescope absolutely. -/
theorem summable_fiveNodeOrbitMultiplierScale_increment
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Summable (fun n ↦
      (fiveNodeOrbitMultiplierCoefficientPoint lam y (n + 1)).2 -
        (fiveNodeOrbitMultiplierCoefficientPoint lam y n).2) := by
  let c : ℕ → ℝ := fun n ↦
    (fiveNodeOrbitMultiplierCoefficientPoint lam y n).2
  have hcmono : Monotone c := by
    simpa [c, fiveNodeOrbitMultiplierCoefficientPoint] using
      fiveNodeOrbitMultiplierScale_monotone hblock
  have hct : Tendsto c atTop (nhds data.energy) := by
    exact (continuous_snd.tendsto _).comp
      data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
  have hsum : HasSum (fun n ↦ c (n + 1) - c n)
      (data.energy - c 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ sub_nonneg.mpr (hcmono (Nat.le_succ n))) _).2
    simpa only [Finset.sum_range_sub] using hct.sub tendsto_const_nhds
  simpa [c] using hsum.summable

/-- Every lower cubic coefficient has an absolutely summable even-parity
increment. -/
theorem summable_fiveNodeOrbit_evenCoefficient_increment
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (j : Fin 3) :
    Summable (fun n ↦
      |threeStepCoefficients lam (y (2 * (n + 1))) j -
        threeStepCoefficients lam (y (2 * n)) j|) := by
  have h := (threeStepOrbit_summable_coefficient_increments hblock j).comp_injective
    (strictMono_id.const_mul (by omega : 0 < 2)).injective
  convert h using 1 <;> ext n <;> simp only [Function.comp_apply] <;> congr 3 <;> omega

/-- Every lower cubic coefficient has an absolutely summable odd-parity
increment. -/
theorem summable_fiveNodeOrbit_oddCoefficient_increment
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (j : Fin 3) :
    Summable (fun n ↦
      |threeStepCoefficients lam (y (2 * (n + 1) + 1)) j -
        threeStepCoefficients lam (y (2 * n + 1)) j|) := by
  have h := (threeStepOrbit_summable_coefficient_increments hblock j).comp_injective
    ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).injective
  convert h using 1 <;> ext n <;> simp only [Function.comp_apply] <;> congr 3 <;> omega

/-- The actual multiplier-coefficient point has absolutely summable chords.
This is stronger than the squared chord budget needed for the moving root. -/
theorem summable_dist_fiveNodeOrbitMultiplierCoefficientPoint_step
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Summable (fun n ↦ dist
      (fiveNodeOrbitMultiplierCoefficientPoint lam y (n + 1))
      (fiveNodeOrbitMultiplierCoefficientPoint lam y n)) := by
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y
  have he (j : Fin 3) : Summable (fun n ↦ (p (n + 1)).1.1 j - (p n).1.1 j) := by
    apply Summable.of_norm
    simpa [p, fiveNodeOrbitMultiplierCoefficientPoint, Real.norm_eq_abs] using
      summable_fiveNodeOrbit_evenCoefficient_increment hblock j
  have ho (j : Fin 3) : Summable (fun n ↦ (p (n + 1)).1.2 j - (p n).1.2 j) := by
    apply Summable.of_norm
    simpa [p, fiveNodeOrbitMultiplierCoefficientPoint, Real.norm_eq_abs] using
      summable_fiveNodeOrbit_oddCoefficient_increment hblock j
  have heVec : Summable (fun n ↦ (p (n + 1)).1.1 - (p n).1.1) :=
    Pi.summable.mpr he
  have hoVec : Summable (fun n ↦ (p (n + 1)).1.2 - (p n).1.2) :=
    Pi.summable.mpr ho
  have hpair : Summable (fun n ↦
      ((p (n + 1)).1.1 - (p n).1.1,
        (p (n + 1)).1.2 - (p n).1.2)) :=
    ⟨_, heVec.hasSum.prodMk hoVec.hasSum⟩
  have hscale : Summable (fun n ↦ (p (n + 1)).2 - (p n).2) := by
    simpa [p] using summable_fiveNodeOrbitMultiplierScale_increment hblock data
  have hpDelta : Summable (fun n ↦ p (n + 1) - p n) := by
    have hprod : Summable (fun n ↦
        (((p (n + 1)).1.1 - (p n).1.1,
            (p (n + 1)).1.2 - (p n).1.2),
          (p (n + 1)).2 - (p n).2)) :=
      ⟨_, hpair.hasSum.prodMk hscale.hasSum⟩
    simpa only [Prod.sub_def] using hprod
  have hnorm : Summable (fun n ↦ ‖p (n + 1) - p n‖) := hpDelta.norm
  simpa only [dist_eq_norm] using hnorm

/-- A locally `C¹` labelled factor root, evaluated on the actual coefficient
tail, has square-summable shear.  The statement is agnostic about how the
algebraic root label is constructed; that is the sole remaining chart input. -/
theorem summable_sq_movingFactorRoot_step_of_contDiffAt
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (root : FiveNodeMultiplierCoefficientPoint → ℝ)
    (hroot : ContDiffAt ℝ 1 root
      (fiveNodeLimitMultiplierCoefficientPoint data)) :
    Summable (fun n ↦
      (root (fiveNodeOrbitMultiplierCoefficientPoint lam y (n + 1)) -
        root (fiveNodeOrbitMultiplierCoefficientPoint lam y n)) ^ 2) := by
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  obtain ⟨L, U, hU, hLip⟩ := hroot.exists_lipschitzOnWith
  have hpT : Tendsto p atTop (nhds pStar) :=
    data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
  have hpU : ∀ᶠ n in atTop, p n ∈ U := hpT.eventually hU
  have hpU' : ∀ᶠ n in atTop, p (n + 1) ∈ U :=
    (hpT.comp (tendsto_add_atTop_nat 1)).eventually hU
  have hdist := summable_dist_fiveNodeOrbitMultiplierCoefficientPoint_step
    hblock data
  have hrootDist : Summable (fun n ↦ dist (root (p (n + 1))) (root (p n))) := by
    refine (hdist.mul_left (L : ℝ)).of_norm_bounded_eventually_nat ?_
    filter_upwards [hpU', hpU] with n hn1 hn
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact hLip.dist_le_mul (p (n + 1)) hn1 (p n) hn
  have hsq := summable_sq_of_summable_nonneg hrootDist
    (fun _ ↦ dist_nonneg)
  simpa [p, Real.dist_eq, sq_abs] using hsq

/-- The same labelled root tracks its limiting value. -/
theorem movingFactorRoot_tendsto_of_continuousAt
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (root : FiveNodeMultiplierCoefficientPoint → ℝ)
    (hroot : ContinuousAt root
      (fiveNodeLimitMultiplierCoefficientPoint data)) :
    Tendsto (fun n ↦
      root (fiveNodeOrbitMultiplierCoefficientPoint lam y n)) atTop
      (nhds (root (fiveNodeLimitMultiplierCoefficientPoint data))) :=
  hroot.tendsto.comp data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto

end

end ProofProject
