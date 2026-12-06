module

public import ProofProject.SixNodeCompletionAdaptedQuotientActualBounds
public import ProofProject.SixNodeCompletionAdaptedQuotientReflectedPhaseColumns

@[expose] public section


/-!
# Dynamic-energy normalization for dynamic coefficient

The exact omitted-mass multiplier is most economically expanded using the
incoming phase energy in the linear coefficient. With this normalization
the radial replacement term cancels identically; the coefficient still
converges to the coefficient at the limiting energy.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Upper coefficient normalized by the current incoming phase
energy. -/
def sixNodeUpperExceptionalDynamicEnergySlope
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalEnergySlope
    (orderedCompletionSpectrum hlam completion hcard)
    (factorData.block n).phase0.energy (sigma n)

/-- Reflected dynamic-energy coefficient. -/
def sixNodeLowerExceptionalDynamicEnergySlope
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalEnergySlope
    (orderedCompletionSpectrum hlam completion hcard)
    (factorData.block n).phase0.energy (rho n)

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalDynamicEnergySlope_pos
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 < sixNodeUpperExceptionalDynamicEnergySlope
      hlam completion hcard factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  exact sixNodeUpperExceptionalEnergySlope_pos hord
    ((factorData.block n).phaseZero_energy_pos hord)
    ⟨(factorData.root0 n).2.2.1,
      (factorData.root0 n).2.2.2.le⟩

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalDynamicEnergySlope_pos
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 < sixNodeLowerExceptionalDynamicEnergySlope
      hlam completion hcard factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  exact sixNodeLowerExceptionalEnergySlope_pos hord
    ((factorData.block n).phaseZero_energy_pos hord)
    ⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2⟩

/-- The dynamic upper coefficient has the same endpoint limit as the
fixed-energy coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.tendsto_upperExceptionalDynamicEnergySlope
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Tendsto
      (sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData) atTop
      (nhds (sixNodeUpperExceptionalEnergySlope
        (orderedCompletionSpectrum hlam completion hcard)
        completion.energy
        (orderedCompletionSpectrum hlam completion hcard 4))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have henergy : Tendsto (fun n ↦ (factorData.block n).phase0.energy)
      atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy mu
          (orderedCompletionRetraction hlam completion hcard (N + n)) :=
      (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, mu, Function.comp_def, Nat.add_comm] using htail
  have hDJ : Tendsto (fun n ↦ DJ.eval (sigma n)) atTop
      (nhds (DJ.eval (mu 4))) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hsigma
  have hquot :=
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (-2 : ℝ))
        atTop (nhds (-2))).mul hDJ).div henergy completion.energy_pos.ne')
  have hfun :
      ((fun n : ℕ ↦ -2 * DJ.eval (sigma n)) /
          (fun n ↦ (factorData.block n).phase0.energy)) =
        (fun n ↦ -2 * DJ.eval (sigma n) /
          (factorData.block n).phase0.energy) := by
    funext n
    rfl
  rw [hfun] at hquot
  change Tendsto
    (fun n ↦ -2 *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval (sigma n) /
        (factorData.block n).phase0.energy) atTop
      (nhds (-2 *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval (mu 4) /
        completion.energy))
  simpa only [DJ] using hquot

/-- Reflected endpoint limit of the dynamic lower coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.tendsto_lowerExceptionalDynamicEnergySlope
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Tendsto
      (sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData) atTop
      (nhds (sixNodeLowerExceptionalEnergySlope
        (orderedCompletionSpectrum hlam completion hcard)
        completion.energy
        (orderedCompletionSpectrum hlam completion hcard 1))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have henergy : Tendsto (fun n ↦ (factorData.block n).phase0.energy)
      atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy mu
          (orderedCompletionRetraction hlam completion hcard (N + n)) :=
      (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, mu, Function.comp_def, Nat.add_comm] using htail
  have hDJ : Tendsto (fun n ↦ DJ.eval (rho n)) atTop
      (nhds (DJ.eval (mu 1))) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hrho
  have hquot :=
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ))
        atTop (nhds 2)).mul hDJ).div henergy completion.energy_pos.ne')
  have hfun :
      ((fun n : ℕ ↦ 2 * DJ.eval (rho n)) /
          (fun n ↦ (factorData.block n).phase0.energy)) =
        (fun n ↦ 2 * DJ.eval (rho n) /
          (factorData.block n).phase0.energy) := by
    funext n
    rfl
  rw [hfun] at hquot
  change Tendsto
    (fun n ↦ 2 *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval (rho n) /
        (factorData.block n).phase0.energy) atTop
      (nhds (2 *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval (mu 1) /
        completion.energy))
  simpa only [DJ] using hquot

/-- The dynamic upper coefficient is eventually uniformly positive. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalDynamicEnergySlope_lowerBound
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    ∃ ell0 : ℝ, 0 < ell0 ∧ ∀ᶠ n in atTop,
      ell0 ≤ sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ellStar := sixNodeUpperExceptionalEnergySlope
    mu completion.energy (mu 4)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hellStar : 0 < ellStar := by
    exact sixNodeUpperExceptionalEnergySlope_pos hord completion.energy_pos
      ⟨hord.2.2.2.1, le_rfl⟩
  have ht : Tendsto
      (sixNodeUpperExceptionalDynamicEnergySlope
        hlam completion hcard factorData) atTop (nhds ellStar) := by
    simpa only [ellStar, mu] using
      factorData.tendsto_upperExceptionalDynamicEnergySlope
        hlam hblock completion hcard hsigma
  refine ⟨ellStar / 2, div_pos hellStar (by norm_num), ?_⟩
  exact (ht.eventually (eventually_gt_nhds (by linarith))).mono
    fun _ hn ↦ hn.le

/-- Reflected eventual lower bound for the dynamic coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalDynamicEnergySlope_lowerBound
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    ∃ ell0 : ℝ, 0 < ell0 ∧ ∀ᶠ n in atTop,
      ell0 ≤ sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ellStar := sixNodeLowerExceptionalEnergySlope
    mu completion.energy (mu 1)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hellStar : 0 < ellStar := by
    exact sixNodeLowerExceptionalEnergySlope_pos hord completion.energy_pos
      ⟨le_rfl, hord.2.1⟩
  have ht : Tendsto
      (sixNodeLowerExceptionalDynamicEnergySlope
        hlam completion hcard factorData) atTop (nhds ellStar) := by
    simpa only [ellStar, mu] using
      factorData.tendsto_lowerExceptionalDynamicEnergySlope
        hlam hblock completion hcard hrho
  refine ⟨ellStar / 2, div_pos hellStar (by norm_num), ?_⟩
  exact (ht.eventually (eventually_gt_nhds (by linarith))).mono
    fun _ hn ↦ hn.le

/-- With the dynamic-energy normalization, the full upper omitted-mass
remainder has exactly the weighted size, including the actual
finite-external update. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptional_dynamicVIncrementRemainder_le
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeUpperExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n| +
            sixNodeUpperExceptionalTailEnergy
              hlam completion hcard N factorData n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  let L := mu 5 - mu 0
  let D := L ^ 2
  let KA := ((mu 2 - mu 0) * (mu 3 - mu 1) * (mu 5 - mu 1)) /
    (mu 3 - mu 2)
  let KB := L ^ 5
  let hmin := completion.energy / 2
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hL : 0 ≤ L := by
    dsimp only [L, mu]
    exact sub_nonneg.mpr (hmono (show (0 : Fin 6) < 5 by decide)).le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hKA : 0 ≤ KA := by
    dsimp only [KA, mu]
    have h02 := (hmono (show (0 : Fin 6) < 2 by decide)).le
    have h13 := (hmono (show (1 : Fin 6) < 3 by decide)).le
    have h15 := (hmono (show (1 : Fin 6) < 5 by decide)).le
    have h23 := hmono (show (2 : Fin 6) < 3 by decide)
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h02) (sub_nonneg.mpr h13))
        (sub_nonneg.mpr h15))
      (sub_nonneg.mpr h23.le)
  have hKB : 0 ≤ KB := by dsimp only [KB]; positivity
  have hhmin : 0 < hmin := by
    dsimp only [hmin]
    exact div_pos completion.energy_pos (by norm_num)
  obtain ⟨KH, hKH, hphase⟩ :=
    factorData.exists_eventually_upperExceptional_phaseEnergyIncrement_le
      hlam hblock completion hcard
  obtain ⟨Cout, hCout, hexternal⟩ :=
    factorData.exists_eventually_upperExceptionalOmittedMass_succ_sub_zeroExternalPhysicalMultiplier_le_outside
      hlam hblock hnonzero completion hcard
  let Cnorm := KH / hmin + 2 * KA / hmin +
    (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2
  let C := Cout + Cnorm
  have hCnorm : 0 ≤ Cnorm := by dsimp only [Cnorm]; positivity
  have hC : 0 ≤ C := add_nonneg hCout hCnorm
  have henergy0 : Tendsto (fun n ↦ (factorData.block n).phase0.energy)
      atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy mu
          (orderedCompletionRetraction hlam completion hcard (N + n)) := by
      exact (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, mu, Function.comp_def, Nat.add_comm] using htail
  have henergyLower : ∀ᶠ n in atTop,
      hmin ≤ (factorData.block n).phase0.energy :=
    (henergy0.eventually
      (eventually_gt_nhds (by
        dsimp only [hmin]
        linarith [completion.energy_pos]))).mono fun _ hn ↦ hn.le
  have hqOne : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ n| ≤ 1 :=
    eventually_abs_le_one_of_tendsto_zero
      (factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
        hlam hblock hnonzero completion hcard)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hphase, hexternal, henergyLower, hqOne] with n
      hphaseN hexternalN hH₀ hqN
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let q := factorData.upperExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let T := d * a ^ 2 + v * q ^ 2 + E
  let S := v * d * |a| + T
  let H₀ := (factorData.block n).phase0.energy
  let H₁ := (factorData.block n).phase1.energy
  let A := DJ.eval (rho n) / (sigma n - rho n)
  let B := DJ.eval (sigma n)
  let zeroExternal := v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁)
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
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
  have hd : 0 ≤ d := by
    dsimp only [d, sixNodeUpperExceptionalPivotDissipation]
    exact mul_nonneg (sub_nonneg.mpr hrho.1) (sub_nonneg.mpr hrho.2)
  have hdD : d ≤ D := by
    have hx : 0 ≤ rho n - mu 1 := sub_nonneg.mpr hrho.1
    have hy : 0 ≤ mu 2 - rho n := sub_nonneg.mpr hrho.2
    have hxL : rho n - mu 1 ≤ L := by
      dsimp only [L]
      have h01 := hord.1
      have h25 := sixNodeStrictOrder_strictMono_phaseColumns hord
        (show (2 : Fin 6) < 5 by decide)
      linarith
    have hyL : mu 2 - rho n ≤ L := by
      dsimp only [L]
      have h01 := hord.1
      have h25 := sixNodeStrictOrder_strictMono_phaseColumns hord
        (show (2 : Fin 6) < 5 by decide)
      linarith
    dsimp only [d, D, sixNodeUpperExceptionalPivotDissipation]
    have hmul := mul_le_mul hxL hyL hy hL
    simpa only [pow_two] using hmul
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hH₁pos : 0 < H₁ := by
    dsimp only [H₁]
    exact (factorData.block n).phaseOne_energy_pos hord
  have hdelta : 0 ≤ H₁ - H₀ := by
    let w : Fin 6 → ℝ :=
      orderedCompletionRetraction hlam completion hcard (N + n)
    let Q : Fin 6 → ℝ := fun i ↦
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu i)
    have hw (i : Fin 6) : 0 ≤ w i := by
      dsimp only [w]
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hvariance : ∑ i : Fin 6, w i * (Q i) ^ 2 =
        H₁ * (H₁ - H₀) := by
      dsimp only [w, Q, H₁, H₀]
      exact (factorData.block n).factorQuotient_sq_sum_eq_phaseOne_mul_energyIncrement
        hord
    have hsum : 0 ≤ ∑ i : Fin 6, w i * (Q i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (Q i))
    have hprod : 0 ≤ H₁ * (H₁ - H₀) := by
      rw [← hvariance]
      exact hsum
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hH₁pos
  have hH₁ : hmin ≤ H₁ := by
    have hH₀' : hmin ≤ H₀ := by simpa only [H₀] using hH₀
    linarith
  have hA : |A| ≤ KA * d := by
    have h := abs_upperExceptional_faceNodal_div_rootGap_le_pivotDissipation
      hord hrho hsigma
    simpa only [A, KA, d, DJ, mu,
      sixNodeUpperExceptionalPivotDissipation,
      sixNodeLowerRootGapWeight] using h
  have hsigmaHull : sigma n ∈ Icc (mu 0) (mu 5) := by
    exact ⟨(hmono (show (0 : Fin 6) < 3 by decide)).le.trans hsigma.1,
      hsigma.2.trans (hmono (show (4 : Fin 6) < 5 by decide)).le⟩
  have hB : |B| ≤ KB := by
    have h := abs_faceNodal_eval_le_diameter_pow_card
      hord hsigmaHull (4 : Fin 6) Finset.univ
    have hcardFive : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    rw [hcardFive] at h
    simpa only [B, KB, DJ, L] using h
  have hphaseN' : v * |H₁ - H₀| ≤ KH * T := by
    calc
      v * |H₁ - H₀| ≤ KH * (d * a ^ 2 + v * q ^ 2) := by
        simpa only [v, d, a, q, H₀, H₁, mu] using hphaseN
      _ ≤ KH * (d * a ^ 2 + v * q ^ 2 + E) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hKH
      _ = KH * T := by rfl
  have hnormal :
      |zeroExternal - v -
          v * sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n * q| ≤ Cnorm * S := by
    have h := abs_exceptional_normalizedSquare_sub_dynamic_linear_le_weightedTail
      (v := v) (H₀ := H₀) (H₁ := H₁) (A := A) (B := B)
      (a := a) (q := q) (d := d) (E := E) (hmin := hmin)
      (D := D) (KH := KH) (KA := KA) (KB := KB)
      hv hvOne hd hdD hD hE (by simpa only [q] using hqN)
      hhmin (by simpa only [H₀] using hH₀) hH₁ hKH hKA hKB
      hphaseN' hA hB
    simpa only [zeroExternal, Cnorm, S, T,
      sixNodeUpperExceptionalDynamicEnergySlope,
      sixNodeUpperExceptionalEnergySlope, A, B, H₀, q, DJ, mu] using h
  have hES : E ≤ S := by
    dsimp only [S, T]
    nlinarith [mul_nonneg hv (mul_nonneg hd (abs_nonneg a)),
      mul_nonneg hd (sq_nonneg a), mul_nonneg hv (sq_nonneg q)]
  have htransfer := abs_vNext_sub_linear_le_of_zeroExternal
    hES hCout (by simpa only [zeroExternal, v, H₀, H₁, A, B, a, q,
      E, DJ, mu] using hexternalN) hnormal
  simpa only [sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder,
    sixNodeUpperExceptionalTailEnergy, v, d, a, q, E, T, S, C] using htransfer

/-- Reflected dynamic-energy remainder bound on the lower
exceptional face. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptional_dynamicVIncrementRemainder_le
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
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (sixNodeLowerExceptionalDynamicEnergySlope
              hlam completion hcard factorData) n| ≤
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n| +
            sixNodeLowerExceptionalTailEnergy
              hlam completion hcard N factorData n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  let L := mu 5 - mu 0
  let D := L ^ 2
  let KA := ((mu 4 - mu 0) * (mu 4 - mu 2) * (mu 5 - mu 3)) /
    (mu 3 - mu 2)
  let KB := L ^ 5
  let hmin := completion.energy / 2
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  let hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hL : 0 ≤ L := by
    dsimp only [L, mu]
    exact sub_nonneg.mpr (hmono (show (0 : Fin 6) < 5 by decide)).le
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hKA : 0 ≤ KA := by
    dsimp only [KA, mu]
    have h04 := (hmono (show (0 : Fin 6) < 4 by decide)).le
    have h24 := (hmono (show (2 : Fin 6) < 4 by decide)).le
    have h35 := (hmono (show (3 : Fin 6) < 5 by decide)).le
    have h23 := hmono (show (2 : Fin 6) < 3 by decide)
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h04) (sub_nonneg.mpr h24))
        (sub_nonneg.mpr h35))
      (sub_nonneg.mpr h23.le)
  have hKB : 0 ≤ KB := by dsimp only [KB]; positivity
  have hhmin : 0 < hmin := by
    dsimp only [hmin]
    exact div_pos completion.energy_pos (by norm_num)
  obtain ⟨KH, hKH, hphase⟩ :=
    factorData.exists_eventually_lowerExceptional_phaseEnergyIncrement_le
      hlam hblock completion hcard
  obtain ⟨Cout, hCout, hexternal⟩ :=
    factorData.exists_eventually_lowerExceptionalOmittedMass_succ_sub_zeroExternalPhysicalMultiplier_le_outside
      hlam hblock hnonzero completion hcard
  let Cnorm := KH / hmin + 2 * KA / hmin +
    (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2
  let C := Cout + Cnorm
  have hCnorm : 0 ≤ Cnorm := by dsimp only [Cnorm]; positivity
  have hC : 0 ≤ C := add_nonneg hCout hCnorm
  have henergy0 : Tendsto (fun n ↦ (factorData.block n).phase0.energy)
      atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy mu
          (orderedCompletionRetraction hlam completion hcard (N + n)) := by
      exact (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, mu, Function.comp_def, Nat.add_comm] using htail
  have henergyLower : ∀ᶠ n in atTop,
      hmin ≤ (factorData.block n).phase0.energy :=
    (henergy0.eventually
      (eventually_gt_nhds (by
        dsimp only [hmin]
        linarith [completion.energy_pos]))).mono fun _ hn ↦ hn.le
  have hqOne : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ n| ≤ 1 :=
    eventually_abs_le_one_of_tendsto_zero
      (factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
        hlam hblock hnonzero completion hcard)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hphase, hexternal, henergyLower, hqOne] with n
      hphaseN hexternalN hH₀ hqN
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let T := d * a ^ 2 + v * q ^ 2 + E
  let S := v * d * |a| + T
  let H₀ := (factorData.block n).phase0.energy
  let H₁ := (factorData.block n).phase1.energy
  let A := -DJ.eval (sigma n) / (sigma n - rho n)
  let B := -DJ.eval (rho n)
  let zeroExternal := v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁)
  have hrho : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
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
  have hd : 0 ≤ d := by
    dsimp only [d, sixNodeLowerExceptionalPivotDissipation]
    exact mul_nonneg (sub_nonneg.mpr hsigma.1) (sub_nonneg.mpr hsigma.2)
  have hdD : d ≤ D := by
    have hx : 0 ≤ sigma n - mu 3 := sub_nonneg.mpr hsigma.1
    have hy : 0 ≤ mu 4 - sigma n := sub_nonneg.mpr hsigma.2
    have hxL : sigma n - mu 3 ≤ L := by
      dsimp only [L]
      have h03 := sixNodeStrictOrder_strictMono_phaseColumns hord
        (show (0 : Fin 6) < 3 by decide)
      have h45 := hord.2.2.2.2
      linarith
    have hyL : mu 4 - sigma n ≤ L := by
      dsimp only [L]
      have h03 := sixNodeStrictOrder_strictMono_phaseColumns hord
        (show (0 : Fin 6) < 3 by decide)
      have h45 := hord.2.2.2.2
      linarith
    dsimp only [d, D, sixNodeLowerExceptionalPivotDissipation]
    have hmul := mul_le_mul hxL hyL hy hL
    simpa only [pow_two] using hmul
  have hE : 0 ≤ E := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hH₁pos : 0 < H₁ := by
    dsimp only [H₁]
    exact (factorData.block n).phaseOne_energy_pos hord
  have hdelta : 0 ≤ H₁ - H₀ := by
    let w : Fin 6 → ℝ :=
      orderedCompletionRetraction hlam completion hcard (N + n)
    let Q : Fin 6 → ℝ := fun i ↦
      ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu i)
    have hw (i : Fin 6) : 0 ≤ w i := by
      dsimp only [w]
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hvariance : ∑ i : Fin 6, w i * (Q i) ^ 2 =
        H₁ * (H₁ - H₀) := by
      dsimp only [w, Q, H₁, H₀]
      exact (factorData.block n).factorQuotient_sq_sum_eq_phaseOne_mul_energyIncrement
        hord
    have hsum : 0 ≤ ∑ i : Fin 6, w i * (Q i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (Q i))
    have hprod : 0 ≤ H₁ * (H₁ - H₀) := by
      rw [← hvariance]
      exact hsum
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hH₁pos
  have hH₁ : hmin ≤ H₁ := by
    have hH₀' : hmin ≤ H₀ := by simpa only [H₀] using hH₀
    linarith
  have hA : |A| ≤ KA * d := by
    have h := abs_lowerExceptional_faceNodal_div_rootGap_le_pivotDissipation
      hord hrho hsigma
    simpa only [A, KA, d, DJ, mu,
      sixNodeLowerExceptionalPivotDissipation,
      sixNodeUpperRootGapWeight] using h
  have hrhoHull : rho n ∈ Icc (mu 0) (mu 5) := by
    exact ⟨(hmono (show (0 : Fin 6) < 1 by decide)).le.trans hrho.1,
      hrho.2.trans (hmono (show (2 : Fin 6) < 5 by decide)).le⟩
  have hB : |B| ≤ KB := by
    have h := abs_faceNodal_eval_le_diameter_pow_card
      hord hrhoHull (1 : Fin 6) Finset.univ
    have hcardFive : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    rw [hcardFive] at h
    simpa only [B, KB, DJ, L, abs_neg] using h
  have hphaseN' : v * |H₁ - H₀| ≤ KH * T := by
    calc
      v * |H₁ - H₀| ≤ KH * (d * a ^ 2 + v * q ^ 2) := by
        simpa only [v, d, a, q, H₀, H₁, mu] using hphaseN
      _ ≤ KH * (d * a ^ 2 + v * q ^ 2 + E) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hKH
      _ = KH * T := by rfl
  have hnormal :
      |zeroExternal - v -
          v * sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n * q| ≤ Cnorm * S := by
    have h := abs_exceptional_normalizedSquare_sub_dynamic_linear_le_weightedTail
      (v := v) (H₀ := H₀) (H₁ := H₁) (A := A) (B := B)
      (a := a) (q := q) (d := d) (E := E) (hmin := hmin)
      (D := D) (KH := KH) (KA := KA) (KB := KB)
      hv hvOne hd hdD hD hE (by simpa only [q] using hqN)
      hhmin (by simpa only [H₀] using hH₀) hH₁ hKH hKA hKB
      hphaseN' hA hB
    have hell :
        sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n = -2 * B / H₀ := by
      dsimp only [sixNodeLowerExceptionalDynamicEnergySlope,
        sixNodeLowerExceptionalEnergySlope, B, H₀, DJ, mu]
      ring
    rw [hell]
    simpa only [zeroExternal, Cnorm, S, T] using h
  have hES : E ≤ S := by
    dsimp only [S, T]
    nlinarith [mul_nonneg hv (mul_nonneg hd (abs_nonneg a)),
      mul_nonneg hd (sq_nonneg a), mul_nonneg hv (sq_nonneg q)]
  have hzeroExternal : zeroExternal =
      v * (H₁ + DJ.eval (rho n) * q -
        DJ.eval (sigma n) / (sigma n - rho n) * a) ^ 2 /
          (H₀ * H₁) := by
    dsimp only [zeroExternal, A, B]
    ring
  have hexternalN' :
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) - zeroExternal| ≤ Cout * E := by
    rw [hzeroExternal]
    simpa only [v, H₀, H₁, a, q, E, DJ, mu] using hexternalN
  have htransfer := abs_vNext_sub_linear_le_of_zeroExternal
    hES hCout hexternalN' hnormal
  simpa only [sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder,
    sixNodeLowerExceptionalTailEnergy, v, d, a, q, E, T, S, C] using htransfer

end

end ProofProject
