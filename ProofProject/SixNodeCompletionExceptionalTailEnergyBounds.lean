module

public import ProofProject.SixNodeCompletionExceptionalAdaptedCocycle
public import ProofProject.SixNodeCompletionSignedChordTransport
public import ProofProject.SixNodeCompletionCardSixWitnessClosure
public import ProofProject.SixNodeCompletionConvergenceClosure
public import ProofProject.SixNodeCompletionExternalMovingRootAdapter
public import ProofProject.SixNodeCompletionExternalMovingRootClusterTube
public import ProofProject.SixNodeExternalMovingRootCoreReturn
public import ProofProject.SixNodeExternalMovingPhysicalQRegularity
public import ProofProject.SixNodeCompletionMovingPhysicalQCluster
public import ProofProject.SixNodeCompletionSignedEndpointSourceAdapter
public import ProofProject.SixNodeCompletionDirectScalarColonNormalForm
public import ProofProject.SixNodeSignedRootIncrementGapFactorization
public import ProofProject.SixNodeExceptionalAdaptedCancellationAlgebra
public import ProofProject.SixNodeCompletionUniformTailShift
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceCaseSplit
public import ProofProject.SixNodeCompletionOrbitRootBridge
public import ProofProject.FiveNodeCompletionConcreteCancellation
public import ProofProject.FiveNodeCompletionEnergyScaleQuadratic
public import ProofProject.QuadraticRemainder
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-!
# Tail energy on the two exceptional six-node faces

This is the completion part of the six-node normal form, before the
adapted descent is used. Signed-chord coercivity already makes the two
endpoint-weighted incoming normals summable. The exact recovery identity
converts the exceptional endpoint weight into its root-gap factor; the
fixed separation of the two root intervals then converts the corresponding
weighted normal into `v q²`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open Asymptotics
open SixNodePseudoOrbitFactorSequenceData
open scoped BigOperators Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The three nonnegative terms in six-node normal form on the upper exceptional face. -/
def sixNodeUpperExceptionalTailEnergy
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
      factorData.upperExceptionalPhysicalA n ^ 2 +
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      factorData.upperExceptionalPhysicalQ n ^ 2 +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))

/-- Order-reflected exceptional tail energy. -/
def sixNodeLowerExceptionalTailEnergy
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
      factorData.lowerExceptionalPhysicalA n ^ 2 +
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      factorData.lowerExceptionalPhysicalQ n ^ 2 +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))

/-! ## Quantitative ambient energy budgets -/

/-- Quantitative estimate for the summable exterior mass. -/
private theorem exists_eventually_even_spectralWeight_le_energyIncrement_of_not_mem
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y) (i : iota)
    (hi : i ∉ completion.completion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) i ≤
        C * (threeStepOrbitEnergy lam y (2 * n + 1) -
          threeStepOrbitEnergy lam y (2 * n)) := by
  let B : ℝ := ∑ j, |lam j| ^ 6
  let L := threeStepLimitEval completion.cEven (lam i) *
    threeStepLimitEval completion.cOdd (lam i)
  let d := L - completion.energy
  have hne : L ≠ completion.energy := by
    intro heq
    apply hi
    rw [completion.completion_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [L] using heq⟩
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdsq : 0 < d ^ 2 := sq_pos_of_ne_zero hdne
  have henergyOdd : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n + 1)) atTop
      (nhds completion.energy) := by
    exact completion.energy_tendsto.comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have hdefect : Tendsto
      (fun n ↦
        threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (2 * n + 1))
      atTop (nhds d) := by
    simpa [d, L] using (completion.even_products (lam i)).sub henergyOdd
  have hdefectSq : Tendsto
      (fun n ↦
        (threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (2 * n + 1)) ^ 2)
      atTop (nhds (d ^ 2)) := hdefect.pow 2
  have hdefectLower : ∀ᶠ n in atTop,
      d ^ 2 / 2 ≤
        (threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (2 * n + 1)) ^ 2 := by
    exact (hdefectSq.eventually
      (eventually_gt_nhds (by linarith [hdsq] : d ^ 2 / 2 < d ^ 2))).mono
        fun _ hn ↦ hn.le
  have hBpos : 0 < B := by
    exact (threeStepOrbit_energy_pos hblock 0).trans_le
      (by simpa [B, threeStepOrbitEnergy] using
        threeStepEnergy_uniform_upper (hblock 0))
  let C := 2 * B / d ^ 2
  have hC : 0 < C := div_pos (mul_pos (by norm_num) hBpos) hdsq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdefectLower] with n hn
  let w := spectralWeight (y (2 * n)) i
  let q := threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i)
  let E₀ := threeStepOrbitEnergy lam y (2 * n)
  let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
  have hw : 0 ≤ w := by dsimp [w, spectralWeight]; positivity
  have hdelta : 0 ≤ E₁ - E₀ := sub_nonneg.mpr
    (threeStepOrbit_energy_mono hblock (by omega))
  have hEupper : E₁ ≤ B := by
    simpa [E₁, B, threeStepOrbitEnergy] using
      threeStepEnergy_uniform_upper (hblock (2 * n + 1))
  have hterm : w * (q - E₁) ^ 2 ≤ E₁ * (E₁ - E₀) := by
    have hsingle :
        spectralWeight (y (2 * n)) i *
            (threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
              threeStepEnergy lam (y (2 * n + 1))) ^ 2 ≤
          ∑ j, spectralWeight (y (2 * n)) j *
            (threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam j) -
              threeStepEnergy lam (y (2 * n + 1))) ^ 2 := by
      refine Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ spectralWeight (y (2 * n)) j *
          (threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam j) -
            threeStepEnergy lam (y (2 * n + 1))) ^ 2)
        (fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i)
    rw [threeStep_energy_variance_sum
      (hblock (2 * n)) (hblock (2 * n + 1))] at hsingle
    simpa [w, q, E₀, E₁, threeStepOrbitEnergy] using hsingle
  have hlower : d ^ 2 / 2 ≤ (q - E₁) ^ 2 := by
    simpa [q, E₁, threeStepOrbitEnergy] using hn
  have hweighted : w * (d ^ 2 / 2) ≤ E₁ * (E₁ - E₀) :=
    (mul_le_mul_of_nonneg_left hlower hw).trans hterm
  have henergyBound : E₁ * (E₁ - E₀) ≤ B * (E₁ - E₀) :=
    mul_le_mul_of_nonneg_right hEupper hdelta
  change w ≤ C * (E₁ - E₀)
  calc
    w = (2 / d ^ 2) * (w * (d ^ 2 / 2)) := by
      field_simp [hdne]
    _ ≤ (2 / d ^ 2) * (E₁ * (E₁ - E₀)) :=
      mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ ≤ (2 / d ^ 2) * (B * (E₁ - E₀)) :=
      mul_le_mul_of_nonneg_left henergyBound (by positivity)
    _ = C * (E₁ - E₀) := by dsimp [C]; ring

/-- Finitely many coordinatewise increment bounds combine into one bound
for their sum. -/
private theorem exists_eventually_finset_sum_le_mul
    {T : Finset iota} {f : iota → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, f i n ≤ C * g n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (∑ i ∈ T, f i n) ≤ C * g n := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨0, le_rfl, Filter.Eventually.of_forall (fun _ ↦ by simp)⟩
  | @insert i T hi ih =>
      obtain ⟨Ci, hCi, hiBound⟩ := hf i (Finset.mem_insert_self i T)
      obtain ⟨CT, hCT, hTBound⟩ := ih fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)
      refine ⟨Ci + CT, add_nonneg hCi hCT, ?_⟩
      filter_upwards [hiBound, hTBound] with n hin hTn
      rw [Finset.sum_insert hi]
      calc
        f i n + ∑ j ∈ T, f j n ≤ Ci * g n + CT * g n :=
          add_le_add hin hTn
        _ = (Ci + CT) * g n := by ring

/-- The complete even exterior mass is eventually bounded by one even-to-odd
energy increment. -/
theorem ThreeStepCompletionData.exists_eventually_even_outsideMass_le_energyIncrement
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      weightOutsideMass completion.completion (spectralWeight (y (2 * n))) ≤
        C * (threeStepOrbitEnergy lam y (2 * n + 1) -
          threeStepOrbitEnergy lam y (2 * n)) := by
  classical
  unfold weightOutsideMass
  apply exists_eventually_finset_sum_le_mul
  intro i hi
  obtain ⟨C, hC, hbound⟩ :=
    exists_eventually_even_spectralWeight_le_energyIncrement_of_not_mem
      hblock completion i (Finset.mem_filter.mp hi).2
  exact ⟨C, hC.le, hbound⟩

/-- The actual signed same-parity chord is bounded pointwise by the energy
increment of its first block, with a constant fixed at time zero. -/
private theorem threeStepSameParityChordSq_le_energyIncrement
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) :
    threeStepSameParityChordSq y k ≤
      (threeStepOrbitEnergy lam y 0)⁻¹ *
        (threeStepOrbitEnergy lam y (k + 1) -
          threeStepOrbitEnergy lam y k) := by
  let Ebase := threeStepOrbitEnergy lam y 0
  let E₀ := threeStepOrbitEnergy lam y k
  let E₁ := threeStepOrbitEnergy lam y (k + 1)
  let a := Real.sqrt E₀
  let b := Real.sqrt E₁
  let S := threeStepSameParityChordSq y k
  have hbasePos : 0 < Ebase := threeStepOrbit_energy_pos hblock 0
  have hE₀pos : 0 < E₀ := threeStepOrbit_energy_pos hblock k
  have hE₁pos : 0 < E₁ := threeStepOrbit_energy_pos hblock (k + 1)
  have hbaseE₀ : Ebase ≤ E₀ :=
    threeStepOrbit_energy_mono hblock (Nat.zero_le k)
  have hE₀E₁ : E₀ ≤ E₁ :=
    threeStepOrbit_energy_mono hblock (Nat.le_succ k)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haSq : a ^ 2 = E₀ := Real.sq_sqrt hE₀pos.le
  have hbSq : b ^ 2 = E₁ := Real.sq_sqrt hE₁pos.le
  have hab : a ≤ b := Real.sqrt_le_sqrt hE₀E₁
  have hS : 0 ≤ S := by dsimp [S, threeStepSameParityChordSq]; positivity
  have hchord : b - a = b / 2 * S := by
    simpa [a, b, E₀, E₁, S, threeStepOrbitEnergy,
      threeStepSameParityChordSq] using
        threeStep_same_parity_chord (hblock k) (hblock (k + 1))
  have hfactor : Ebase ≤ b * (b + a) / 2 := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hab)]
  have hidentity : E₁ - E₀ = (b * (b + a) / 2) * S := by
    rw [← hbSq, ← haSq]
    calc
      b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
      _ = (b * (b + a) / 2) * S := by rw [hchord]; ring
  have hscaled : Ebase * S ≤ E₁ - E₀ := by
    rw [hidentity]
    exact mul_le_mul_of_nonneg_right hfactor hS
  change S ≤ Ebase⁻¹ * (E₁ - E₀)
  calc
    S = Ebase⁻¹ * (Ebase * S) := by field_simp [hbasePos.ne']
    _ ≤ Ebase⁻¹ * (E₁ - E₀) :=
      mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hbasePos.le)

/-- The even-cycle energy increments telescope exactly to the remaining
completion energy defect. -/
private theorem threeStepOrbit_evenCycle_energyIncrement_hasSum
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y) (m : ℕ) :
    HasSum (fun k ↦
      threeStepOrbitEnergy lam y (2 * (m + k + 1)) -
        threeStepOrbitEnergy lam y (2 * (m + k)))
      (completion.energy - threeStepOrbitEnergy lam y (2 * m)) := by
  let E : ℕ → ℝ := fun k ↦ threeStepOrbitEnergy lam y (2 * (m + k))
  have hnonneg : ∀ k, 0 ≤ E (k + 1) - E k := by
    intro k
    exact sub_nonneg.mpr (threeStepOrbit_energy_mono hblock (by omega))
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
  have hE : Tendsto E atTop (nhds completion.energy) := by
    have h := completion.energy_tendsto.comp
      ((strictMono_id.add_const m).const_mul (by omega : 0 < 2)).tendsto_atTop
    simpa [E, Function.comp_def, Nat.add_comm] using h
  have hdiff : Tendsto (fun n ↦ E n - E 0) atTop
      (nhds (completion.energy - E 0)) := hE.sub tendsto_const_nhds
  convert hdiff using 1
  funext n
  simpa [E, Nat.add_assoc] using Finset.sum_range_sub E n

/-- Scalar bookkeeping for combining the endpoint-normal coercivity, the
recovered `v q²` comparison, and the two ambient energy-increment bounds. -/
private theorem exceptionalTailEnergy_le_cycle_of_bounds
    {lower upper vq outside chord cycle c Ctransport Cv Cchord Cout : ℝ}
    (hc : 0 < c) (hCtransport : 0 ≤ Ctransport) (hCv : 0 ≤ Cv)
    (hlower : 0 ≤ lower) (hupper : 0 ≤ upper)
    (hvq : vq ≤ Cv * upper)
    (hcoercive : c * (lower + upper) ≤ chord + Ctransport * outside)
    (hchord : chord ≤ Cchord * cycle)
    (houtside : outside ≤ Cout * cycle) :
    lower + vq + outside ≤
      (((1 + Cv) * c⁻¹) * Cchord +
        (((1 + Cv) * c⁻¹) * Ctransport + 1) * Cout) * cycle := by
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hscale : 0 ≤ (1 + Cv) * c⁻¹ :=
    mul_nonneg (by linarith) hcInv
  have houtScale : 0 ≤ (1 + Cv) * c⁻¹ * Ctransport + 1 := by
    positivity
  have hnorm : lower + upper ≤
      c⁻¹ * (chord + Ctransport * outside) := by
    calc
      lower + upper = c⁻¹ * (c * (lower + upper)) := by
        field_simp [hc.ne']
      _ ≤ c⁻¹ * (chord + Ctransport * outside) :=
        mul_le_mul_of_nonneg_left hcoercive hcInv
  have hpair : lower + vq ≤ (1 + Cv) * (lower + upper) := by
    nlinarith [hvq, mul_nonneg hCv hlower]
  have hnormScaled :
      (1 + Cv) * (lower + upper) ≤
        (1 + Cv) * (c⁻¹ * (chord + Ctransport * outside)) :=
    mul_le_mul_of_nonneg_left hnorm (by linarith)
  calc
    lower + vq + outside ≤
        (1 + Cv) * (lower + upper) + outside :=
      by linarith
    _ ≤ (1 + Cv) * (c⁻¹ * (chord + Ctransport * outside)) + outside :=
      by linarith
    _ = ((1 + Cv) * c⁻¹) * chord +
        (((1 + Cv) * c⁻¹) * Ctransport + 1) * outside := by ring
    _ ≤ ((1 + Cv) * c⁻¹) * (Cchord * cycle) +
        (((1 + Cv) * c⁻¹) * Ctransport + 1) * (Cout * cycle) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hchord hscale)
        (mul_le_mul_of_nonneg_left houtside houtScale)
    _ = (((1 + Cv) * c⁻¹) * Cchord +
        (((1 + Cv) * c⁻¹) * Ctransport + 1) * Cout) * cycle := by ring

private theorem eventually_abs_le_abs_add_one_of_tendsto
    {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (nhds a)) :
    ∀ᶠ n in atTop, |f n| ≤ |a| + 1 := by
  have habs : Tendsto (fun n ↦ |f n|) atTop (nhds |a|) :=
    (continuous_abs.tendsto a).comp hf
  exact (habs.eventually (eventually_lt_nhds (by linarith))).mono
    fun _ h ↦ h.le

/-- A fixed lower bound for the separation of the two labelled-root
intervals. -/
private theorem exceptional_rootGap_lower
    {mu : Fin 6 → ℝ}
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (mu 1) (mu 2))
    (hsigma : sigma ∈ Ioo (mu 3) (mu 4)) :
    mu 3 - mu 2 ≤ sigma - rho := by
  linarith [hrho.2, hsigma.1]

/-- Algebraic conversion from an omitted-mass/root-gap comparison to the
`v q²` term. -/
private theorem omittedMass_mul_divSq_le_weightedNormal
    {v d z gap gapMin C : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hvd : v ≤ C * d) (hgapMin : 0 < gapMin)
    (hgap : gapMin ≤ gap) :
    v * (-z / gap) ^ 2 ≤
      (C / gapMin ^ 2) * (d * z ^ 2) := by
  have hgapPos : 0 < gap := hgapMin.trans_le hgap
  have hgapSq : gapMin ^ 2 ≤ gap ^ 2 :=
    pow_le_pow_left₀ hgapMin.le hgap 2
  have hfrac : z ^ 2 / gap ^ 2 ≤ z ^ 2 / gapMin ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg z) (sq_pos_of_pos hgapMin) hgapSq
  have hleft : 0 ≤ z ^ 2 / gap ^ 2 :=
    div_nonneg (sq_nonneg z) (sq_nonneg gap)
  have hright : 0 ≤ C * d := mul_nonneg hC hd
  calc
    v * (-z / gap) ^ 2 = v * (z ^ 2 / gap ^ 2) := by ring
    _ ≤ (C * d) * (z ^ 2 / gapMin ^ 2) :=
      mul_le_mul hvd hfrac hleft hright
    _ = (C / gapMin ^ 2) * (d * z ^ 2) := by ring

/-! ## Endpoint-unit bounds and `v q²` comparisons -/

/-- On an upper exceptional tail, the right endpoint recovery unit is
eventually bounded.  This uses only coefficient/energy convergence and
`sigma → mu 4`; it is independent of the adapted descent. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptional_endpointUnit_le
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeUpperRightEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n) ≤ C := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam completion hcard (N + n))
  let cubicEval : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu
      (orderedCompletionRetraction hlam completion hcard (N + n))).eval (mu 4)
  have henergy : Tendsto energy atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (orderedCompletionRetraction hlam completion hcard (N + n))) atTop
      (nhds completion.cEven) := by
    have h := completion.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic : Tendsto cubicEval atTop
      (nhds (threeStepLimitEval completion.cEven (mu 4))) := by
    simpa [cubicEval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 4)
  have hcubicNe : threeStepLimitEval completion.cEven (mu 4) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 4
  have hsigmaGap : Tendsto (fun n ↦ sigma n - mu 3) atTop
      (nhds (mu 4 - mu 3)) := by
    simpa [mu] using hsigma.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ mu 3) atTop (nhds (mu 3)))
  have h43 : mu 4 - mu 3 ≠ 0 := by
    exact sub_ne_zero.mpr
      (orderedCompletionSpectrum_strictMono hlam completion hcard
        (show (3 : Fin 6) < 4 by decide)).ne'
  have hden : Tendsto (fun n ↦ cubicEval n * (sigma n - mu 3)) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 4) *
        (mu 4 - mu 3))) := hcubic.mul hsigmaGap
  have hdenNe : threeStepLimitEval completion.cEven (mu 4) *
      (mu 4 - mu 3) ≠ 0 := mul_ne_zero hcubicNe h43
  have hdenInv := hden.inv₀ hdenNe
  have henergyBound := eventually_abs_le_abs_add_one_of_tendsto henergy
  have hdenBound := eventually_abs_le_abs_add_one_of_tendsto hdenInv
  have h14 : mu 1 < mu 4 :=
    orderedCompletionSpectrum_strictMono hlam completion hcard
      (show (1 : Fin 6) < 4 by decide)
  let C := (|completion.energy| + 1) * |sixNodeNodalWeight mu 4| *
    (mu 4 - mu 1) *
      (|(threeStepLimitEval completion.cEven (mu 4) *
          (mu 4 - mu 3))⁻¹| + 1)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by positivity) (abs_nonneg _)) (sub_nonneg.mpr h14.le))
      (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [henergyBound, hdenBound] with n hEn hDn
  have hrhoBound : |mu 4 - rho n| ≤ mu 4 - mu 1 := by
    have hrho : rho n ∈ Ioo (mu 1) (mu 2) := by
      simpa only [mu] using (factorData.root0 n).2.1
    have h24 := orderedCompletionSpectrum_strictMono
      hlam completion hcard (show (2 : Fin 6) < 4 by decide)
    change mu 2 < mu 4 at h24
    rw [abs_of_nonneg (sub_nonneg.mpr (hrho.2.trans h24).le)]
    linarith [hrho.1]
  calc
    sixNodeUpperRightEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n) ≤
        |sixNodeUpperRightEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n)| := le_abs_self _
    _ = |energy n| * |sixNodeNodalWeight mu 4| * |mu 4 - rho n| *
        |(cubicEval n * (sigma n - mu 3))⁻¹| := by
      unfold sixNodeUpperRightEndpointRecoveryUnit
      rw [(factorData.block n).phase0_canonical.energy_eq,
        (factorData.block n).phase0_canonical.cubic_eq]
      simp only [sixNodeCanonicalWeightOrbit_zero]
      change |energy n * sixNodeNodalWeight mu 4 * (mu 4 - rho n) /
          (cubicEval n * (sigma n - mu 3))| = _
      simp only [div_eq_mul_inv, abs_mul]
    _ ≤ C := by
      dsimp only [C]
      have hpre : 0 ≤
          (|completion.energy| + 1) * |sixNodeNodalWeight mu 4| *
            (mu 4 - mu 1) := by positivity
      calc
        |energy n| * |sixNodeNodalWeight mu 4| * |mu 4 - rho n| *
              |(cubicEval n * (sigma n - mu 3))⁻¹| ≤
            ((|completion.energy| + 1) * |sixNodeNodalWeight mu 4| *
              (mu 4 - mu 1)) *
                |(cubicEval n * (sigma n - mu 3))⁻¹| := by
          gcongr
        _ ≤ ((|completion.energy| + 1) * |sixNodeNodalWeight mu 4| *
              (mu 4 - mu 1)) *
            (|(threeStepLimitEval completion.cEven (mu 4) *
              (mu 4 - mu 3))⁻¹| + 1) :=
          mul_le_mul_of_nonneg_left hDn hpre

/-- Reflected endpoint-unit bound. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptional_endpointUnit_le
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeLowerLeftEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n) ≤ C := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam completion hcard (N + n))
  let cubicEval : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu
      (orderedCompletionRetraction hlam completion hcard (N + n))).eval (mu 1)
  have henergy : Tendsto energy atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (orderedCompletionRetraction hlam completion hcard (N + n))) atTop
      (nhds completion.cEven) := by
    have h := completion.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic : Tendsto cubicEval atTop
      (nhds (threeStepLimitEval completion.cEven (mu 1))) := by
    simpa [cubicEval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 1)
  have hcubicNe : threeStepLimitEval completion.cEven (mu 1) ≠ 0 := by
    simpa [mu] using completion.ordered_even_eval_ne_zero hlam hcard 1
  have hrhoGap : Tendsto (fun n ↦ mu 2 - rho n) atTop
      (nhds (mu 2 - mu 1)) := by
    simpa [mu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ mu 2) atTop (nhds (mu 2))).sub hrho
  have h21 : mu 2 - mu 1 ≠ 0 := by
    exact sub_ne_zero.mpr
      (orderedCompletionSpectrum_strictMono hlam completion hcard
        (show (1 : Fin 6) < 2 by decide)).ne'
  have hden : Tendsto (fun n ↦ cubicEval n * (mu 2 - rho n)) atTop
      (nhds (threeStepLimitEval completion.cEven (mu 1) *
        (mu 2 - mu 1))) := hcubic.mul hrhoGap
  have hdenNe : threeStepLimitEval completion.cEven (mu 1) *
      (mu 2 - mu 1) ≠ 0 := mul_ne_zero hcubicNe h21
  have hdenInv := hden.inv₀ hdenNe
  have henergyBound := eventually_abs_le_abs_add_one_of_tendsto henergy
  have hdenBound := eventually_abs_le_abs_add_one_of_tendsto hdenInv
  have h14 : mu 1 < mu 4 :=
    orderedCompletionSpectrum_strictMono hlam completion hcard
      (show (1 : Fin 6) < 4 by decide)
  let C := (|completion.energy| + 1) * |sixNodeNodalWeight mu 1| *
    (mu 4 - mu 1) *
      (|(threeStepLimitEval completion.cEven (mu 1) *
          (mu 2 - mu 1))⁻¹| + 1)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by positivity) (abs_nonneg _)) (sub_nonneg.mpr h14.le))
      (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [henergyBound, hdenBound] with n hEn hDn
  have hsigmaBound : |sigma n - mu 1| ≤ mu 4 - mu 1 := by
    have hsigma : sigma n ∈ Ioo (mu 3) (mu 4) := by
      simpa only [mu] using (factorData.root0 n).2.2
    have h13 := orderedCompletionSpectrum_strictMono
      hlam completion hcard (show (1 : Fin 6) < 3 by decide)
    change mu 1 < mu 3 at h13
    rw [abs_of_nonneg (sub_nonneg.mpr (h13.trans hsigma.1).le)]
    linarith [hsigma.2]
  calc
    sixNodeLowerLeftEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n) ≤
        |sixNodeLowerLeftEndpointRecoveryUnit
          (factorData.block n).phase0 (rho n) (sigma n)| := le_abs_self _
    _ = |energy n| * |sixNodeNodalWeight mu 1| * |sigma n - mu 1| *
        |(cubicEval n * (mu 2 - rho n))⁻¹| := by
      unfold sixNodeLowerLeftEndpointRecoveryUnit
      rw [(factorData.block n).phase0_canonical.energy_eq,
        (factorData.block n).phase0_canonical.cubic_eq]
      simp only [sixNodeCanonicalWeightOrbit_zero]
      change |energy n * sixNodeNodalWeight mu 1 * (sigma n - mu 1) /
          (cubicEval n * (mu 2 - rho n))| = _
      simp only [div_eq_mul_inv, abs_mul]
    _ ≤ C := by
      dsimp only [C]
      have hpre : 0 ≤
          (|completion.energy| + 1) * |sixNodeNodalWeight mu 1| *
            (mu 4 - mu 1) := by positivity
      calc
        |energy n| * |sixNodeNodalWeight mu 1| * |sigma n - mu 1| *
              |(cubicEval n * (mu 2 - rho n))⁻¹| ≤
            ((|completion.energy| + 1) * |sixNodeNodalWeight mu 1| *
              (mu 4 - mu 1)) *
                |(cubicEval n * (mu 2 - rho n))⁻¹| := by
          gcongr
        _ ≤ ((|completion.energy| + 1) * |sixNodeNodalWeight mu 1| *
              (mu 4 - mu 1)) *
            (|(threeStepLimitEval completion.cEven (mu 1) *
              (mu 2 - mu 1))⁻¹| + 1) :=
          mul_le_mul_of_nonneg_left hDn hpre

/-- The source term `v q²` is eventually dominated by the upper
gap-weighted incoming normal already controlled by signed-chord coercivity. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptional_vq_le_weightedIncomingNormal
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          factorData.upperExceptionalPhysicalQ n ^ 2 ≤
        C * (sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
            factorData.upperIncomingNormal n ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨Cunit, hCunit, hunit⟩ :=
    factorData.exists_eventually_upperExceptional_endpointUnit_le
      hlam hblock completion hcard hsigma
  let gapMin := mu 3 - mu 2
  have hgapMin : 0 < gapMin := sub_pos.mpr hord.2.2.1
  let C := Cunit / gapMin ^ 2
  have hC : 0 ≤ C := div_nonneg hCunit (sq_nonneg gapMin)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hunit] with n hunitN
  let block := factorData.block n
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeUpperRootGapWeight mu (sigma n)
  let z := factorData.upperIncomingNormal n
  let gap := sigma n - rho n
  have hrho : rho n ∈ Ioo (mu 1) (mu 2) := by
    simpa only [mu] using (factorData.root0 n).2.1
  have hsigmaN : sigma n ∈ Ioo (mu 3) (mu 4) := by
    simpa only [mu] using (factorData.root0 n).2.2
  have hfactor : block.phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      block.phase0.secondKind_monic (factorData.root0 n).1
  have hK (i : Fin 6) : block.phase0.secondKind.eval (mu i) ≠ 0 :=
    block.phaseZero_secondKind_eval_node_ne_zero hord (factorData.root0 n) i
  have hcubic4 := block.phaseZero_cubic_eval_node_ne_zero 4
    (sixNodeNodalWeight_four_neg hord).ne (hK 4)
  have hvEq : v = d *
      sixNodeUpperRightEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) := by
    have h := block.phase0.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor hcubic4 hsigmaN.1.ne'
    rw [congrFun block.phase0_canonical.weight_eq 4] at h
    simpa [v, d, block, mu, sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h
  have hd : 0 ≤ d := sixNodeUpperRootGapWeight_nonneg
    ⟨hsigmaN.1.le, hsigmaN.2.le⟩
  have hvd : v ≤ Cunit * d := by
    rw [hvEq]
    simpa [block, mul_comm] using mul_le_mul_of_nonneg_left hunitN hd
  have hgap := exceptional_rootGap_lower hrho hsigmaN
  have hbound := omittedMass_mul_divSq_le_weightedNormal
    (v := v) (d := d) (z := z) (gap := gap)
      (gapMin := gapMin) (C := Cunit)
      hd hCunit hvd hgapMin hgap
  change v * (-z / gap) ^ 2 ≤ C * (d * z ^ 2)
  simpa [C] using hbound

/-- Reflected `v q²` comparison. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptional_vq_le_weightedIncomingNormal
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          factorData.lowerExceptionalPhysicalQ n ^ 2 ≤
        C * (sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
            factorData.lowerIncomingNormal n ^ 2) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨Cunit, hCunit, hunit⟩ :=
    factorData.exists_eventually_lowerExceptional_endpointUnit_le
      hlam hblock completion hcard hrho
  let gapMin := mu 3 - mu 2
  have hgapMin : 0 < gapMin := sub_pos.mpr hord.2.2.1
  let C := Cunit / gapMin ^ 2
  have hC : 0 ≤ C := div_nonneg hCunit (sq_nonneg gapMin)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hunit] with n hunitN
  let block := factorData.block n
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let d := sixNodeLowerRootGapWeight mu (rho n)
  let z := factorData.lowerIncomingNormal n
  let gap := sigma n - rho n
  have hrhoN : rho n ∈ Ioo (mu 1) (mu 2) := by
    simpa only [mu] using (factorData.root0 n).2.1
  have hsigma : sigma n ∈ Ioo (mu 3) (mu 4) := by
    simpa only [mu] using (factorData.root0 n).2.2
  have hfactor : block.phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      block.phase0.secondKind_monic (factorData.root0 n).1
  have hK (i : Fin 6) : block.phase0.secondKind.eval (mu i) ≠ 0 :=
    block.phaseZero_secondKind_eval_node_ne_zero hord (factorData.root0 n) i
  have hcubic1 := block.phaseZero_cubic_eval_node_ne_zero 1
    (sixNodeNodalWeight_one_pos hord).ne' (hK 1)
  have hvEq : v = d *
      sixNodeLowerLeftEndpointRecoveryUnit
        block.phase0 (rho n) (sigma n) := by
    have h := block.phase0.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor hcubic1 hrhoN.2.ne
    rw [congrFun block.phase0_canonical.weight_eq 1] at h
    simpa [v, d, block, mu, sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h
  have hd : 0 ≤ d := sixNodeLowerRootGapWeight_nonneg
    ⟨hrhoN.1.le, hrhoN.2.le⟩
  have hvd : v ≤ Cunit * d := by
    rw [hvEq]
    simpa [block, mul_comm] using mul_le_mul_of_nonneg_left hunitN hd
  have hgap := exceptional_rootGap_lower hrhoN hsigma
  have hbound := omittedMass_mul_divSq_le_weightedNormal
    (v := v) (d := d) (z := z) (gap := gap)
      (gapMin := gapMin) (C := Cunit)
      hd hCunit hvd hgapMin hgap
  change v * (-z / gap) ^ 2 ≤ C * (d * z ^ 2)
  simpa [C] using hbound

/-! ## summability exports -/

/-- The complete upper exceptional energy
`d_theta a² + v q² + external mass` is summable.  No adapted-coordinate
descent or multiplier sign is assumed. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailEnergy_summable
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
    Summable (sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData) := by
  have hweighted :=
    completion.shifted_sixNode_weightedIncomingNormals_summable
      hlam hblock hcard factorData
  have ha : Summable (fun n ↦
      sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n *
        factorData.upperExceptionalPhysicalA n ^ 2) := by
    simpa [sixNodeUpperExceptionalPivotDissipation,
      sixNodeLowerRootGapWeight,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA]
      using hweighted.1
  obtain ⟨C, _hC, hvqBound⟩ :=
    factorData.exists_eventually_upperExceptional_vq_le_weightedIncomingNormal
      hlam hblock completion hcard hsigma
  have hvqMajor : Summable (fun n ↦
      C * (sixNodeUpperRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
        factorData.upperIncomingNormal n ^ 2)) := hweighted.2.mul_left C
  have hvq : Summable (fun n ↦
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        factorData.upperExceptionalPhysicalQ n ^ 2) := by
    apply hvqMajor.of_norm_bounded_eventually_nat
    filter_upwards [hvqBound] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hn
    · exact mul_nonneg
        (by
          have h := (factorData.block n).weight_positive (0 : Fin 4) 4
          simpa [sixNodeUpperExceptionalOmittedMass,
            sixNodeCanonicalWeightOrbit] using h.le)
        (sq_nonneg _)
  have hout : Summable (fun n ↦
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) := by
    have hshift := (summable_nat_add_iff N).2 completion.even_outside_summable
    simpa [Nat.mul_add, Nat.add_comm] using hshift
  change Summable (fun n ↦
    sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n *
        factorData.upperExceptionalPhysicalA n ^ 2 +
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        factorData.upperExceptionalPhysicalQ n ^ 2 +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))))
  exact (ha.add hvq).add hout

/-- Reflected exceptional energy summability. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailEnergy_summable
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
    Summable (sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData) := by
  have hweighted :=
    completion.shifted_sixNode_weightedIncomingNormals_summable
      hlam hblock hcard factorData
  have ha : Summable (fun n ↦
      sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n *
        factorData.lowerExceptionalPhysicalA n ^ 2) := by
    simpa [sixNodeLowerExceptionalPivotDissipation,
      sixNodeUpperRootGapWeight,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA]
      using hweighted.2
  obtain ⟨C, _hC, hvqBound⟩ :=
    factorData.exists_eventually_lowerExceptional_vq_le_weightedIncomingNormal
      hlam hblock completion hcard hrho
  have hvqMajor : Summable (fun n ↦
      C * (sixNodeLowerRootGapWeight
          (orderedCompletionSpectrum hlam completion hcard) (rho n) *
        factorData.lowerIncomingNormal n ^ 2)) := hweighted.1.mul_left C
  have hvq : Summable (fun n ↦
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        factorData.lowerExceptionalPhysicalQ n ^ 2) := by
    apply hvqMajor.of_norm_bounded_eventually_nat
    filter_upwards [hvqBound] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hn
    · exact mul_nonneg
        (by
          have h := (factorData.block n).weight_positive (0 : Fin 4) 1
          simpa [sixNodeLowerExceptionalOmittedMass,
            sixNodeCanonicalWeightOrbit] using h.le)
        (sq_nonneg _)
  have hout : Summable (fun n ↦
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) := by
    have hshift := (summable_nat_add_iff N).2 completion.even_outside_summable
    simpa [Nat.mul_add, Nat.add_comm] using hshift
  change Summable (fun n ↦
    sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n *
        factorData.lowerExceptionalPhysicalA n ^ 2 +
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        factorData.lowerExceptionalPhysicalQ n ^ 2 +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))))
  exact (ha.add hvq).add hout

/-! ## Quantitative tails -/

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailEnergy_nonnegative
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n := by
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg
        (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    · exact mul_nonneg
        (by
          have h := (factorData.block n).weight_positive (0 : Fin 4) 4
          simpa [sixNodeUpperExceptionalOmittedMass,
            sixNodeCanonicalWeightOrbit] using h.le)
        (sq_nonneg _)
  · unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Pointwise quantitative form of the six-node normal form: on the upper exceptional
tail, the complete local energy is eventually bounded by one even-cycle
ambient energy increment. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalTailEnergy_le_evenCycleEnergyIncrement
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
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n ≤
        K * (threeStepOrbitEnergy lam y (2 * (N + n + 1)) -
          threeStepOrbitEnergy lam y (2 * (N + n))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let lower : ℕ → ℝ := fun n ↦
    sixNodeLowerRootGapWeight mu (rho n) *
      factorData.lowerIncomingNormal n ^ 2
  let upper : ℕ → ℝ := fun n ↦
    sixNodeUpperRootGapWeight mu (sigma n) *
      factorData.upperIncomingNormal n ^ 2
  let vq : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      factorData.upperExceptionalPhysicalQ n ^ 2
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  let chord : ℕ → ℝ := fun n ↦
    threeStepSameParityChordSq y (2 * (N + n))
  let cycle : ℕ → ℝ := fun n ↦
    threeStepOrbitEnergy lam y (2 * (N + n + 1)) -
      threeStepOrbitEnergy lam y (2 * (N + n))
  obtain ⟨c, Ctransport, hc, hCtransport, hcoercive0⟩ :=
    completion.exists_shifted_sixNode_actualChord_add_outsideMass_rootNormalCoercive
      hlam hblock hcard factorData
  have hcoercive : ∀ᶠ n in atTop,
      c * (lower n + upper n) ≤ chord n + Ctransport * outside n := by
    simpa [lower, upper, chord, outside, mu,
      sixNodeWeightedRootNormalSq] using hcoercive0
  obtain ⟨Cv, hCv, hvq0⟩ :=
    factorData.exists_eventually_upperExceptional_vq_le_weightedIncomingNormal
      hlam hblock completion hcard hsigma
  have hvqBound : ∀ᶠ n in atTop, vq n ≤ Cv * upper n := by
    simpa [vq, upper, mu] using hvq0
  obtain ⟨Cout, hCout, hout0⟩ :=
    completion.exists_eventually_even_outsideMass_le_energyIncrement hblock
  have houtFirst : ∀ᶠ n in atTop,
      outside n ≤ Cout *
        (threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
          threeStepOrbitEnergy lam y (2 * (N + n))) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hout0
    exact eventually_atTop.mpr ⟨M, fun n hn ↦ by
      simpa [outside, Nat.mul_add, Nat.add_assoc] using
        hM (N + n) (by omega)⟩
  let Cchord := (threeStepOrbitEnergy lam y 0)⁻¹
  have hCchord : 0 ≤ Cchord :=
    inv_nonneg.mpr (threeStepOrbit_energy_pos hblock 0).le
  have hfirstCycle (n : ℕ) :
      threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
          threeStepOrbitEnergy lam y (2 * (N + n)) ≤ cycle n := by
    dsimp only [cycle]
    have hmono := threeStepOrbit_energy_mono hblock
      (show 2 * (N + n) + 1 ≤ 2 * (N + n + 1) by omega)
    linarith
  have hchordBound (n : ℕ) : chord n ≤ Cchord * cycle n := by
    calc
      chord n ≤ Cchord *
          (threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
            threeStepOrbitEnergy lam y (2 * (N + n))) := by
        simpa [chord, Cchord] using
          threeStepSameParityChordSq_le_energyIncrement hblock (2 * (N + n))
      _ ≤ Cchord * cycle n :=
        mul_le_mul_of_nonneg_left (hfirstCycle n) hCchord
  have houtBound : ∀ᶠ n in atTop, outside n ≤ Cout * cycle n := by
    filter_upwards [houtFirst] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_left (hfirstCycle n) hCout)
  let K := ((1 + Cv) * c⁻¹) * Cchord +
    (((1 + Cv) * c⁻¹) * Ctransport + 1) * Cout
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hcoercive, hvqBound, houtBound] with n hcoerciveN hvqN houtN
  have hlower : 0 ≤ lower n := by
    exact mul_nonneg
      (sixNodeLowerRootGapWeight_nonneg
        ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩)
      (sq_nonneg _)
  have hupper : 0 ≤ upper n := by
    exact mul_nonneg
      (sixNodeUpperRootGapWeight_nonneg
        ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩)
      (sq_nonneg _)
  have hbound := exceptionalTailEnergy_le_cycle_of_bounds
    hc hCtransport hCv hlower hupper hvqN hcoerciveN
      (hchordBound n) houtN
  have htailEq :
      sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n =
        lower n + vq n + outside n := by
    simp [sixNodeUpperExceptionalTailEnergy, lower, vq, outside, mu,
      sixNodeUpperExceptionalPivotDissipation,
      sixNodeLowerRootGapWeight,
      SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA]
  rw [htailEq]
  simpa [K] using hbound

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailEnergy_nonnegative
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n := by
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg
        (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    · exact mul_nonneg
        (by
          have h := (factorData.block n).weight_positive (0 : Fin 4) 1
          simpa [sixNodeLowerExceptionalOmittedMass,
            sixNodeCanonicalWeightOrbit] using h.le)
        (sq_nonneg _)
  · unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Order-reflected pointwise energy-increment bound. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalTailEnergy_le_evenCycleEnergyIncrement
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
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n ≤
        K * (threeStepOrbitEnergy lam y (2 * (N + n + 1)) -
          threeStepOrbitEnergy lam y (2 * (N + n))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let pivot : ℕ → ℝ := fun n ↦
    sixNodeUpperRootGapWeight mu (sigma n) *
      factorData.upperIncomingNormal n ^ 2
  let transverse : ℕ → ℝ := fun n ↦
    sixNodeLowerRootGapWeight mu (rho n) *
      factorData.lowerIncomingNormal n ^ 2
  let vq : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      factorData.lowerExceptionalPhysicalQ n ^ 2
  let outside : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  let chord : ℕ → ℝ := fun n ↦
    threeStepSameParityChordSq y (2 * (N + n))
  let cycle : ℕ → ℝ := fun n ↦
    threeStepOrbitEnergy lam y (2 * (N + n + 1)) -
      threeStepOrbitEnergy lam y (2 * (N + n))
  obtain ⟨c, Ctransport, hc, hCtransport, hcoercive0⟩ :=
    completion.exists_shifted_sixNode_actualChord_add_outsideMass_rootNormalCoercive
      hlam hblock hcard factorData
  have hcoercive : ∀ᶠ n in atTop,
      c * (pivot n + transverse n) ≤ chord n + Ctransport * outside n := by
    simpa [pivot, transverse, chord, outside, mu,
      sixNodeWeightedRootNormalSq, add_comm] using hcoercive0
  obtain ⟨Cv, hCv, hvq0⟩ :=
    factorData.exists_eventually_lowerExceptional_vq_le_weightedIncomingNormal
      hlam hblock completion hcard hrho
  have hvqBound : ∀ᶠ n in atTop, vq n ≤ Cv * transverse n := by
    simpa [vq, transverse, mu] using hvq0
  obtain ⟨Cout, hCout, hout0⟩ :=
    completion.exists_eventually_even_outsideMass_le_energyIncrement hblock
  have houtFirst : ∀ᶠ n in atTop,
      outside n ≤ Cout *
        (threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
          threeStepOrbitEnergy lam y (2 * (N + n))) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hout0
    exact eventually_atTop.mpr ⟨M, fun n hn ↦ by
      simpa [outside, Nat.mul_add, Nat.add_assoc] using
        hM (N + n) (by omega)⟩
  let Cchord := (threeStepOrbitEnergy lam y 0)⁻¹
  have hCchord : 0 ≤ Cchord :=
    inv_nonneg.mpr (threeStepOrbit_energy_pos hblock 0).le
  have hfirstCycle (n : ℕ) :
      threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
          threeStepOrbitEnergy lam y (2 * (N + n)) ≤ cycle n := by
    dsimp only [cycle]
    have hmono := threeStepOrbit_energy_mono hblock
      (show 2 * (N + n) + 1 ≤ 2 * (N + n + 1) by omega)
    linarith
  have hchordBound (n : ℕ) : chord n ≤ Cchord * cycle n := by
    calc
      chord n ≤ Cchord *
          (threeStepOrbitEnergy lam y (2 * (N + n) + 1) -
            threeStepOrbitEnergy lam y (2 * (N + n))) := by
        simpa [chord, Cchord] using
          threeStepSameParityChordSq_le_energyIncrement hblock (2 * (N + n))
      _ ≤ Cchord * cycle n :=
        mul_le_mul_of_nonneg_left (hfirstCycle n) hCchord
  have houtBound : ∀ᶠ n in atTop, outside n ≤ Cout * cycle n := by
    filter_upwards [houtFirst] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_left (hfirstCycle n) hCout)
  let K := ((1 + Cv) * c⁻¹) * Cchord +
    (((1 + Cv) * c⁻¹) * Ctransport + 1) * Cout
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hcoercive, hvqBound, houtBound] with n hcoerciveN hvqN houtN
  have hpivot : 0 ≤ pivot n := by
    exact mul_nonneg
      (sixNodeUpperRootGapWeight_nonneg
        ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩)
      (sq_nonneg _)
  have htransverse : 0 ≤ transverse n := by
    exact mul_nonneg
      (sixNodeLowerRootGapWeight_nonneg
        ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩)
      (sq_nonneg _)
  have hbound := exceptionalTailEnergy_le_cycle_of_bounds
    hc hCtransport hCv hpivot htransverse hvqN hcoerciveN
      (hchordBound n) houtN
  have htailEq :
      sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n =
        pivot n + vq n + outside n := by
    simp [sixNodeLowerExceptionalTailEnergy, pivot, vq, outside, mu,
      sixNodeLowerExceptionalPivotDissipation,
      sixNodeUpperRootGapWeight,
      SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA]
  rw [htailEq]
  simpa [K] using hbound

/-- A nonnegative summable sequence dominated by the even-cycle increment
has absolute tail bounded by the remaining even energy defect. -/
private theorem eventually_absoluteTail_le_completionEnergyDefect_of_evenCycle
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    {e : ℕ → ℝ} {K : ℝ}
    (hsum : Summable e) (hnonneg : ∀ n, 0 ≤ e n)
    (hbound : ∀ᶠ n in atTop,
      e n ≤ K * (threeStepOrbitEnergy lam y (2 * (N + n + 1)) -
        threeStepOrbitEnergy lam y (2 * (N + n)))) :
    ∀ᶠ n in atTop,
      absoluteTail e n ≤ K * fiveNodeCompletionEnergyDefect completion (N + n) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
  let cycleTail : ℕ → ℝ := fun k ↦
    threeStepOrbitEnergy lam y (2 * (N + (n + k) + 1)) -
      threeStepOrbitEnergy lam y (2 * (N + (n + k)))
  have hcycle : HasSum cycleTail
      (fiveNodeCompletionEnergyDefect completion (N + n)) := by
    simpa [cycleTail, fiveNodeCompletionEnergyDefect, Nat.add_assoc] using
      threeStepOrbit_evenCycle_energyIncrement_hasSum
        hblock completion (N + n)
  have hcycleK : HasSum (fun k ↦ K * cycleTail k)
      (K * fiveNodeCompletionEnergyDefect completion (N + n)) :=
    hcycle.mul_left K
  have heShift : Summable (fun k ↦ e (n + k)) := by
    have h := (summable_nat_add_iff n).2 hsum
    simpa [Nat.add_comm] using h
  have hpoint (k : ℕ) : e (n + k) ≤ K * cycleTail k := by
    simpa [cycleTail, Nat.add_assoc] using hM (n + k) (by omega)
  calc
    absoluteTail e n = ∑' k, e (n + k) := by
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact abs_of_nonneg (hnonneg (n + k))
    _ ≤ ∑' k, K * cycleTail k :=
      Summable.tsum_le_tsum hpoint heShift hcycleK.summable
    _ = K * fiveNodeCompletionEnergyDefect completion (N + n) :=
      hcycleK.tsum_eq

/-- Monotonicity of absolute tails under a pointwise comparison of
nonnegative summable sequences. -/
private theorem absoluteTail_le_of_nonnegative_summable_le
    {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hfg : ∀ n, f n ≤ g n) (n : ℕ) :
    absoluteTail f n ≤ absoluteTail g n := by
  have hfShift : Summable (fun k ↦ f (n + k)) := by
    have h := (summable_nat_add_iff n).2 hf
    simpa [Nat.add_comm] using h
  have hgShift : Summable (fun k ↦ g (n + k)) := by
    have h := (summable_nat_add_iff n).2 hg
    simpa [Nat.add_comm] using h
  calc
    absoluteTail f n = ∑' k, f (n + k) := by
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact abs_of_nonneg (hf0 (n + k))
    _ ≤ ∑' k, g (n + k) :=
      Summable.tsum_le_tsum (fun k ↦ hfg (n + k)) hfShift hgShift
    _ = absoluteTail g n := by
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact (abs_of_nonneg (hg0 (n + k))).symm

/-- Six-node normal form in scalar form: multiplying a nonnegative summable density by
a nonnegative coefficient tending to zero upgrades an `O(X)` absolute-tail
bound to `o(X)`. -/
private theorem absoluteTail_mul_isLittleO_of_tendsto_zero_of_tail_le
    {v f X : ℕ → ℝ}
    (hv : Tendsto v atTop (nhds 0))
    (hv0 : ∀ n, 0 ≤ v n) (hf0 : ∀ n, 0 ≤ f n)
    (hf : Summable f) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (htail : ∀ᶠ n in atTop, absoluteTail f n ≤ C * X n) :
    absoluteTail (fun n ↦ v n * f n) =o[atTop] X := by
  apply IsLittleO.of_bound
  intro ε hε
  let δ := ε / (C + 1)
  have hden : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  have hvAbs : Tendsto (fun n ↦ |v n|) atTop (nhds 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp hv
  have hvSmall0 : ∀ᶠ n in atTop, |v n| ≤ δ :=
    (hvAbs.eventually (eventually_lt_nhds hδ)).mono fun _ hn ↦ hn.le
  obtain ⟨M, hM⟩ := eventually_atTop.mp hvSmall0
  have hvSmall : ∀ᶠ n in atTop, ∀ k, |v (n + k)| ≤ δ :=
    eventually_atTop.mpr ⟨M, fun n hn k ↦ hM (n + k) (by omega)⟩
  have hratio : δ * C ≤ ε := by
    calc
      δ * C = ε * (C / (C + 1)) := by
        dsimp [δ]
        field_simp [hden.ne']
      _ ≤ ε * 1 := by
        exact mul_le_mul_of_nonneg_left
          ((div_le_one hden).2 (by linarith)) hε.le
      _ = ε := by ring
  filter_upwards [hvSmall, hX, htail] with n hvn hXn htailn
  have hfShift : Summable (fun k ↦ f (n + k)) := by
    have h := (summable_nat_add_iff n).2 hf
    simpa [Nat.add_comm] using h
  have hprod0 (k : ℕ) : 0 ≤ v (n + k) * f (n + k) :=
    mul_nonneg (hv0 _) (hf0 _)
  have hprodLe (k : ℕ) : v (n + k) * f (n + k) ≤ δ * f (n + k) := by
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hvn k)) (hf0 _)
  have hprodSum : Summable (fun k ↦ v (n + k) * f (n + k)) :=
    Summable.of_nonneg_of_le hprod0 hprodLe (hfShift.mul_left δ)
  have hδsum : HasSum (fun k ↦ δ * f (n + k))
      (δ * ∑' k, f (n + k)) := hfShift.hasSum.mul_left δ
  have htailMul : absoluteTail (fun m ↦ v m * f m) n ≤
      δ * absoluteTail f n := by
    calc
      absoluteTail (fun m ↦ v m * f m) n =
          ∑' k, v (n + k) * f (n + k) := by
        unfold absoluteTail
        apply tsum_congr
        intro k
        exact abs_of_nonneg (hprod0 k)
      _ ≤ ∑' k, δ * f (n + k) :=
        Summable.tsum_le_tsum hprodLe hprodSum (hfShift.mul_left δ)
      _ = δ * ∑' k, f (n + k) := hδsum.tsum_eq
      _ = δ * absoluteTail f n := by
        congr 1
        unfold absoluteTail
        apply tsum_congr
        intro k
        exact (abs_of_nonneg (hf0 (n + k))).symm
  have htailMul0 : 0 ≤ absoluteTail (fun m ↦ v m * f m) n :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg htailMul0,
    Real.norm_eq_abs, abs_of_nonneg hXn]
  calc
    absoluteTail (fun m ↦ v m * f m) n ≤ δ * absoluteTail f n := htailMul
    _ ≤ δ * (C * X n) := mul_le_mul_of_nonneg_left htailn hδ.le
    _ = (δ * C) * X n := by ring
    _ ≤ ε * X n := mul_le_mul_of_nonneg_right hratio hXn

/-- Tail estimate on the upper exceptional face: the full absolute tail
`sum_{k≥n} (d_theta a² + v q² + outsideMass)` is `O(X_n)`. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_upperExceptionalTailEnergy_absoluteTail_le_energyDefect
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
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      absoluteTail (sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData) n ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) := by
  obtain ⟨K, hK, hpoint⟩ :=
    factorData.exists_eventually_upperExceptionalTailEnergy_le_evenCycleEnergyIncrement
      hlam hblock completion hcard hsigma
  refine ⟨K, hK, ?_⟩
  exact eventually_absoluteTail_le_completionEnergyDefect_of_evenCycle
    hblock completion N
      (factorData.upperExceptionalTailEnergy_summable
        hlam hblock completion hcard hsigma)
      (factorData.upperExceptionalTailEnergy_nonnegative
        hlam completion hcard) hpoint

/-- Reflected absolute-tail estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_lowerExceptionalTailEnergy_absoluteTail_le_energyDefect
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
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      absoluteTail (sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData) n ≤
        K * fiveNodeCompletionEnergyDefect completion (N + n) := by
  obtain ⟨K, hK, hpoint⟩ :=
    factorData.exists_eventually_lowerExceptionalTailEnergy_le_evenCycleEnergyIncrement
      hlam hblock completion hcard hrho
  refine ⟨K, hK, ?_⟩
  exact eventually_absoluteTail_le_completionEnergyDefect_of_evenCycle
    hblock completion N
      (factorData.lowerExceptionalTailEnergy_summable
        hlam hblock completion hcard hrho)
      (factorData.lowerExceptionalTailEnergy_nonnegative
        hlam completion hcard) hpoint

/-- Six-node normal form on the upper exceptional face. Every remainder with one extra
factor of the vanishing omitted mass has absolute tail `o(X_n)`; in
particular this is the `v² q²` term used by the adapted cancellation. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptional_v_sq_q_sq_absoluteTail_isLittleO_energyDefect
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
    absoluteTail (fun n ↦
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ^ 2 *
        factorData.upperExceptionalPhysicalQ n ^ 2) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let v : ℕ → ℝ := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N
  let f : ℕ → ℝ := fun n ↦
    v n * factorData.upperExceptionalPhysicalQ n ^ 2
  let energy : ℕ → ℝ := sixNodeUpperExceptionalTailEnergy
    hlam completion hcard N factorData
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hv0 (n : ℕ) : 0 ≤ v n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [v, sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hf0 (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (hv0 n) (sq_nonneg _)
  have henergy0 (n : ℕ) : 0 ≤ energy n := by
    exact factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have hfle (n : ℕ) : f n ≤ energy n := by
    dsimp only [f, energy]
    unfold sixNodeUpperExceptionalTailEnergy
    have hpivot := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hout : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hpivot
      (sq_nonneg (factorData.upperExceptionalPhysicalA n))]
  have henergySum : Summable energy := by
    exact factorData.upperExceptionalTailEnergy_summable
      hlam hblock completion hcard hsigma
  have hfSum : Summable f :=
    Summable.of_nonneg_of_le hf0 hfle henergySum
  obtain ⟨K, hK, henergyTail⟩ :=
    factorData.eventually_upperExceptionalTailEnergy_absoluteTail_le_energyDefect
      hlam hblock completion hcard hsigma
  have hfTail : ∀ᶠ n in atTop, absoluteTail f n ≤ K * X n := by
    filter_upwards [henergyTail] with n hn
    exact (absoluteTail_le_of_nonnegative_summable_le
      hfSum henergySum hf0 henergy0 hfle n).trans (by simpa [X] using hn)
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hlittle := absoluteTail_mul_isLittleO_of_tendsto_zero_of_tail_le
    (factorData.upperExceptionalOmittedMass_tendsto_zero
      hlam hblock completion hcard hsigma)
    hv0 hf0 hfSum hK hX hfTail
  simpa [v, f, X, pow_two, mul_assoc] using hlittle

/-- Reflected estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptional_v_sq_q_sq_absoluteTail_isLittleO_energyDefect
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
    absoluteTail (fun n ↦
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ^ 2 *
        factorData.lowerExceptionalPhysicalQ n ^ 2) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let v : ℕ → ℝ := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N
  let f : ℕ → ℝ := fun n ↦
    v n * factorData.lowerExceptionalPhysicalQ n ^ 2
  let energy : ℕ → ℝ := sixNodeLowerExceptionalTailEnergy
    hlam completion hcard N factorData
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hv0 (n : ℕ) : 0 ≤ v n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [v, sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hf0 (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (hv0 n) (sq_nonneg _)
  have henergy0 (n : ℕ) : 0 ≤ energy n := by
    exact factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have hfle (n : ℕ) : f n ≤ energy n := by
    dsimp only [f, energy]
    unfold sixNodeLowerExceptionalTailEnergy
    have hpivot := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hout : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [mul_nonneg hpivot
      (sq_nonneg (factorData.lowerExceptionalPhysicalA n))]
  have henergySum : Summable energy := by
    exact factorData.lowerExceptionalTailEnergy_summable
      hlam hblock completion hcard hrho
  have hfSum : Summable f :=
    Summable.of_nonneg_of_le hf0 hfle henergySum
  obtain ⟨K, hK, henergyTail⟩ :=
    factorData.eventually_lowerExceptionalTailEnergy_absoluteTail_le_energyDefect
      hlam hblock completion hcard hrho
  have hfTail : ∀ᶠ n in atTop, absoluteTail f n ≤ K * X n := by
    filter_upwards [henergyTail] with n hn
    exact (absoluteTail_le_of_nonnegative_summable_le
      hfSum henergySum hf0 henergy0 hfle n).trans (by simpa [X] using hn)
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hlittle := absoluteTail_mul_isLittleO_of_tendsto_zero_of_tail_le
    (factorData.lowerExceptionalOmittedMass_tendsto_zero
      hlam hblock completion hcard hrho)
    hv0 hf0 hfSum hK hX hfTail
  simpa [v, f, X, pow_two, mul_assoc] using hlittle

/-! ## remainder bookkeeping

The still-local adapted return estimate has two tail terms after the
`kappa = -f₂ / ell` cancellation: a fixed multiple of `v² q²`, and a
coefficient tending to zero times the energy. The following
definitions and scalar lemmas package exactly that split. -/

/-- Tail-ready upper remainder
`C v²q² + |epsilon| (d_theta a² + vq² + E)`. -/
def sixNodeUpperExceptionalTailCocycleRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (C : ℝ) (epsilon : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n ^ 2 *
        factorData.upperExceptionalPhysicalQ n ^ 2) +
    |epsilon n| * sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n

/-- Reflected remainder. -/
def sixNodeLowerExceptionalTailCocycleRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (C : ℝ) (epsilon : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n ^ 2 *
        factorData.lowerExceptionalPhysicalQ n ^ 2) +
    |epsilon n| * sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n

/-- The explicit small coefficient produced when the four groups
in upper product estimate are collected into the tail energy. -/
def sixNodeUpperExceptionalTailCocycleSmallCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (C : ℝ) (remainderCoeff : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n +
    |factorData.upperExceptionalPhysicalA n| +
    |factorData.upperExceptionalPhysicalQ n| +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) + remainderCoeff n

/-- Reflected explicit small coefficient. -/
def sixNodeLowerExceptionalTailCocycleSmallCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (C : ℝ) (remainderCoeff : ℕ → ℝ) (n : ℕ) : ℝ :=
  C * (sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n +
    |factorData.lowerExceptionalPhysicalA n| +
    |factorData.lowerExceptionalPhysicalQ n| +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) + remainderCoeff n

/-! ## Exact cancellation

Define both remainders by subtraction. The two expansion identities are then
exact, and the required bound follows from the absorbed estimate. -/

/-- The adapted coefficient choice `kappa = -f₂ / ell` from the adapted quotient. -/
def sixNodeExceptionalAdaptedQuotientKappa
    (f₂ ell : ℕ → ℝ) (n : ℕ) : ℝ :=
  -f₂ n / ell n

theorem sixNodeExceptionalAdaptedQuotientKappa_cancels
    {f₂ ell : ℕ → ℝ} (hell : ∀ n, ell n ≠ 0) (n : ℕ) :
    f₂ n + sixNodeExceptionalAdaptedQuotientKappa f₂ ell n * ell n = 0 := by
  exact exceptional_kappa_mul_ell_cancels (hell n)

/-- Remainder after removing the upper-face `v q² f₂` monomial
from the transverse increment in the exceptional-face coefficient. -/
def sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  factorData.upperExceptionalPhysicalQ (n + 1) -
      factorData.upperExceptionalPhysicalQ n -
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      factorData.upperExceptionalPhysicalQ n ^ 2 * f₂ n

/-- Remainder after removing `v ell q` from the upper omitted-mass
increment in the adapted quotient. -/
def sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalOmittedMass hlam completion hcard N (n + 1) -
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n -
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      ell n * factorData.upperExceptionalPhysicalQ n

/-- The factored correction envelope left by product estimate after
the exact upper `v q²` cancellation. -/
def sixNodeUpperExceptionalProductCorrectionEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell kappa : ℕ → ℝ) (n : ℕ) : ℝ :=
  |kappa n| *
      (|sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
          |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n|) +
    |kappa (n + 1) - kappa n| *
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N (n + 1)| *
      |factorData.upperExceptionalPhysicalQ (n + 1)|

/-- Reflected remainder from the exceptional-face coefficient. -/
def sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  factorData.lowerExceptionalPhysicalQ (n + 1) -
      factorData.lowerExceptionalPhysicalQ n -
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      factorData.lowerExceptionalPhysicalQ n ^ 2 * f₂ n

/-- Reflected remainder from the adapted quotient. -/
def sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalOmittedMass hlam completion hcard N (n + 1) -
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n -
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      ell n * factorData.lowerExceptionalPhysicalQ n

/-- Reflected factored correction envelope. -/
def sixNodeLowerExceptionalProductCorrectionEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell kappa : ℕ → ℝ) (n : ℕ) : ℝ :=
  |kappa n| *
      (|sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
          |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n|) +
    |kappa (n + 1) - kappa n| *
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N (n + 1)| *
      |factorData.lowerExceptionalPhysicalQ (n + 1)|

/-! ## Pointwise absorption

The only indefinite product left in the factored source estimate is
`v d_theta |a q|`. The endpoint-safe weighted Young inequality absorbs
it without dividing by `d_theta`; a uniform upper bound `d_theta \le D`
turns its second square into the fixed `D v²q²` coefficient required
by the tail-ready remainder. -/

/-- Scalar product estimate-to-absorption, in the factored form
used on both exceptional faces. -/
theorem weighted_mixed_le_of_pos
    {mixedCoeff eta v d a q : ℝ}
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta) (hd : 0 ≤ d) :
    mixedCoeff * (v * d * |a * q|) ≤
      eta * (d * a ^ 2) +
        (mixedCoeff ^ 2 / (4 * eta)) * (d * v ^ 2 * q ^ 2) := by
  rcases hmixedCoeff.eq_or_lt with hzero | hpos
  · subst mixedCoeff
    simp only [zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
      add_zero]
    exact mul_nonneg heta.le (mul_nonneg hd (sq_nonneg a))
  · have hraw := two_mul_weighted_mixed_le_sq_add_sq
      (epsilon := 2 * eta / mixedCoeff)
      (v := v) (d := d) (a := a) (q := q) hd
    have hscale : 0 ≤ mixedCoeff ^ 2 / (4 * eta) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hraw hscale
    have hleft :
        (mixedCoeff ^ 2 / (4 * eta)) *
            (2 * (2 * eta / mixedCoeff) * (v * d * |a * q|)) =
          mixedCoeff * (v * d * |a * q|) := by
      field_simp [hpos.ne', heta.ne']
      ring
    have hright :
        (mixedCoeff ^ 2 / (4 * eta)) *
            ((2 * eta / mixedCoeff) ^ 2 * (d * a ^ 2) +
              d * v ^ 2 * q ^ 2) =
          eta * (d * a ^ 2) +
            (mixedCoeff ^ 2 / (4 * eta)) *
              (d * v ^ 2 * q ^ 2) := by
      field_simp [hpos.ne', heta.ne']
      ring
    rwa [hleft, hright] at hscaled

/-- Scalar product estimate-to-absorption with an arbitrary nonnegative
coefficient on the mixed term. The positive parameter `eta` is exactly
the loss in the coercive constant. -/
theorem exceptional_tailCocycle_pointwise_of_factored_productEnvelope_with_mixedCoeff
    {qRemainder correction c0 C0 mixedCoeff eta d D a v q E epsilon : ℝ}
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hE : 0 ≤ E)
    (hfactored :
      qRemainder + correction ≤
        -c0 * (d * a ^ 2 + E) +
          C0 * (v ^ 2 * q ^ 2) +
          mixedCoeff * (v * d * |a * q|) +
          |epsilon| * (d * a ^ 2 + v * q ^ 2 + E)) :
    qRemainder + correction ≤
      -(c0 - eta) * (d * a ^ 2 + E) +
        (C0 + mixedCoeff ^ 2 * D / (4 * eta)) *
          (v ^ 2 * q ^ 2) +
        |epsilon| * (d * a ^ 2 + v * q ^ 2 + E) := by
  have hyoung := weighted_mixed_le_of_pos
    (mixedCoeff := mixedCoeff) (eta := eta)
    (v := v) (d := d) (a := a) (q := q) hmixedCoeff heta hd
  have hpivotQuad :
      d * v ^ 2 * q ^ 2 ≤ D * (v ^ 2 * q ^ 2) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hdD
      (mul_nonneg (sq_nonneg v) (sq_nonneg q))
  have hscale : 0 ≤ mixedCoeff ^ 2 / (4 * eta) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hpivotQuad hscale
  have hscaled' :
      (mixedCoeff ^ 2 / (4 * eta)) * (d * v ^ 2 * q ^ 2) ≤
        (mixedCoeff ^ 2 * D / (4 * eta)) * (v ^ 2 * q ^ 2) := by
    calc
      (mixedCoeff ^ 2 / (4 * eta)) * (d * v ^ 2 * q ^ 2) ≤
          (mixedCoeff ^ 2 / (4 * eta)) *
            (D * (v ^ 2 * q ^ 2)) := hscaled
      _ = (mixedCoeff ^ 2 * D / (4 * eta)) *
          (v ^ 2 * q ^ 2) := by ring
  have hyoung' :
      mixedCoeff * (v * d * |a * q|) ≤
        eta * (d * a ^ 2) +
          (mixedCoeff ^ 2 * D / (4 * eta)) *
            (v ^ 2 * q ^ 2) := by
    exact hyoung.trans (by
      simpa [add_comm] using
        add_le_add_left hscaled' (eta * (d * a ^ 2)))
  have hetaE : 0 ≤ eta * E := mul_nonneg heta.le hE
  nlinarith

/-- Scalar passage from the four groups displayed in product estimate to the cocycle estimate. `remainderCoeff` is the coefficient in
`|R_E| ≤ remainderCoeff * tail`; the resulting small coefficient is
spelled out rather than hidden in an `O` term. -/
theorem exceptional_tailCocycle_pointwise_of_literal_productEnvelope
    {qRemainder correction c0 C eta d D a v q E
      remainder remainderCoeff : ℝ}
    (hC : 0 ≤ C) (heta : 0 < eta)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hremainderCoeff : 0 ≤ remainderCoeff)
    (hremainder : |remainder| ≤
      remainderCoeff * (d * a ^ 2 + v * q ^ 2 + E))
    (hproductEnvelope :
      qRemainder + correction ≤
        -c0 * (d * a ^ 2 + E) +
          C *
            (v * (d * a ^ 2 + E) +
              v ^ 2 * q ^ 2 +
              v * d * |a * q| +
              (|a| + |q| + E) *
                (d * a ^ 2 + v * q ^ 2 + E)) +
          |remainder|) :
    qRemainder + correction ≤
      -(c0 - eta) * (d * a ^ 2 + E) +
        (C + C ^ 2 * D / (4 * eta)) * (v ^ 2 * q ^ 2) +
        |C * (v + |a| + |q| + E) + remainderCoeff| *
          (d * a ^ 2 + v * q ^ 2 + E) := by
  let base := d * a ^ 2 + E
  let tail := d * a ^ 2 + v * q ^ 2 + E
  let quad := v ^ 2 * q ^ 2
  let mixed := v * d * |a * q|
  let epsilon := C * (v + |a| + |q| + E) + remainderCoeff
  have hbase0 : 0 ≤ base :=
    add_nonneg (mul_nonneg hd (sq_nonneg a)) hE
  have hvq0 : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg q)
  have htail0 : 0 ≤ tail := by
    dsimp [tail]
    positivity
  have hbaseTail : base ≤ tail := by
    dsimp [base, tail]
    nlinarith
  have hvBase : v * base ≤ v * tail :=
    mul_le_mul_of_nonneg_left hbaseTail hv
  have hCvBase : C * (v * base) ≤ C * (v * tail) :=
    mul_le_mul_of_nonneg_left hvBase hC
  have hepsilon0 : 0 ≤ epsilon := by
    dsimp [epsilon]
    positivity
  have hgrouped :
      C *
          (v * base + quad + mixed +
            (|a| + |q| + E) * tail) + |remainder| ≤
        C * quad + C * mixed + epsilon * tail := by
    have hrem : |remainder| ≤ remainderCoeff * tail := by
      simpa [tail] using hremainder
    dsimp [epsilon]
    nlinarith
  have hfactored :
      qRemainder + correction ≤
        -c0 * base + C * quad + C * mixed + |epsilon| * tail := by
    rw [abs_of_nonneg hepsilon0]
    have hraw :
        qRemainder + correction ≤
          -c0 * base +
            (C *
              (v * base + quad + mixed +
                (|a| + |q| + E) * tail) + |remainder|) := by
      simpa [base, tail, quad, mixed, add_assoc] using hproductEnvelope
    linarith
  have h := exceptional_tailCocycle_pointwise_of_factored_productEnvelope_with_mixedCoeff
    (mixedCoeff := C) (eta := eta) (d := d) (D := D)
    (a := a) (v := v) (q := q) (E := E) (epsilon := epsilon)
    hC heta hd hdD hE (by simpa [base, tail, quad, mixed] using hfactored)
  simpa [base, tail, quad, epsilon] using h

/-! ### The two source pieces of the estimate -/

/-- The displayed inequality is exactly the sum of the signed
transverse estimate and the absolute correction
estimate. This lemma keeps those two analytic inputs separate:
the first contains the coercive signs and `R_E`, while the second contains
only the product/change-of-`kappa` envelope. -/
theorem exceptional_literal_productEnvelope_of_source_and_correction
    {qRemainder correction c0 C d a v q E remainder : ℝ}
    (hsource :
      qRemainder ≤
        -c0 * (d * a ^ 2 + E) +
          C * (v * d * |a * q|) + |remainder|)
    (hcorrection :
      correction ≤
        C *
          (v * (d * a ^ 2 + E) +
            v ^ 2 * q ^ 2 +
            (|a| + |q| + E) *
              (d * a ^ 2 + v * q ^ 2 + E))) :
    qRemainder + correction ≤
      -c0 * (d * a ^ 2 + E) +
        C *
          (v * (d * a ^ 2 + E) +
            v ^ 2 * q ^ 2 +
            v * d * |a * q| +
            (|a| + |q| + E) *
              (d * a ^ 2 + v * q ^ 2 + E)) +
        |remainder| := by
  linarith

/-- The external Taylor shape already has a tail-energy
coefficient. A quadratic external term contributes `A * E`, and a linear
external term whose coefficient vanishes contributes its absolute
coefficient. This is the source calculation behind
`|R_E| ≤ epsilon_n * tail`. -/
theorem exceptional_rootGap_remainder_le_tail_of_external_quadratic
    {remainder external tail A small : ℝ}
    (hA : 0 ≤ A) (hexternal : 0 ≤ external)
    (hexternalTail : external ≤ tail)
    (hraw : |remainder| ≤
      A * external ^ 2 + |small| * external) :
    |remainder| ≤ (A * external + |small|) * tail := by
  have hcoefficient : 0 ≤ A * external + |small| := by positivity
  calc
    |remainder| ≤ A * external ^ 2 + |small| * external := hraw
    _ = (A * external + |small|) * external := by ring
    _ ≤ (A * external + |small|) * tail :=
      mul_le_mul_of_nonneg_left hexternalTail hcoefficient

/-- Coordinatewise form of the root-gap identity. This is the finite-external
Taylor shape used by the completion chart: the quadratic term is
controlled by the square of total exterior mass, while every linear
external term has a coefficient tending to zero. -/
theorem exceptional_rootGap_finite_external_remainder_le_tail
    {remainder tail A : ℝ} {external small : iota → ℝ}
    (hA : 0 ≤ A) (hexternal : ∀ i, 0 ≤ external i)
    (hexternalTail : ∑ i, external i ≤ tail)
    (hraw : |remainder| ≤
      A * (∑ i, external i) ^ 2 +
        ∑ i, |small i| * external i) :
    |remainder| ≤
      (A * (∑ i, external i) + ∑ i, |small i|) * tail := by
  let E : ℝ := ∑ i, external i
  let delta : ℝ := ∑ i, |small i|
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact Finset.sum_nonneg fun i _ ↦ hexternal i
  have hlinear :
      (∑ i, |small i| * external i) ≤ delta * E := by
    calc
      (∑ i, |small i| * external i) ≤
          ∑ i, |small i| * E := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Finset.single_le_sum
          (fun j _ ↦ hexternal j) (Finset.mem_univ i)
      _ = delta * E := by
        simp only [← Finset.sum_mul, delta]
  have hcoefficient : 0 ≤ A * E + delta := by
    exact add_nonneg (mul_nonneg hA hE)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  calc
    |remainder| ≤ A * E ^ 2 + ∑ i, |small i| * external i := by
      simpa only [E] using hraw
    _ ≤ A * E ^ 2 + delta * E := add_le_add_right hlinear _
    _ = (A * E + delta) * E := by ring
    _ ≤ (A * E + delta) * tail :=
      mul_le_mul_of_nonneg_left (by simpa only [E] using hexternalTail)
        hcoefficient

/-- A finite sum of coordinatewise vanishing coefficients still
vanishes. -/
theorem tendsto_sum_abs_externalCoefficient_zero
    {small : ℕ → iota → ℝ}
    (hsmall : ∀ i, Tendsto (fun n ↦ small n i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i, |small n i|) atTop (nhds 0) := by
  simpa using
    (tendsto_finsetSum Finset.univ fun i _ ↦ (hsmall i).abs)

/-- Scalar product estimate-to-absorption when the mixed coefficient is
written as `2 * eta`; retained as the division-free endpoint form. -/
theorem exceptional_tailCocycle_pointwise_of_factored_productEnvelope
    {qRemainder correction c0 C0 eta d D a v q E epsilon : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hE : 0 ≤ E)
    (hfactored :
      qRemainder + correction ≤
        -c0 * (d * a ^ 2 + E) +
          C0 * (v ^ 2 * q ^ 2) +
          2 * eta * (v * d * |a * q|) +
          |epsilon| * (d * a ^ 2 + v * q ^ 2 + E)) :
    qRemainder + correction ≤
      -(c0 - eta ^ 2) * (d * a ^ 2 + E) +
        (C0 + D) * (v ^ 2 * q ^ 2) +
        |epsilon| * (d * a ^ 2 + v * q ^ 2 + E) := by
  have hyoung := two_mul_weighted_mixed_le_sq_add_sq
    (epsilon := eta) (v := v) (d := d) (a := a) (q := q) hd
  have hquad :
      d * v ^ 2 * q ^ 2 ≤ D * (v ^ 2 * q ^ 2) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hdD
      (mul_nonneg (sq_nonneg v) (sq_nonneg q))
  have hetaE : 0 ≤ eta ^ 2 * E :=
    mul_nonneg (sq_nonneg eta) hE
  nlinarith

/-- Upper-face inequality obtained from the factored
estimate. The interval width supplies a uniform endpoint-safe
bound for `d_theta`. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailCocyclePointwise_of_factoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ) (c0 C0 eta : ℝ)
    (hfactored : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.upperExceptionalPhysicalQ n ^ 2) +
        2 * eta *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta ^ 2) n +
        sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 +
              (orderedCompletionSpectrum hlam completion hcard 2 -
                orderedCompletionSpectrum hlam completion hcard 1) ^ 2)
            epsilon n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.upperExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 2 - mu 1) ^ 2
  have hd : 0 ≤ d := by
    exact factorData.upperExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ rho n - mu 1 :=
    sub_nonneg.mpr (factorData.root0 n).2.1.1.le
  have hright : 0 ≤ mu 2 - rho n :=
    sub_nonneg.mpr (factorData.root0 n).2.1.2.le
  have hwidth : 0 ≤ mu 2 - mu 1 := by linarith
  have hleftLe : rho n - mu 1 ≤ mu 2 - mu 1 := by linarith
  have hrightLe : mu 2 - rho n ≤ mu 2 - mu 1 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeUpperExceptionalPivotDissipation]
    calc
      (rho n - mu 1) * (mu 2 - rho n) ≤
          (mu 2 - mu 1) * (mu 2 - mu 1) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 2 - mu 1) ^ 2 := by ring
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_factored_productEnvelope
    (hd := hd) (hdD := hdD) (hE := hE) (hfactored := hfactored n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeUpperExceptionalTailEnergy,
    sixNodeUpperExceptionalBoundaryDissipation,
    sixNodeUpperExceptionalTailCocycleRemainder] at h ⊢
  nlinarith

/-- Reflected inequality. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailCocyclePointwise_of_factoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ) (c0 C0 eta : ℝ)
    (hfactored : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.lowerExceptionalPhysicalQ n ^ 2) +
        2 * eta *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta ^ 2) n +
        sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 +
              (orderedCompletionSpectrum hlam completion hcard 4 -
                orderedCompletionSpectrum hlam completion hcard 3) ^ 2)
            epsilon n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 4 - mu 3) ^ 2
  have hd : 0 ≤ d := by
    exact factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ sigma n - mu 3 :=
    sub_nonneg.mpr (factorData.root0 n).2.2.1.le
  have hright : 0 ≤ mu 4 - sigma n :=
    sub_nonneg.mpr (factorData.root0 n).2.2.2.le
  have hwidth : 0 ≤ mu 4 - mu 3 := by linarith
  have hleftLe : sigma n - mu 3 ≤ mu 4 - mu 3 := by linarith
  have hrightLe : mu 4 - sigma n ≤ mu 4 - mu 3 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeLowerExceptionalPivotDissipation]
    calc
      (sigma n - mu 3) * (mu 4 - sigma n) ≤
          (mu 4 - mu 3) * (mu 4 - mu 3) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 4 - mu 3) ^ 2 := by ring
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_factored_productEnvelope
    (hd := hd) (hdD := hdD) (hE := hE) (hfactored := hfactored n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeLowerExceptionalTailEnergy,
    sixNodeLowerExceptionalBoundaryDissipation,
    sixNodeLowerExceptionalTailCocycleRemainder] at h ⊢
  nlinarith

/-- Upper pointwise inequality with an arbitrary
fixed coefficient on `v d_theta |a q|` and an arbitrary positive Young
loss. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailCocyclePointwise_of_generalFactoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ)
    (c0 C0 mixedCoeff eta : ℝ)
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta)
    (hfactored : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.upperExceptionalPhysicalQ n ^ 2) +
        mixedCoeff *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta) n +
        sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 + mixedCoeff ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 2 -
                orderedCompletionSpectrum hlam completion hcard 1) ^ 2 /
              (4 * eta)) epsilon n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.upperExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 2 - mu 1) ^ 2
  have hd : 0 ≤ d :=
    factorData.upperExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ rho n - mu 1 :=
    sub_nonneg.mpr (factorData.root0 n).2.1.1.le
  have hright : 0 ≤ mu 2 - rho n :=
    sub_nonneg.mpr (factorData.root0 n).2.1.2.le
  have hwidth : 0 ≤ mu 2 - mu 1 := by linarith
  have hleftLe : rho n - mu 1 ≤ mu 2 - mu 1 := by linarith
  have hrightLe : mu 2 - rho n ≤ mu 2 - mu 1 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeUpperExceptionalPivotDissipation]
    calc
      (rho n - mu 1) * (mu 2 - rho n) ≤
          (mu 2 - mu 1) * (mu 2 - mu 1) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 2 - mu 1) ^ 2 := by ring
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_factored_productEnvelope_with_mixedCoeff
    (hmixedCoeff := hmixedCoeff) (heta := heta)
    (hd := hd) (hdD := hdD) (hE := hE) (hfactored := hfactored n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeUpperExceptionalTailEnergy,
    sixNodeUpperExceptionalBoundaryDissipation,
    sixNodeUpperExceptionalTailCocycleRemainder] at h ⊢
  nlinarith

/-- Order-reflected pointwise inequality. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailCocyclePointwise_of_generalFactoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ)
    (c0 C0 mixedCoeff eta : ℝ)
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta)
    (hfactored : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.lowerExceptionalPhysicalQ n ^ 2) +
        mixedCoeff *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta) n +
        sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 + mixedCoeff ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 4 -
                orderedCompletionSpectrum hlam completion hcard 3) ^ 2 /
              (4 * eta)) epsilon n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 4 - mu 3) ^ 2
  have hd : 0 ≤ d :=
    factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ sigma n - mu 3 :=
    sub_nonneg.mpr (factorData.root0 n).2.2.1.le
  have hright : 0 ≤ mu 4 - sigma n :=
    sub_nonneg.mpr (factorData.root0 n).2.2.2.le
  have hwidth : 0 ≤ mu 4 - mu 3 := by linarith
  have hleftLe : sigma n - mu 3 ≤ mu 4 - mu 3 := by linarith
  have hrightLe : mu 4 - sigma n ≤ mu 4 - mu 3 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeLowerExceptionalPivotDissipation]
    calc
      (sigma n - mu 3) * (mu 4 - sigma n) ≤
          (mu 4 - mu 3) * (mu 4 - mu 3) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 4 - mu 3) ^ 2 := by ring
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_factored_productEnvelope_with_mixedCoeff
    (hmixedCoeff := hmixedCoeff) (heta := heta)
    (hd := hd) (hdD := hdD) (hE := hE) (hfactored := hfactored n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeLowerExceptionalTailEnergy,
    sixNodeLowerExceptionalBoundaryDissipation,
    sixNodeLowerExceptionalTailCocycleRemainder] at h ⊢
  nlinarith

/-! ### completion source split -/

/-- Upper product estimate from the exceptional-face coefficient after the `v q² f₂` term is removed and the absolute correction from the adapted quotient. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalLiteralProductEnvelope_of_sourceAndCorrection
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 C : ℝ) (remainder : ℕ → ℝ)
    (hsource : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|) +
        |remainder n|)
    (hcorrection : ∀ n,
      sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                    (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n)) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n| +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
  intro n
  simpa [sixNodeUpperExceptionalTailEnergy] using
    exceptional_literal_productEnvelope_of_source_and_correction
      (hsource n) (hcorrection n)

/-- Reflected lower product estimate from the corresponding two chart
estimates. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalLiteralProductEnvelope_of_sourceAndCorrection
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 C : ℝ) (remainder : ℕ → ℝ)
    (hsource : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|) +
        |remainder n|)
    (hcorrection : ∀ n,
      sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                    (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n)) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n| +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
  intro n
  simpa [sixNodeLowerExceptionalTailEnergy] using
    exceptional_literal_productEnvelope_of_source_and_correction
      (hsource n) (hcorrection n)

/-- Upper, with all four source groups and
the `R_E` coefficient shown explicitly. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailCocyclePointwise_of_literalProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 C eta : ℝ)
    (remainder remainderCoeff : ℕ → ℝ)
    (hC : 0 ≤ C) (heta : 0 < eta)
    (hremainderCoeff : ∀ n, 0 ≤ remainderCoeff n)
    (hremainder : ∀ n,
      |remainder n| ≤ remainderCoeff n *
        sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n| +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n|) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta) n +
        sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C + C ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 2 -
                orderedCompletionSpectrum hlam completion hcard 1) ^ 2 /
              (4 * eta))
            (sixNodeUpperExceptionalTailCocycleSmallCoefficient
              hlam completion hcard N factorData C remainderCoeff) n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeUpperExceptionalPivotDissipation mu rho n
  let a := factorData.upperExceptionalPhysicalA n
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.upperExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 2 - mu 1) ^ 2
  have hd : 0 ≤ d :=
    factorData.upperExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ rho n - mu 1 :=
    sub_nonneg.mpr (factorData.root0 n).2.1.1.le
  have hright : 0 ≤ mu 2 - rho n :=
    sub_nonneg.mpr (factorData.root0 n).2.1.2.le
  have hwidth : 0 ≤ mu 2 - mu 1 := by linarith
  have hleftLe : rho n - mu 1 ≤ mu 2 - mu 1 := by linarith
  have hrightLe : mu 2 - rho n ≤ mu 2 - mu 1 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeUpperExceptionalPivotDissipation]
    calc
      (rho n - mu 1) * (mu 2 - rho n) ≤
          (mu 2 - mu 1) * (mu 2 - mu 1) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 2 - mu 1) ^ 2 := by ring
  have hv : 0 ≤ v := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [v, sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_literal_productEnvelope
    hC heta hd hdD hv hE (hremainderCoeff n)
      (hremainder n) (hproductEnvelope n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeUpperExceptionalTailEnergy,
    sixNodeUpperExceptionalBoundaryDissipation,
    sixNodeUpperExceptionalTailCocycleRemainder,
    sixNodeUpperExceptionalTailCocycleSmallCoefficient] at h ⊢
  nlinarith

/-- Reflected literal. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailCocyclePointwise_of_literalProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 C eta : ℝ)
    (remainder remainderCoeff : ℕ → ℝ)
    (hC : 0 ≤ C) (heta : 0 < eta)
    (hremainderCoeff : ∀ n, 0 ≤ remainderCoeff n)
    (hremainder : ∀ n,
      |remainder n| ≤ remainderCoeff n *
        sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n| +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n|) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData (c0 - eta) n +
        sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C + C ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 4 -
                orderedCompletionSpectrum hlam completion hcard 3) ^ 2 /
              (4 * eta))
            (sixNodeLowerExceptionalTailCocycleSmallCoefficient
              hlam completion hcard N factorData C remainderCoeff) n := by
  intro n
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := sixNodeLowerExceptionalPivotDissipation mu sigma n
  let a := factorData.lowerExceptionalPhysicalA n
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let q := factorData.lowerExceptionalPhysicalQ n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let D := (mu 4 - mu 3) ^ 2
  have hd : 0 ≤ d :=
    factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hleft : 0 ≤ sigma n - mu 3 :=
    sub_nonneg.mpr (factorData.root0 n).2.2.1.le
  have hright : 0 ≤ mu 4 - sigma n :=
    sub_nonneg.mpr (factorData.root0 n).2.2.2.le
  have hwidth : 0 ≤ mu 4 - mu 3 := by linarith
  have hleftLe : sigma n - mu 3 ≤ mu 4 - mu 3 := by linarith
  have hrightLe : mu 4 - sigma n ≤ mu 4 - mu 3 := by linarith
  have hdD : d ≤ D := by
    dsimp [d, D, sixNodeLowerExceptionalPivotDissipation]
    calc
      (sigma n - mu 3) * (mu 4 - sigma n) ≤
          (mu 4 - mu 3) * (mu 4 - mu 3) :=
        mul_le_mul hleftLe hrightLe hright hwidth
      _ = (mu 4 - mu 3) ^ 2 := by ring
  have hv : 0 ≤ v := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [v, sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hE : 0 ≤ E := by
    dsimp [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h := exceptional_tailCocycle_pointwise_of_literal_productEnvelope
    hC heta hd hdD hv hE (hremainderCoeff n)
      (hremainder n) (hproductEnvelope n)
  dsimp [mu, d, a, v, q, E, D,
    sixNodeLowerExceptionalTailEnergy,
    sixNodeLowerExceptionalBoundaryDissipation,
    sixNodeLowerExceptionalTailCocycleRemainder,
    sixNodeLowerExceptionalTailCocycleSmallCoefficient] at h ⊢
  nlinarith

/-- Completion upper adapter. All identities through
product estimate are discharged exactly; `hproductEnvelope` is the single remaining
analytic/Taylor inequality needed for the descent. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hcancel : ∀ n, f₂ n + kappa n * ell n = 0)
    (hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n +
        sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon n) :
    SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c := by
  intro n
  let v := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let q := factorData.upperExceptionalPhysicalQ n
  let qPlus := factorData.upperExceptionalPhysicalQ (n + 1)
  let qRemainder := sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
    hlam completion hcard N factorData f₂ n
  let vRemainder := sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
    hlam completion hcard N factorData ell n
  have hq : qPlus - q = v * q ^ 2 * f₂ n + qRemainder := by
    dsimp [qPlus, q, v, qRemainder,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder]
    ring
  have hv : vPlus - v = v * ell n * q + vRemainder := by
    dsimp [vPlus, v, q, vRemainder,
      sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder]
    ring
  have hlocal := exceptional_adapted_increment_le_after_vq2_cancellation
    (v := v) (vPlus := vPlus) (q := q) (qPlus := qPlus)
    (kappa := kappa n) (kappaPlus := kappa (n + 1))
    (ell := ell n) (f₂ := f₂ n) (qRemainder := qRemainder)
    (vRemainder := vRemainder) (c := 0) (dissipation := 0)
    (residual := qRemainder) hq hv (hcancel n) (by norm_num)
  change (qPlus + kappa (n + 1) * vPlus * qPlus) -
      (q + kappa n * v * q) ≤ _
  apply hlocal.trans
  have hb := hproductEnvelope n
  dsimp [sixNodeUpperExceptionalProductCorrectionEnvelope,
    v, vPlus, q, qPlus, qRemainder, vRemainder] at hb ⊢
  linarith

/-- Reflected completion adapter. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hcancel : ∀ n, f₂ n + kappa n * ell n = 0)
    (hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n +
        sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon n) :
    SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c := by
  intro n
  let v := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N n
  let vPlus := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N (n + 1)
  let q := factorData.lowerExceptionalPhysicalQ n
  let qPlus := factorData.lowerExceptionalPhysicalQ (n + 1)
  let qRemainder := sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
    hlam completion hcard N factorData f₂ n
  let vRemainder := sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
    hlam completion hcard N factorData ell n
  have hq : qPlus - q = v * q ^ 2 * f₂ n + qRemainder := by
    dsimp [qPlus, q, v, qRemainder,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder]
    ring
  have hv : vPlus - v = v * ell n * q + vRemainder := by
    dsimp [vPlus, v, q, vRemainder,
      sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder]
    ring
  have hlocal := exceptional_adapted_increment_le_after_vq2_cancellation
    (v := v) (vPlus := vPlus) (q := q) (qPlus := qPlus)
    (kappa := kappa n) (kappaPlus := kappa (n + 1))
    (ell := ell n) (f₂ := f₂ n) (qRemainder := qRemainder)
    (vRemainder := vRemainder) (c := 0) (dissipation := 0)
    (residual := qRemainder) hq hv (hcancel n) (by norm_num)
  change (qPlus + kappa (n + 1) * vPlus * qPlus) -
      (q + kappa n * v * q) ≤ _
  apply hlocal.trans
  have hb := hproductEnvelope n
  dsimp [sixNodeLowerExceptionalProductCorrectionEnvelope,
    v, vPlus, q, qPlus, qRemainder, vRemainder] at hb ⊢
  linarith

/-- Upper source choice `kappa = -f₂/ell`: the nonvanishing of the
analytic unit `ell` discharges the last algebraic cancellation field. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ epsilon : ℕ → ℝ) (C c : ℝ)
    (hell : ∀ n, ell n ≠ 0)
    (hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n +
        sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon n) :
    SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c := by
  exact factorData.upperExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      epsilon C c (sixNodeExceptionalAdaptedQuotientKappa_cancels hell) hproductEnvelope

/-- Reflected source choice `kappa = -f₂/ell`. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ epsilon : ℕ → ℝ) (C c : ℝ)
    (hell : ∀ n, ell n ≠ 0)
    (hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n +
        sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon n) :
    SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c := by
  exact factorData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      epsilon C c (sixNodeExceptionalAdaptedQuotientKappa_cancels hell) hproductEnvelope

/-- The complete upper algebraic/Young bridge from the sole factored
chart estimate to the adapted descent, with the source
quotient choice `kappa = -f₂/ell`. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipationAdaptedDescent_of_generalFactoredProductEnvelope_quotient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ epsilon : ℕ → ℝ) (c0 C0 mixedCoeff eta : ℝ)
    (hell : ∀ n, ell n ≠ 0)
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta)
    (hfactored : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.upperExceptionalPhysicalQ n ^ 2) +
        mixedCoeff *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 + mixedCoeff ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 2 -
                orderedCompletionSpectrum hlam completion hcard 1) ^ 2 /
              (4 * eta)) epsilon) (c0 - eta) := by
  apply factorData.upperExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
    hlam completion hcard ell f₂ epsilon
      (C0 + mixedCoeff ^ 2 *
        (orderedCompletionSpectrum hlam completion hcard 2 -
          orderedCompletionSpectrum hlam completion hcard 1) ^ 2 /
        (4 * eta)) (c0 - eta) hell
  exact factorData.upperExceptionalTailCocyclePointwise_of_generalFactoredProductEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      epsilon c0 C0 mixedCoeff eta hmixedCoeff heta hfactored

/-- Reflected complete bridge from the factored estimate to the
adapted descent. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_generalFactoredProductEnvelope_quotient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ epsilon : ℕ → ℝ) (c0 C0 mixedCoeff eta : ℝ)
    (hell : ∀ n, ell n ≠ 0)
    (hmixedCoeff : 0 ≤ mixedCoeff) (heta : 0 < eta)
    (hfactored : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C0 *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n ^ 2 *
            factorData.lowerExceptionalPhysicalQ n ^ 2) +
        mixedCoeff *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|) +
        |epsilon n| * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n) :
    SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData
            (C0 + mixedCoeff ^ 2 *
              (orderedCompletionSpectrum hlam completion hcard 4 -
                orderedCompletionSpectrum hlam completion hcard 3) ^ 2 /
              (4 * eta)) epsilon) (c0 - eta) := by
  apply factorData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
    hlam completion hcard ell f₂ epsilon
      (C0 + mixedCoeff ^ 2 *
        (orderedCompletionSpectrum hlam completion hcard 4 -
          orderedCompletionSpectrum hlam completion hcard 3) ^ 2 /
        (4 * eta)) (c0 - eta) hell
  exact factorData.lowerExceptionalTailCocyclePointwise_of_generalFactoredProductEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      epsilon c0 C0 mixedCoeff eta hmixedCoeff heta hfactored

/-- Absolute tails commute with a nonnegative constant on a nonnegative
summable density. -/
theorem absoluteTail_const_mul_eq
    {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n)
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    absoluteTail (fun k ↦ C * f k) n = C * absoluteTail f n := by
  have hfShift : Summable (fun k ↦ f (n + k)) := by
    have h := (summable_nat_add_iff n).2 hf
    simpa [Nat.add_comm] using h
  calc
    absoluteTail (fun k ↦ C * f k) n =
        ∑' k, C * f (n + k) := by
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact abs_of_nonneg (mul_nonneg hC (hf0 _))
    _ = C * ∑' k, f (n + k) :=
      (hfShift.hasSum.mul_left C).tsum_eq
    _ = C * absoluteTail f n := by
      congr 1
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact (abs_of_nonneg (hf0 _)).symm

/-- Absolute tails commute with addition for nonnegative summable
densities. -/
private theorem absoluteTail_add_eq
    {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (n : ℕ) :
    absoluteTail (fun k ↦ f k + g k) n =
      absoluteTail f n + absoluteTail g n := by
  have hfShift : Summable (fun k ↦ f (n + k)) := by
    have h := (summable_nat_add_iff n).2 hf
    simpa [Nat.add_comm] using h
  have hgShift : Summable (fun k ↦ g (n + k)) := by
    have h := (summable_nat_add_iff n).2 hg
    simpa [Nat.add_comm] using h
  calc
    absoluteTail (fun k ↦ f k + g k) n =
        ∑' k, (f (n + k) + g (n + k)) := by
      unfold absoluteTail
      apply tsum_congr
      intro k
      exact abs_of_nonneg (add_nonneg (hf0 _) (hg0 _))
    _ = (∑' k, f (n + k)) + ∑' k, g (n + k) :=
      hfShift.tsum_add hgShift
    _ = absoluteTail f n + absoluteTail g n := by
      congr 1
      · unfold absoluteTail
        apply tsum_congr
        intro k
        exact (abs_of_nonneg (hf0 _)).symm
      · unfold absoluteTail
        apply tsum_congr
        intro k
        exact (abs_of_nonneg (hg0 _)).symm

/-- The abstract remainder implication used by both exceptional
faces. -/
private theorem tailCocycleRemainder_summable_and_tail_isLittleO
    {quad energy X epsilon : ℕ → ℝ} {C K : ℝ}
    (hquad0 : ∀ n, 0 ≤ quad n) (henergy0 : ∀ n, 0 ≤ energy n)
    (hquad : Summable quad) (henergy : Summable energy)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (henergyTail : ∀ᶠ n in atTop,
      absoluteTail energy n ≤ K * X n)
    (hquadTail : absoluteTail quad =o[atTop] X) :
    Summable (fun n ↦
        |C * quad n + |epsilon n| * energy n|) ∧
      absoluteTail (fun n ↦
        C * quad n + |epsilon n| * energy n) =o[atTop] X := by
  have hepsilonAbs : Tendsto (fun n ↦ |epsilon n|) atTop (nhds 0) := by
    simpa using hepsilon.abs
  have hepsilonEnergyTail :
      absoluteTail (fun n ↦ |epsilon n| * energy n) =o[atTop] X :=
    absoluteTail_mul_isLittleO_of_tendsto_zero_of_tail_le
      hepsilonAbs (fun _ ↦ abs_nonneg _) henergy0 henergy hK hX henergyTail
  have hepsilonSmall : ∀ᶠ n in atTop, |epsilon n| ≤ 1 := by
    exact (hepsilonAbs.eventually (eventually_lt_nhds (by norm_num : 0 < (1 : ℝ)))).mono
      fun _ hn ↦ hn.le
  have hepsilonEnergy : Summable (fun n ↦ |epsilon n| * energy n) := by
    apply henergy.of_norm_bounded_eventually_nat
    filter_upwards [hepsilonSmall] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (henergy0 n))]
    calc
      |epsilon n| * energy n ≤ 1 * energy n :=
        mul_le_mul_of_nonneg_right hn (henergy0 n)
      _ = energy n := one_mul _
  have hCquad : Summable (fun n ↦ C * quad n) := hquad.mul_left C
  have hCquad0 (n : ℕ) : 0 ≤ C * quad n :=
    mul_nonneg hC (hquad0 n)
  have hepsilonEnergy0 (n : ℕ) :
      0 ≤ |epsilon n| * energy n :=
    mul_nonneg (abs_nonneg _) (henergy0 n)
  have hsum : Summable (fun n ↦
      C * quad n + |epsilon n| * energy n) :=
    hCquad.add hepsilonEnergy
  constructor
  · simpa only [abs_of_nonneg (add_nonneg (hCquad0 _) (hepsilonEnergy0 _))]
      using hsum
  · have hCquadTail :
        absoluteTail (fun n ↦ C * quad n) =o[atTop] X := by
      apply (hquadTail.const_mul_left C).congr
      · intro n
        exact (absoluteTail_const_mul_eq hquad hquad0 hC n).symm
      · intro n
        rfl
    have hadd := hCquadTail.add hepsilonEnergyTail
    apply hadd.congr
    · intro n
      exact (absoluteTail_add_eq hCquad hepsilonEnergy
        hCquad0 hepsilonEnergy0 n).symm
    · intro n
      rfl

/-- Upper remainder: summability and the `o(X)` absolute
tail are consequences of the budgets. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailCocycleRemainder_properties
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {C : ℝ} (hC : 0 ≤ C) {epsilon : ℕ → ℝ}
    (hepsilon : Tendsto epsilon atTop (nhds 0)) :
    Summable (fun n ↦ |sixNodeUpperExceptionalTailCocycleRemainder
      hlam completion hcard N factorData C epsilon n|) ∧
      absoluteTail (sixNodeUpperExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) =o[atTop]
        (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let v : ℕ → ℝ := sixNodeUpperExceptionalOmittedMass
    hlam completion hcard N
  let quad : ℕ → ℝ := fun n ↦
    v n ^ 2 * factorData.upperExceptionalPhysicalQ n ^ 2
  let energy : ℕ → ℝ := sixNodeUpperExceptionalTailEnergy
    hlam completion hcard N factorData
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hv0 (n : ℕ) : 0 ≤ v n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [v, sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hquad0 (n : ℕ) : 0 ≤ quad n := by
    dsimp only [quad]
    positivity
  have henergy0 (n : ℕ) : 0 ≤ energy n :=
    factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have henergy : Summable energy :=
    factorData.upperExceptionalTailEnergy_summable
      hlam hblock completion hcard hsigma
  have hv := factorData.upperExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hsigma
  have hvSmall : ∀ᶠ n in atTop, v n ≤ 1 := by
    have hvAbs : Tendsto (fun n ↦ |v n|) atTop (nhds 0) := by
      simpa using hv.abs
    exact (hvAbs.eventually (eventually_lt_nhds (by norm_num : 0 < (1 : ℝ)))).mono
      fun n hn ↦ (le_abs_self (v n)).trans hn.le
  have hquad : Summable quad := by
    apply henergy.of_norm_bounded_eventually_nat
    filter_upwards [hvSmall] with n hvn
    rw [Real.norm_eq_abs, abs_of_nonneg (hquad0 n)]
    have hpivot := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hout : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    change v n ^ 2 * factorData.upperExceptionalPhysicalQ n ^ 2 ≤
      sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n *
        factorData.upperExceptionalPhysicalA n ^ 2 +
      v n * factorData.upperExceptionalPhysicalQ n ^ 2 +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))
    have hvSq : v n ^ 2 ≤ v n := by
      nlinarith [mul_nonneg (hv0 n) (sub_nonneg.mpr hvn)]
    calc
      v n ^ 2 * factorData.upperExceptionalPhysicalQ n ^ 2 ≤
          v n * factorData.upperExceptionalPhysicalQ n ^ 2 :=
        mul_le_mul_of_nonneg_right hvSq (sq_nonneg _)
      _ ≤ _ := by
        nlinarith [mul_nonneg hpivot
          (sq_nonneg (factorData.upperExceptionalPhysicalA n))]
  obtain ⟨K, hK, henergyTail⟩ :=
    factorData.eventually_upperExceptionalTailEnergy_absoluteTail_le_energyDefect
      hlam hblock completion hcard hsigma
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hproperties := tailCocycleRemainder_summable_and_tail_isLittleO
    hquad0 henergy0 hquad henergy hC hK hepsilon hX
      (by simpa [energy, X] using henergyTail)
      (factorData.upperExceptional_v_sq_q_sq_absoluteTail_isLittleO_energyDefect
        hlam hblock completion hcard hsigma)
  exact hproperties

/-- Reflected remainder properties. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailCocycleRemainder_properties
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {C : ℝ} (hC : 0 ≤ C) {epsilon : ℕ → ℝ}
    (hepsilon : Tendsto epsilon atTop (nhds 0)) :
    Summable (fun n ↦ |sixNodeLowerExceptionalTailCocycleRemainder
      hlam completion hcard N factorData C epsilon n|) ∧
      absoluteTail (sixNodeLowerExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) =o[atTop]
        (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  let v : ℕ → ℝ := sixNodeLowerExceptionalOmittedMass
    hlam completion hcard N
  let quad : ℕ → ℝ := fun n ↦
    v n ^ 2 * factorData.lowerExceptionalPhysicalQ n ^ 2
  let energy : ℕ → ℝ := sixNodeLowerExceptionalTailEnergy
    hlam completion hcard N factorData
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  have hv0 (n : ℕ) : 0 ≤ v n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [v, sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hquad0 (n : ℕ) : 0 ≤ quad n := by
    dsimp only [quad]
    positivity
  have henergy0 (n : ℕ) : 0 ≤ energy n :=
    factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n
  have henergy : Summable energy :=
    factorData.lowerExceptionalTailEnergy_summable
      hlam hblock completion hcard hrho
  have hv := factorData.lowerExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hrho
  have hvSmall : ∀ᶠ n in atTop, v n ≤ 1 := by
    have hvAbs : Tendsto (fun n ↦ |v n|) atTop (nhds 0) := by
      simpa using hv.abs
    exact (hvAbs.eventually (eventually_lt_nhds (by norm_num : 0 < (1 : ℝ)))).mono
      fun n hn ↦ (le_abs_self (v n)).trans hn.le
  have hquad : Summable quad := by
    apply henergy.of_norm_bounded_eventually_nat
    filter_upwards [hvSmall] with n hvn
    rw [Real.norm_eq_abs, abs_of_nonneg (hquad0 n)]
    have hpivot := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hout : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    change v n ^ 2 * factorData.lowerExceptionalPhysicalQ n ^ 2 ≤
      sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n *
        factorData.lowerExceptionalPhysicalA n ^ 2 +
      v n * factorData.lowerExceptionalPhysicalQ n ^ 2 +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))
    have hvSq : v n ^ 2 ≤ v n := by
      nlinarith [mul_nonneg (hv0 n) (sub_nonneg.mpr hvn)]
    calc
      v n ^ 2 * factorData.lowerExceptionalPhysicalQ n ^ 2 ≤
          v n * factorData.lowerExceptionalPhysicalQ n ^ 2 :=
        mul_le_mul_of_nonneg_right hvSq (sq_nonneg _)
      _ ≤ _ := by
        nlinarith [mul_nonneg hpivot
          (sq_nonneg (factorData.lowerExceptionalPhysicalA n))]
  obtain ⟨K, hK, henergyTail⟩ :=
    factorData.eventually_lowerExceptionalTailEnergy_absoluteTail_le_energyDefect
      hlam hblock completion hcard hrho
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hproperties := tailCocycleRemainder_summable_and_tail_isLittleO
    hquad0 henergy0 hquad henergy hC hK hepsilon hX
      (by simpa [energy, X] using henergyTail)
      (factorData.lowerExceptional_v_sq_q_sq_absoluteTail_isLittleO_energyDefect
        hlam hblock completion hcard hrho)
  exact hproperties

/-! ## Quantitative coefficient and affine-normal tails -/

/-- The two cubic coefficient vectors of the ordered six-node completion
face are `O(X_n)` from their limiting pair.  The ambient coefficient tail is
already `O(X_n)`; normalized face retraction costs only the exterior mass,
which the variance budget bounds by the current energy increment and hence
by `X_n` itself. -/
theorem ThreeStepCompletionData.exists_eventually_ordered_cardSix_coefficientPoint_le_energyDefect
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam completion hcard
      let w := orderedCompletionRetraction hlam completion hcard
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          (fiveNodeOrbitMultiplierCoefficientPoint lam y n).2)
      ‖pFace - fiveNodeLimitMultiplierCoefficientPoint completion‖ ≤
        C * fiveNodeCompletionEnergyDefect completion n := by
  let W : ℕ → iota → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → iota → ℝ := fun n ↦ faceRetraction completion.completion (W n)
  let X : ℕ → ℝ := fiveNodeCompletionEnergyDefect completion
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ iota := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass completion.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using completion.even_outside_summable.tendsto_atTop_zero
  obtain ⟨delta0, energy0, hdelta0, henergy0, hstrong0⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta0 / 2
  let energy := energy0 / 2
  have hdelta : 0 < delta := div_pos hdelta0 (by norm_num)
  have henergy : 0 < energy := div_pos henergy0 (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hd : 2 * delta = delta0 := by dsimp only [delta]; ring
    have he : 2 * energy = energy0 := by dsimp only [energy]; ring
    simpa [W, hd, he] using hstrong0
  obtain ⟨N, _Lreturn, _hLreturn, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong houtZero
  obtain ⟨Kout, hKout, hout⟩ :=
    completion.exists_eventually_even_outsideMass_le_energyIncrement hblock
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  obtain ⟨Lcoeff, hLcoeff, hcoeffLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      lam hdelta (energy := energy)
  obtain ⟨Camb, hCamb, hambient⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock completion
  let Ceven := 2 * Lcoeff * Kout
  let Codd := 2 * Lcoeff * Lmap * Kout
  let Cface := max Ceven Codd
  let C := Cface + Camb + 1
  have hCeven : 0 ≤ Ceven := by dsimp only [Ceven]; positivity
  have hCodd : 0 ≤ Codd := by dsimp only [Codd]; positivity
  have hCface : 0 ≤ Cface := by dsimp only [Cface]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hout, hambient, eventually_ge_atTop N] with n houtN hambientN hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := htail k
  have henergyLe :
      threeStepOrbitEnergy lam y (2 * (N + k) + 1) ≤ completion.energy := by
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + k) + 1, fun m hm ↦
        threeStepOrbit_energy_mono hblock hm⟩
  have hincrement :
      threeStepOrbitEnergy lam y (2 * (N + k) + 1) -
          threeStepOrbitEnergy lam y (2 * (N + k)) ≤ X (N + k) := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    linarith
  have hWR : dist (W (N + k)) (R (N + k)) ≤
      2 * weightOutsideMass completion.completion (W (N + k)) := by
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob (N + k)).1 (hprob (N + k)).2 (by
        simpa [weightOutsideMass] using ht.1)
  have hWRX : dist (W (N + k)) (R (N + k)) ≤
      2 * (Kout * X (N + k)) := by
    calc
      _ ≤ 2 * weightOutsideMass completion.completion (W (N + k)) := hWR
      _ ≤ 2 * (Kout *
          (threeStepOrbitEnergy lam y (2 * (N + k) + 1) -
            threeStepOrbitEnergy lam y (2 * (N + k)))) := by
        gcongr
      _ ≤ 2 * (Kout * X (N + k)) := by
        gcongr
  have hevenAmbient :
      dist (generalMonicCoefficients 3 lam (W (N + k)))
          (generalMonicCoefficients 3 lam (R (N + k))) ≤
        Ceven * X (N + k) := by
    calc
      _ ≤ Lcoeff * dist (W (N + k)) (R (N + k)) :=
        hcoeffLip _ ht.2.1.1 _ ht.2.2.1.1
      _ ≤ Lcoeff * (2 * (Kout * X (N + k))) :=
        mul_le_mul_of_nonneg_left hWRX hLcoeff
      _ = Ceven * X (N + k) := by dsimp only [Ceven]; ring
  have hmapAmbient :
      dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) ≤
        Lmap * dist (W (N + k)) (R (N + k)) :=
    hmapLip _ ht.2.1.1 _ ht.2.2.1.1
  have hoddAmbient :
      dist
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (W (N + k))))
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (R (N + k)))) ≤
        Codd * X (N + k) := by
    calc
      _ ≤ Lcoeff * dist
          (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) :=
        hcoeffLip _ ht.2.1.2 _ ht.2.2.1.2
      _ ≤ Lcoeff * (Lmap * dist (W (N + k)) (R (N + k))) := by
        gcongr
      _ ≤ Lcoeff * (Lmap * (2 * (Kout * X (N + k)))) := by
        gcongr
      _ = Codd * X (N + k) := by dsimp only [Codd]; ring
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard
  have hevenFace :
      generalMonicCoefficients 3 mu (w (N + k)) =
        generalMonicCoefficients 3 lam (R (N + k)) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam completion hcard]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  have hoddFace :
      generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (N + k))) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (R (N + k))) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam completion hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hoddActual :
      threeStepCoefficients lam (y (2 * (N + k) + 1)) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (W (N + k))) := by
    unfold threeStepCoefficients
    rw [spectralWeight_eq_threeStepWeightMap (hblock (2 * (N + k)))]
  have heven :
      ‖threeStepCoefficients lam (y (2 * (N + k))) -
          generalMonicCoefficients 3 mu (w (N + k))‖ ≤
        Ceven * X (N + k) := by
    simpa [threeStepCoefficients, W, hevenFace, dist_eq_norm] using
      hevenAmbient
  have hodd :
      ‖threeStepCoefficients lam (y (2 * (N + k) + 1)) -
          generalMonicCoefficients 3 mu
            (threeStepWeightMap mu (w (N + k)))‖ ≤
        Codd * X (N + k) := by
    simpa [hoddActual, hoddFace, dist_eq_norm] using hoddAmbient
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + k)
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w (N + k)),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (N + k)))), p.2)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  have hX : 0 ≤ X (N + k) := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + k), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hpFace : ‖pFace - p‖ ≤ Cface * X (N + k) := by
    dsimp only [pFace, p, fiveNodeOrbitMultiplierCoefficientPoint]
    simp only [Prod.sub_def, Prod.norm_def, sub_self, norm_zero]
    exact max_le
      (max_le
        (by simpa [Cface, norm_sub_rev] using (heven.trans
          (mul_le_mul_of_nonneg_right (le_max_left Ceven Codd) hX)))
        (by simpa [Cface, norm_sub_rev] using (hodd.trans
          (mul_le_mul_of_nonneg_right (le_max_right Ceven Codd) hX))))
      (mul_nonneg hCface hX)
  have hpAmbient : ‖p - pStar‖ ≤ Camb * X (N + k) := by
    simpa only [p, pStar, X] using hambientN
  change ‖pFace - pStar‖ ≤ C * X (N + k)
  calc
    ‖pFace - pStar‖ ≤ ‖pFace - p‖ + ‖p - pStar‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (pFace - p) (p - pStar)
    _ ≤ Cface * X (N + k) + Camb * X (N + k) :=
      add_le_add hpFace hpAmbient
    _ ≤ C * X (N + k) := by
      dsimp only [C]
      nlinarith

/-- The limiting cubic pair on a cardinal-six completion is exactly the
ordered nodal sextic plus the limiting energy constant. -/
theorem ThreeStepCompletionData.ordered_cardSix_limit_fixedSheet
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    threeStepLimitPolynomial completion.cEven *
        threeStepLimitPolynomial completion.cOdd =
      sixNodeNodalPolynomial
          (orderedCompletionSpectrum hlam completion hcard) +
        Polynomial.C completion.energy := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let p := threeStepCompletionPolynomial
    completion.cEven completion.cOdd completion.energy
  let D := sixNodeNodalPolynomial mu
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hp : p.IsMonicOfDegree 6 := by
    simpa [p] using threeStepCompletionPolynomial_isMonicOfDegree
      completion.cEven completion.cOdd completion.energy
  have hD : D.IsMonicOfDegree 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree mu
  have hdegree : (p - D).natDegree < 6 :=
    hp.natDegree_sub_lt (by omega) hD
  have heval (i : Fin 6) : (p - D).eval (mu i) = 0 := by
    rw [Polynomial.eval_sub]
    have heq := completion.ordered_completion_equation hlam hcard i
    simp only [p, threeStepCompletionPolynomial_eval,
      D, sixNodeNodalPolynomial_eval_node, sub_zero]
    exact sub_eq_zero.mpr heq
  have hzero : p - D = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (p - D) hmu heval
    simpa using hdegree
  have hpD : p = D := sub_eq_zero.mp hzero
  calc
    threeStepLimitPolynomial completion.cEven *
          threeStepLimitPolynomial completion.cOdd =
        p + Polynomial.C completion.energy := by
      dsimp only [p]
      unfold threeStepCompletionPolynomial
      ring
    _ = D + Polynomial.C completion.energy := by rw [hpD]
    _ = sixNodeNodalPolynomial
          (orderedCompletionSpectrum hlam completion hcard) +
        Polynomial.C completion.energy := by rfl

/-- Exact top-coefficient formula for both incoming normals.  In particular,
the upper evaluation depends on the bounded lower root and the lower
evaluation depends on the bounded upper root; the approaching exceptional
root cancels out. -/
theorem SixNodePseudoOrbitFactorSequenceData.incomingNormals_eq_limitProductDefectTop
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let w := orderedCompletionRetraction hlam completion hcard
    let R := sixNodeCanonicalCubic mu (w (N + n)) *
        sixNodeCanonicalCubic mu
          (threeStepWeightMap mu (w (N + n))) -
      threeStepLimitPolynomial completion.cEven *
        threeStepLimitPolynomial completion.cOdd
    factorData.lowerIncomingNormal n =
        R.coeff 4 + (-sigma n - (sixNodeNodalPolynomial mu).coeff 5) *
          R.coeff 5 ∧
      factorData.upperIncomingNormal n =
        R.coeff 4 + (-rho n - (sixNodeNodalPolynomial mu).coeff 5) *
          R.coeff 5 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard
  let K := sixNodeExplicitRecoveredQuadratic mu (w (N + n))
  let D := sixNodeNodalPolynomial mu
  let P := sixNodeCanonicalCubic mu (w (N + n))
  let Q := sixNodeCanonicalCubic mu
    (threeStepWeightMap mu (w (N + n)))
  let Rnodal := P * Q - D
  let Rlimit := P * Q -
    threeStepLimitPolynomial completion.cEven *
      threeStepLimitPolynomial completion.cOdd
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hphase0 : IsSixNodeCanonicalFactorPhase mu (w (N + n))
      (factorData.block n).phase0 := by
    simpa [mu, w] using (factorData.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase mu
      (threeStepWeightMap mu (w (N + n)))
      (factorData.block n).phase1 := by
    simpa [mu, w, sixNodeCanonicalWeightOrbit] using
      (factorData.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal mu (w (N + n)) =
      (factorData.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hmu hphase0 hphase1
      (factorData.block n).chain.1
  have hKphase : K = (factorData.block n).phase0.secondKind := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_eq_secondKind hmu hphase0
  have hKroots : (factorData.block n).phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (factorData.block n).phase0.secondKind_monic
      (factorData.root0 n).1
  have hK : K.IsMonicOfDegree 2 := by
    rw [hKphase]
    exact (factorData.block n).phase0.secondKind_monic
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree mu (w (N + n))
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree mu
      (threeStepWeightMap mu (w (N + n)))
  have hD : D.IsMonicOfDegree 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree mu
  have hRdegree : Rnodal.natDegree ≤ 5 := by
    have hPQ : (P * Q).IsMonicOfDegree 6 := by simpa using hP.mul hQ
    have hlt : Rnodal.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hD
    omega
  have hnormalDefect : sixNodeExplicitFactorNormal mu (w (N + n)) =
      sixNodeMonicSexticAffineTopQuotient D (K * Rnodal) := by
    simpa [K, D, P, Q, Rnodal] using
      (sixNodeExplicitFactorNormal_eq_affineFactorDefect
        (lam := mu) (w := w (N + n)) hK)
  have hfixed := completion.ordered_cardSix_limit_fixedSheet hlam hcard
  have hRrelation : Rnodal = Rlimit + Polynomial.C completion.energy := by
    dsimp only [Rnodal, Rlimit, P, Q, D]
    rw [hfixed]
    ring
  have hR4 : Rnodal.coeff 4 = Rlimit.coeff 4 := by
    rw [hRrelation, Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg (by omega : (4 : ℕ) ≠ 0), add_zero]
  have hR5 : Rnodal.coeff 5 = Rlimit.coeff 5 := by
    rw [hRrelation, Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg (by omega : (5 : ℕ) ≠ 0), add_zero]
  have hK1 : K.coeff 1 = -(rho n + sigma n) := by
    rw [hKphase, hKroots]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  have heval (x : ℝ) :
      (factorData.block n).normal0.eval x =
        Rlimit.coeff 4 + (x + K.coeff 1 - D.coeff 5) *
          Rlimit.coeff 5 := by
    rw [← hnormal, hnormalDefect,
      sixNodeMonicSexticAffineTopQuotient_mul_defect_eval x hK hRdegree,
      hR4, hR5]
  constructor
  · rw [SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal, heval, hK1]
    dsimp only [D]
    ring
  · rw [SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal, heval, hK1]
    dsimp only [D]
    ring

/-- Both incoming root-normal evaluations are pointwise `O(X_n)`. This is
the quantitative `|a_n|+|e_n|=O(X_n)` input in the exceptional-face estimates, expressed before
division by the uniformly separated root gaps. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_incomingNormals_le_energyDefect
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      |factorData.lowerIncomingNormal n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.upperIncomingNormal n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) := by
  obtain ⟨C0, hC0, hpoint⟩ :=
    completion.exists_eventually_ordered_cardSix_coefficientPoint_le_energyDefect
      hlam hblock hcard
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w := orderedCompletionRetraction hlam completion hcard
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect completion
  let D5 := (sixNodeNodalPolynomial mu).coeff 5
  let BLower := max |mu 3| |mu 4| + |D5|
  let BUpper := max |mu 1| |mu 2| + |D5|
  let B := max BLower BUpper
  let A := 3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * B
  let K := A * C0 + 1
  have hBLower : 0 ≤ BLower := by dsimp only [BLower]; positivity
  have hBUpper : 0 ≤ BUpper := by dsimp only [BUpper]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hXtendsto : Tendsto Xd atTop (nhds 0) := by
    have heven := completion.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ completion.energy) atTop
        (nhds completion.energy) := tendsto_const_nhds
    change Tendsto
      (fun n : ℕ ↦ completion.energy - threeStepOrbitEnergy lam y (2 * n))
      atTop (nhds 0)
    simpa [Xd, fiveNodeCompletionEnergyDefect] using hconst.sub heven
  have hscaled : Tendsto (fun n ↦ C0 * Xd n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hXtendsto)
  have hsmall : ∀ᶠ n in atTop, C0 * Xd n ≤ 1 :=
    (hscaled.eventually (eventually_lt_nhds zero_lt_one)).mono
      (fun _ hn ↦ hn.le)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpoint.and hsmall)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  have hm := hM (N + n) (by omega)
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w (N + n)),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (N + n)))),
      (fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)).2)
  have hpointN : ‖pFace - pStar‖ ≤ C0 * Xd (N + n) := by
    simpa only [mu, w, pFace, pStar, Xd] using hm.1
  have hunit : ‖pFace - pStar‖ ≤ 1 := hpointN.trans hm.2
  let cLower := -sigma n - D5
  let cUpper := -rho n - D5
  have hcLower : |cLower| ≤ B := by
    have hsigma : |sigma n| ≤ max |mu 3| |mu 4| :=
      abs_le_max_abs_abs (factorData.root0 n).2.2.1.le
        (factorData.root0 n).2.2.2.le
    calc
      |cLower| = |sigma n + D5| := by
        dsimp only [cLower]
        rw [show -sigma n - D5 = -(sigma n + D5) by ring, abs_neg]
      _ ≤ |sigma n| + |D5| := abs_add_le _ _
      _ ≤ BLower := by dsimp only [BLower]; linarith
      _ ≤ B := le_max_left _ _
  have hcUpper : |cUpper| ≤ B := by
    have hrho : |rho n| ≤ max |mu 1| |mu 2| :=
      abs_le_max_abs_abs (factorData.root0 n).2.1.1.le
        (factorData.root0 n).2.1.2.le
    calc
      |cUpper| = |rho n + D5| := by
        dsimp only [cUpper]
        rw [show -rho n - D5 = -(rho n + D5) by ring, abs_neg]
      _ ≤ |rho n| + |D5| := abs_add_le _ _
      _ ≤ BUpper := by dsimp only [BUpper]; linarith
      _ ≤ B := le_max_right _ _
  have hALower :
      3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |cLower| ≤ A := by
    dsimp only [A]
    linarith
  have hAUpper :
      3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |cUpper| ≤ A := by
    dsimp only [A]
    linarith
  let R := generalMonicPolynomial 3 pFace.1.1 *
      generalMonicPolynomial 3 pFace.1.2 -
    generalMonicPolynomial 3 pStar.1.1 *
      generalMonicPolynomial 3 pStar.1.2
  have htopLower := abs_fiveNode_monicCubicProductTopNormal_sub_le
    pFace pStar cLower hunit
  have htopUpper := abs_fiveNode_monicCubicProductTopNormal_sub_le
    pFace pStar cUpper hunit
  have hexact := factorData.incomingNormals_eq_limitProductDefectTop
    hlam completion hcard n
  have hRpoly :
      sixNodeCanonicalCubic mu (w (N + n)) *
            sixNodeCanonicalCubic mu
              (threeStepWeightMap mu (w (N + n))) -
          threeStepLimitPolynomial completion.cEven *
            threeStepLimitPolynomial completion.cOdd = R := by
    have heven : sixNodeCanonicalCubic mu (w (N + n)) =
        generalMonicPolynomial 3
          (generalMonicCoefficients 3 mu (w (N + n))) := by
      simp [sixNodeCanonicalCubic, generalMonicPolynomial,
        Fin.sum_univ_three]
      ring
    have hodd : sixNodeCanonicalCubic mu
          (threeStepWeightMap mu (w (N + n))) =
        generalMonicPolynomial 3
          (generalMonicCoefficients 3 mu
            (threeStepWeightMap mu (w (N + n)))) := by
      simp [sixNodeCanonicalCubic, generalMonicPolynomial,
        Fin.sum_univ_three]
      ring
    rw [heven, hodd,
      threeStepLimitPolynomial_eq_generalMonicPolynomial_three,
      threeStepLimitPolynomial_eq_generalMonicPolynomial_three]
    rfl
  have hnormalLower : factorData.lowerIncomingNormal n =
      R.coeff 4 + cLower * R.coeff 5 := by
    simpa only [mu, w, D5, cLower, hRpoly] using hexact.1
  have hnormalUpper : factorData.upperIncomingNormal n =
      R.coeff 4 + cUpper * R.coeff 5 := by
    simpa only [mu, w, D5, cUpper, hRpoly] using hexact.2
  have hX : 0 ≤ Xd (N + n) := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  constructor
  · rw [hnormalLower]
    calc
      _ ≤ (3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |cLower|) *
          ‖pFace - pStar‖ := by simpa only [R] using htopLower
      _ ≤ A * ‖pFace - pStar‖ :=
        mul_le_mul_of_nonneg_right hALower (norm_nonneg _)
      _ ≤ A * (C0 * Xd (N + n)) :=
        mul_le_mul_of_nonneg_left hpointN hA.le
      _ ≤ K * Xd (N + n) := by
        dsimp only [K]
        nlinarith
  · rw [hnormalUpper]
    calc
      _ ≤ (3 + |pStar.1.1 2| + |pStar.1.2 2| + 2 * |cUpper|) *
          ‖pFace - pStar‖ := by simpa only [R] using htopUpper
      _ ≤ A * ‖pFace - pStar‖ :=
        mul_le_mul_of_nonneg_right hAUpper (norm_nonneg _)
      _ ≤ A * (C0 * Xd (N + n)) :=
        mul_le_mul_of_nonneg_left hpointN hA.le
      _ ≤ K * Xd (N + n) := by
        dsimp only [K]
        nlinarith

/-- The four source coordinates `a,q` on the upper and reflected lower
exceptional faces are uniformly `O(X_n)`.  The only division is by the
fixed separation between the two labelled root intervals. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalA n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.upperExceptionalPhysicalQ n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.lowerExceptionalPhysicalA n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ∧
        |factorData.lowerExceptionalPhysicalQ n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) := by
  obtain ⟨K0, hK0, hnormal⟩ :=
    factorData.exists_eventually_abs_incomingNormals_le_energyDefect
      hlam hblock completion hcard
  let mu := orderedCompletionSpectrum hlam completion hcard
  let gap := mu 3 - mu 2
  have hgap : 0 < gap := by
    dsimp only [gap]
    exact sub_pos.mpr
      (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
  let Kq := K0 / gap
  let K := max K0 Kq + 1
  have hKq : 0 < Kq := div_pos hK0 hgap
  have hK : 0 < K := by
    dsimp only [K]
    linarith [le_max_right K0 Kq]
  refine ⟨K, hK, ?_⟩
  filter_upwards [hnormal] with n hn
  let X := fiveNodeCompletionEnergyDefect completion (N + n)
  have hX : 0 ≤ X := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hrootGap : gap ≤ sigma n - rho n := by
    have hrho := (factorData.root0 n).2.1.2.le
    have hsigma := (factorData.root0 n).2.2.1.le
    dsimp only [gap, mu]
    linarith
  have hrootGapPos : 0 < sigma n - rho n := hgap.trans_le hrootGap
  have hK0K : K0 ≤ K := by
    exact (le_max_left K0 Kq).trans (by dsimp only [K]; linarith)
  have hKqK : Kq ≤ K := by
    exact (le_max_right K0 Kq).trans (by dsimp only [K]; linarith)
  have hupperA : |factorData.upperExceptionalPhysicalA n| ≤ K * X := by
    rw [SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA,
      abs_neg]
    exact hn.1.trans (mul_le_mul_of_nonneg_right hK0K hX)
  have hlowerA : |factorData.lowerExceptionalPhysicalA n| ≤ K * X := by
    rw [SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA,
      abs_neg]
    exact hn.2.trans (mul_le_mul_of_nonneg_right hK0K hX)
  have hupperQ : |factorData.upperExceptionalPhysicalQ n| ≤ K * X := by
    rw [SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ,
      abs_div, abs_neg, abs_of_pos hrootGapPos]
    apply (div_le_iff₀ hrootGapPos).2
    calc
      |factorData.upperIncomingNormal n| ≤ K0 * X := hn.2
      _ = (Kq * X) * gap := by
        dsimp only [Kq]
        field_simp [hgap.ne']
      _ ≤ (Kq * X) * (sigma n - rho n) :=
        mul_le_mul_of_nonneg_left hrootGap (mul_nonneg hKq.le hX)
      _ ≤ (K * X) * (sigma n - rho n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKqK hX) hrootGapPos.le
  have hlowerQ : |factorData.lowerExceptionalPhysicalQ n| ≤ K * X := by
    rw [SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ,
      abs_div, abs_neg, abs_of_pos hrootGapPos]
    apply (div_le_iff₀ hrootGapPos).2
    calc
      |factorData.lowerIncomingNormal n| ≤ K0 * X := hn.1
      _ = (Kq * X) * gap := by
        dsimp only [Kq]
        field_simp [hgap.ne']
      _ ≤ (Kq * X) * (sigma n - rho n) :=
        mul_le_mul_of_nonneg_left hrootGap (mul_nonneg hKq.le hX)
      _ ≤ (K * X) * (sigma n - rho n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKqK hX) hrootGapPos.le
  simpa only [X] using ⟨hupperA, hupperQ, hlowerA, hlowerQ⟩

/-- The coefficient of `a` in `q-e` tends to zero at the upper root face;
both denominator factors stay uniformly separated by fixed node gaps. -/
private theorem upperExceptionalPhysicalQ_face_coefficient_tendsto_zero
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Tendsto (fun n ↦
      (orderedCompletionSpectrum hlam completion hcard 4 - sigma n) /
        ((orderedCompletionSpectrum hlam completion hcard 4 - rho n) *
          (sigma n - rho n))) atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := (mu 4 - mu 2) * (mu 3 - mu 2)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hd : 0 < d := mul_pos (sub_pos.mpr (hmono (by decide)))
    (sub_pos.mpr (hmono (by decide)))
  have hden (n : ℕ) : d ≤ (mu 4 - rho n) * (sigma n - rho n) := by
    have hrho := (factorData.root0 n).2.1.2.le
    have hsigmaLower := (factorData.root0 n).2.2.1.le
    have hleft0 : 0 ≤ mu 4 - mu 2 := sub_nonneg.mpr
      (hmono (show (2 : Fin 6) < 4 by decide)).le
    have hright0 : 0 ≤ mu 3 - mu 2 := sub_nonneg.mpr
      (hmono (show (2 : Fin 6) < 3 by decide)).le
    have hleft : mu 4 - mu 2 ≤ mu 4 - rho n := by linarith
    have hright : mu 3 - mu 2 ≤ sigma n - rho n := by linarith
    exact mul_le_mul hleft hright hright0
      (by linarith [hrho, hmono (show (2 : Fin 6) < 4 by decide)])
  have hdenPos (n : ℕ) : 0 < (mu 4 - rho n) * (sigma n - rho n) :=
    hd.trans_le (hden n)
  have hinv : ∀ᶠ n in atTop,
      |((mu 4 - rho n) * (sigma n - rho n))⁻¹| ≤ d⁻¹ := by
    apply Filter.Eventually.of_forall
    intro n
    rw [abs_of_pos (inv_pos.mpr (hdenPos n))]
    exact (inv_le_inv₀ (hdenPos n) hd).2 (hden n)
  have hnum : Tendsto (fun n ↦ mu 4 - sigma n) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ mu 4) atTop (nhds (mu 4)) :=
      tendsto_const_nhds
    simpa [mu] using hconst.sub hsigma
  have hprod := bdd_le_mul_tendsto_zero' d⁻¹ hinv hnum
  simpa [mu, div_eq_mul_inv, mul_comm] using hprod

/-- Reflected coefficient of `a` in `q+e`. -/
private theorem lowerExceptionalPhysicalQ_face_coefficient_tendsto_zero
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Tendsto (fun n ↦
      (rho n - orderedCompletionSpectrum hlam completion hcard 1) /
        ((sigma n - orderedCompletionSpectrum hlam completion hcard 1) *
          (sigma n - rho n))) atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d := (mu 3 - mu 1) * (mu 3 - mu 2)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hd : 0 < d := mul_pos (sub_pos.mpr (hmono (by decide)))
    (sub_pos.mpr (hmono (by decide)))
  have hden (n : ℕ) : d ≤ (sigma n - mu 1) * (sigma n - rho n) := by
    have hrhoUpper := (factorData.root0 n).2.1.2.le
    have hsigma := (factorData.root0 n).2.2.1.le
    have hleft0 : 0 ≤ mu 3 - mu 1 := sub_nonneg.mpr
      (hmono (show (1 : Fin 6) < 3 by decide)).le
    have hright0 : 0 ≤ mu 3 - mu 2 := sub_nonneg.mpr
      (hmono (show (2 : Fin 6) < 3 by decide)).le
    have hleft : mu 3 - mu 1 ≤ sigma n - mu 1 := by linarith
    have hright : mu 3 - mu 2 ≤ sigma n - rho n := by linarith
    exact mul_le_mul hleft hright hright0
      (by linarith [hsigma, hmono (show (1 : Fin 6) < 3 by decide)])
  have hdenPos (n : ℕ) : 0 < (sigma n - mu 1) * (sigma n - rho n) :=
    hd.trans_le (hden n)
  have hinv : ∀ᶠ n in atTop,
      |((sigma n - mu 1) * (sigma n - rho n))⁻¹| ≤ d⁻¹ := by
    apply Filter.Eventually.of_forall
    intro n
    rw [abs_of_pos (inv_pos.mpr (hdenPos n))]
    exact (inv_le_inv₀ (hdenPos n) hd).2 (hden n)
  have hnum : Tendsto (fun n ↦ rho n - mu 1) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ mu 1) atTop (nhds (mu 1)) :=
      tendsto_const_nhds
    simpa [mu] using hrho.sub hconst
  have hprod := bdd_le_mul_tendsto_zero' d⁻¹ hinv hnum
  simpa [mu, div_eq_mul_inv, mul_comm] using hprod

/-- A coefficient tending to zero times any scalar sequence that is
eventually `O(X)` is `o(X)`. -/
theorem isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
    {u z X : ℕ → ℝ} {K : ℝ}
    (hu : Tendsto u atTop (nhds 0)) (hK : 0 ≤ K)
    (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hz : ∀ᶠ n in atTop, |z n| ≤ K * X n) :
    (fun n ↦ u n * z n) =o[atTop] X := by
  apply IsLittleO.of_bound
  intro epsilon hepsilon
  let delta := epsilon / (K + 1)
  have hden : 0 < K + 1 := by linarith
  have hdelta : 0 < delta := div_pos hepsilon hden
  have huAbs : Tendsto (fun n ↦ |u n|) atTop (nhds 0) := by
    simpa using hu.abs
  have huSmall : ∀ᶠ n in atTop, |u n| ≤ delta :=
    (huAbs.eventually (eventually_lt_nhds hdelta)).mono fun _ hn ↦ hn.le
  have hratio : delta * K ≤ epsilon := by
    calc
      delta * K = epsilon * (K / (K + 1)) := by
        dsimp only [delta]
        field_simp [hden.ne']
      _ ≤ epsilon * 1 := by
        exact mul_le_mul_of_nonneg_left
          ((div_le_one hden).2 (by linarith)) hepsilon.le
      _ = epsilon := mul_one _
  filter_upwards [huSmall, hX, hz] with n hun hXn hzn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hXn]
  calc
    |u n| * |z n| ≤ delta * (K * X n) :=
      mul_le_mul hun hzn (abs_nonneg _) hdelta.le
    _ = (delta * K) * X n := by ring
    _ ≤ epsilon * X n := mul_le_mul_of_nonneg_right hratio hXn

/-! ## Vanishing of the concrete affine factor normal -/

/-- Every coefficient of the actual phase-zero affine factor normal tends
to zero. This is not a hypothesis: compactness of the ordered
retraction gives a cluster fixed pair, where the exact fixed-sheet/root-pair
identity makes the affine factor normal identically zero. -/
theorem SixNodePseudoOrbitFactorSequenceData.normal0_coeff_tendsto_zero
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
    (j : Fin 2) :
    Tendsto (fun n ↦ (factorData.block n).normal0.coeff (j : ℕ))
      atTop (nhds 0) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦ r (N + n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hnormal (n : ℕ) :
      sixNodeExplicitFactorNormal mu (w n) =
        (factorData.block n).normal0 := by
    apply sixNodeExplicitFactorNormal_eq hmu
      (factorData.block n).phase0_canonical
    · simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).phase1_canonical
    · exact (factorData.block n).chain.1
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hchoose (M : ℕ) : ∃ n : ℕ, M ≤ n ∧
      ε ≤ dist ((factorData.block n).normal0.coeff (j : ℕ)) 0 := by
    obtain ⟨n, hn, hfar⟩ := hbad M
    exact ⟨n, hn, hfar⟩
  choose next hnext hfar using hchoose
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ m ↦ next (m + 1))
  have hφstep (n : ℕ) : φ n < φ (n + 1) := by
    change φ n < next (φ n + 1)
    exact (Nat.lt_succ_self _).trans_le (hnext (φ n + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφstep
  have hfarφ (n : ℕ) :
      ε ≤ dist ((factorData.block (φ n)).normal0.coeff (j : ℕ)) 0 := by
    cases n with
    | zero => exact hfar 0
    | succ n => exact hfar (φ n + 1)
  have hwSimplex (n : ℕ) : w (φ n) ∈ stdSimplex ℝ (Fin 6) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by norm_num) (N + φ n)
  obtain ⟨wStar, _hwStar, ψ, hψ, hwSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).tendsto_subseq hwSimplex
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  let χFull : ℕ → ℕ := fun n ↦ N + χ n
  have hχFull : StrictMono χFull := by
    intro a b hab
    exact Nat.add_lt_add_left (hχ hab) N
  have hwSub' : Tendsto (fun n ↦ w (χ n)) atTop (nhds wStar) := by
    simpa [χ, Function.comp_def] using hwSub
  have hwCluster : MapClusterPt wStar atTop r := by
    apply MapClusterPt.of_comp hχFull.tendsto_atTop
    have hsubFull : Tendsto (fun n ↦ r (χFull n)) atTop
        (nhds wStar) := by
      simpa [w, χFull] using hwSub'
    exact hsubFull.mapClusterPt
  obtain ⟨clusterData⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hwCluster
  have hnormalStar : sixNodeExplicitFactorNormal mu wStar = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      clusterData.fixedSheet clusterData.recovered_eq
  have hcontinuous : Tendsto
      (fun n ↦ (sixNodeExplicitFactorNormal mu (w (χ n))).coeff (j : ℕ))
      atTop (nhds ((sixNodeExplicitFactorNormal mu wStar).coeff (j : ℕ))) := by
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff hmu
      clusterData.det_ne
      (by rw [clusterData.energy_eq]; exact completion.energy_pos.ne')
      clusterData.next_det_ne j).continuousAt.tendsto.comp hwSub'
  have hzero : Tendsto
      (fun n ↦ (factorData.block (χ n)).normal0.coeff (j : ℕ))
      atTop (nhds 0) := by
    have hcontinuous' : Tendsto
        (fun n ↦ (sixNodeExplicitFactorNormal mu (w (χ n))).coeff (j : ℕ))
        atTop (nhds 0) := by
      simpa [hnormalStar] using hcontinuous
    exact hcontinuous'.congr'
      (Filter.Eventually.of_forall fun n ↦ by rw [hnormal (χ n)])
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
  exact (not_lt_of_ge (hfarφ (ψ M))) (by
    simpa [χ, Function.comp_def] using hM M (le_refl M))

/-- Evaluation of the concrete affine factor normal at the moving upper
root tends to zero. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal_tendsto_zero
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
    Tendsto factorData.upperIncomingNormal atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hcoeff0 : Tendsto
      (fun n ↦ (factorData.block n).normal0.coeff 0) atTop (nhds 0) := by
    simpa using factorData.normal0_coeff_tendsto_zero
      hlam hblock hnonzero completion hcard (0 : Fin 2)
  have hcoeff1 : Tendsto
      (fun n ↦ (factorData.block n).normal0.coeff 1) atTop (nhds 0) := by
    simpa using factorData.normal0_coeff_tendsto_zero
      hlam hblock hnonzero completion hcard (1 : Fin 2)
  let C := max |mu 3| |mu 4|
  have hsigmaBound : ∀ᶠ n in atTop, |sigma n| ≤ C := by
    apply Filter.Eventually.of_forall
    intro n
    exact abs_le_max_abs_abs (factorData.root0 n).2.2.1.le
      (factorData.root0 n).2.2.2.le
  have hlinear := bdd_le_mul_tendsto_zero' C hsigmaBound hcoeff1
  have hsum : Tendsto (fun n ↦
      sigma n * (factorData.block n).normal0.coeff 1 +
        (factorData.block n).normal0.coeff 0) atTop (nhds 0) := by
    simpa only [zero_add] using hlinear.add hcoeff0
  apply hsum.congr'
  apply Filter.Eventually.of_forall
  intro n
  rw [SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal,
    Polynomial.eq_X_add_C_of_natDegree_le_one
      (factorData.block n).chain.1.1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- Reflected moving-root evaluation tends to zero. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal_tendsto_zero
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
    Tendsto factorData.lowerIncomingNormal atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hcoeff0 : Tendsto
      (fun n ↦ (factorData.block n).normal0.coeff 0) atTop (nhds 0) := by
    simpa using factorData.normal0_coeff_tendsto_zero
      hlam hblock hnonzero completion hcard (0 : Fin 2)
  have hcoeff1 : Tendsto
      (fun n ↦ (factorData.block n).normal0.coeff 1) atTop (nhds 0) := by
    simpa using factorData.normal0_coeff_tendsto_zero
      hlam hblock hnonzero completion hcard (1 : Fin 2)
  let C := max |mu 1| |mu 2|
  have hrhoBound : ∀ᶠ n in atTop, |rho n| ≤ C := by
    apply Filter.Eventually.of_forall
    intro n
    exact abs_le_max_abs_abs (factorData.root0 n).2.1.1.le
      (factorData.root0 n).2.1.2.le
  have hlinear := bdd_le_mul_tendsto_zero' C hrhoBound hcoeff1
  have hsum : Tendsto (fun n ↦
      rho n * (factorData.block n).normal0.coeff 1 +
        (factorData.block n).normal0.coeff 0) atTop (nhds 0) := by
    simpa only [zero_add] using hlinear.add hcoeff0
  apply hsum.congr'
  apply Filter.Eventually.of_forall
  intro n
  rw [SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal,
    Polynomial.eq_X_add_C_of_natDegree_le_one
      (factorData.block n).chain.1.1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- The source full-root upper normal `q` tends to zero without an extra
analytic assumption.  The denominator is uniformly separated by the two
fixed labelled-root gaps. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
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
    Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let gapMin := mu 3 - mu 2
  have hgapMin : 0 < gapMin := sub_pos.mpr
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
  have hinvBound : ∀ᶠ n in atTop, |(sigma n - rho n)⁻¹| ≤ gapMin⁻¹ := by
    apply Filter.Eventually.of_forall
    intro n
    have hgap : gapMin ≤ sigma n - rho n :=
      exceptional_rootGap_lower (factorData.root0 n).2.1
        (factorData.root0 n).2.2
    have hgapPos : 0 < sigma n - rho n := hgapMin.trans_le hgap
    rw [abs_of_pos (inv_pos.mpr hgapPos)]
    exact inv_anti₀ hgapMin hgap
  have hnormal : Tendsto (fun n ↦ -factorData.upperIncomingNormal n)
      atTop (nhds 0) := by
    simpa using (factorData.upperIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hproduct := bdd_le_mul_tendsto_zero' gapMin⁻¹ hinvBound hnormal
  apply hproduct.congr'
  apply Filter.Eventually.of_forall
  intro n
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
  ring

/-- Reflected full-root normal convergence. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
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
    Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let gapMin := mu 3 - mu 2
  have hgapMin : 0 < gapMin := sub_pos.mpr
    (orderedCompletionSpectrum_strictMono hlam completion hcard (by decide))
  have hinvBound : ∀ᶠ n in atTop, |(sigma n - rho n)⁻¹| ≤ gapMin⁻¹ := by
    apply Filter.Eventually.of_forall
    intro n
    have hgap : gapMin ≤ sigma n - rho n :=
      exceptional_rootGap_lower (factorData.root0 n).2.1
        (factorData.root0 n).2.2
    have hgapPos : 0 < sigma n - rho n := hgapMin.trans_le hgap
    rw [abs_of_pos (inv_pos.mpr hgapPos)]
    exact inv_anti₀ hgapMin hgap
  have hnormal : Tendsto (fun n ↦ -factorData.lowerIncomingNormal n)
      atTop (nhds 0) := by
    simpa using (factorData.lowerIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hproduct := bdd_le_mul_tendsto_zero' gapMin⁻¹ hinvBound hnormal
  apply hproduct.congr'
  apply Filter.Eventually.of_forall
  intro n
  unfold SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ
  ring

/-! ## The external remainder coefficient -/

/-- The external-mass slice whose value at the completion mass is
the next upper physical `q`. Both its numerator and its root-gap
denominator are evaluated on the same finite-external returned core. -/
def sixNodeUpperExceptionalExternalPhysicalQSlice
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (Z : iota → ℝ) : ℝ :=
  sixNodeExternalReturnedMovingUpperPhysicalQJoint
    (orderedCompletionSpectrum hlam completion hcard) lam
    ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), Z)

/-- Reflected external-mass slice. -/
def sixNodeLowerExceptionalExternalPhysicalQSlice
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (Z : iota → ℝ) : ℝ :=
  sixNodeExternalReturnedMovingLowerPhysicalQJoint
    (orderedCompletionSpectrum hlam completion hcard) lam
    ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), Z)

/-- Coordinate form of the exact zero-external two-block multiplier. The
normalization used by the external core chart cancels the intermediate
energy, leaving the square of the product multiplier `P Q / H`.
This is the algebraic starting point of the normalized square. -/
theorem sixNodeExternalReturnedCoreChart_zero_apply_eq_weight_mul_multiplier_sq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mu : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) (i : Fin 6)
    (hH : threeStepWeightEnergy mu w ≠ 0)
    (hdetMap : (finiteMomentGram 3 mu
      (threeStepWeightMap mu w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu w)).det ≠ 0)
    (hJ : threeStepWeightEnergy mu
      (threeStepWeightMap mu w) ≠ 0) :
    sixNodeExternalReturnedCoreChart mu eta w 0 i =
      w i *
        ((threeStepWeightEval mu w (mu i) *
            threeStepWeightEval mu (threeStepWeightMap mu w) (mu i)) /
          threeStepWeightEnergy mu w) ^ 2 := by
  have hzero := congrFun
    (sixNodeExternalReturnedCoreChart_zero_eq_mul_return
      eta hH hdetMap hdetRaw hJ) i
  rw [hzero]
  change
    (threeStepWeightEnergy mu (threeStepWeightMap mu w) /
        threeStepWeightEnergy mu w) *
        ((w i * threeStepWeightEval mu w (mu i) ^ 2 /
            threeStepWeightEnergy mu w) *
          threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) ^ 2 /
            threeStepWeightEnergy mu (threeStepWeightMap mu w)) = _
  field_simp [hH, hJ]

/-- The total mass of the raw zero-external returned core chart is exactly
the intermediate-to-current energy ratio.  In particular, projective
normalization introduces no new boundary singularity at a regular
completion fixed pair. -/
theorem sixNodeExternalReturnedCoreChart_zero_sum_eq_energy_ratio
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mu : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ)
    (hH : threeStepWeightEnergy mu w ≠ 0)
    (hdetMap : (finiteMomentGram 3 mu
      (threeStepWeightMap mu w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu w)).det ≠ 0)
    (hJ : threeStepWeightEnergy mu
      (threeStepWeightMap mu w) ≠ 0) :
    (∑ j, sixNodeExternalReturnedCoreChart mu eta w 0 j) =
      threeStepWeightEnergy mu (threeStepWeightMap mu w) /
        threeStepWeightEnergy mu w := by
  rw [sixNodeExternalReturnedCoreChart_zero_eq_mul_return
    eta hH hdetMap hdetRaw hJ,
    ← Finset.mul_sum, threeStepWeightReturn_sum hJ, mul_one]

/-- At a completion fixed-pair point, the zero-external returned core chart
has nonzero total mass. This is the intrinsic denominator certificate for
the projectively normalized chart, including endpoint faces. -/
theorem SixNodeCompletionClusterFixedPairData.externalReturnedCoreChart_zero_sum_ne
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (eta : κ → ℝ)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hH : H ≠ 0) :
    (∑ j, sixNodeExternalReturnedCoreChart mu eta w 0 j) ≠ 0 := by
  rw [sixNodeExternalReturnedCoreChart_zero_sum_eq_energy_ratio
    mu eta w (d.energy_eq.trans_ne hH) d.next_det_ne d.raw_det_ne
      d.next_energy_pos.ne']
  exact div_ne_zero d.next_energy_pos.ne' (d.energy_eq.trans_ne hH)

/-- One projectively normalized returned-core coordinate on the full moving
core/root/external-mass chart. -/
def sixNodeExternalReturnedCoreNormalizedJointCoordinate
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mu : Fin 6 → ℝ) (eta : κ → ℝ) (i : Fin 6)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeExternalReturnedCoreJointChart mu eta p i /
    ∑ j, sixNodeExternalReturnedCoreJointChart mu eta p j

/-- Projective normalization is smooth wherever the underlying returned
core chart is regular and its total mass is nonzero. -/
theorem contDiffAt_sixNodeExternalReturnedCoreNormalizedJointCoordinate
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mu : Fin 6 → ℝ) (eta : κ → ℝ) (i : Fin 6)
    {p : SixNodeExternalReturnPoint κ}
    (hregular : SixNodeExternalReturnedJointRegular mu eta p)
    (hsum : (∑ j, sixNodeExternalReturnedCoreJointChart mu eta p j) ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreNormalizedJointCoordinate mu eta i) p := by
  have hchart : ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreJointChart mu eta) p :=
    contDiffAt_sixNodeExternalReturnedCoreJointChart mu eta hregular
  have hcoord (j : Fin 6) : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalReturnedCoreJointChart mu eta q j) p :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) j
      (sixNodeExternalReturnedCoreJointChart mu eta p)).comp p hchart
  unfold sixNodeExternalReturnedCoreNormalizedJointCoordinate
  apply (hcoord i).div
  · apply ContDiffAt.sum
    intro j _
    exact hcoord j
  · exact hsum

/-- Every completion fixed-pair point is a smooth point of each normalized
returned-core coordinate.  The conclusion is endpoint- and
factor-collision-safe because it uses only the intrinsic fixed-pair
regularity package. -/
theorem SixNodeCompletionClusterFixedPairData.contDiffAt_externalReturnedCoreNormalizedJointCoordinate
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H t : ℝ}
    (eta : κ → ℝ) (i : Fin 6)
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreNormalizedJointCoordinate mu eta i)
      ((w, t), 0) := by
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, t), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) eta hord hHpos d
  have hsum :
      (∑ j, sixNodeExternalReturnedCoreJointChart
        mu eta ((w, t), 0) j) ≠ 0 := by
    simpa [sixNodeExternalReturnedCoreJointChart] using
      d.externalReturnedCoreChart_zero_sum_ne eta hHpos.ne'
  exact contDiffAt_sixNodeExternalReturnedCoreNormalizedJointCoordinate
    mu eta i hregular.1 hsum

/-- Uniform first-order external-mass control for a projectively normalized
returned-core coordinate.  The compact locus contains every moving
completion base and any bounded labelled endpoint; fixed-pair regularity
proves both the return denominators and the projective denominator at all
zero-external cluster points. -/
theorem ThreeStepCompletionData.exists_eventually_externalReturnedCoreNormalizedCoordinate_sub_zero_le_outside
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (t : ℕ → ℝ) {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b)
    (i : Fin 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeExternalReturnedCoreNormalizedJointCoordinate
            (orderedCompletionSpectrum hlam completion hcard) lam i
            ((orderedCompletionRetraction hlam completion hcard (N + n), t n),
              sixNodeCompletionExternalMass completion (N + n)) -
          sixNodeExternalReturnedCoreNormalizedJointCoordinate
            (orderedCompletionSpectrum hlam completion hcard) lam i
            ((orderedCompletionRetraction hlam completion hcard (N + n), t n),
              0)| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard
  let K : Set (SixNodeExternalReturnPoint iota) :=
    sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t
  let massSum : SixNodeExternalReturnPoint iota → ℝ := fun p ↦
    ∑ j, sixNodeExternalReturnedCoreJointChart mu lam p j
  let U : Set (SixNodeExternalReturnPoint iota) :=
    {p | SixNodeExternalReturnedMovingRootRegular mu lam p ∧
      massSum p ≠ 0}
  let V : SixNodeExternalReturnPoint iota → ℝ :=
    sixNodeExternalReturnedCoreNormalizedJointCoordinate mu lam i
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hord : SixNodeStrictOrder mu := by
    have hs := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hs (by decide), hs (by decide), hs (by decide),
      hs (by decide), hs (by decide)⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N t ht
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hregularEvent : ∀ᶠ q in nhds p,
        SixNodeExternalReturnedMovingRootRegular mu lam q :=
      (isOpen_sixNodeExternalReturnedMovingRootRegular
        mu lam hmu).mem_nhds hp.1
    have hchart : ContDiffAt ℝ ⊤
        (sixNodeExternalReturnedCoreJointChart mu lam) p :=
      contDiffAt_sixNodeExternalReturnedCoreJointChart
        mu lam hp.1.1
    have hsumSmooth : ContDiffAt ℝ ⊤ massSum p := by
      dsimp only [massSum]
      apply ContDiffAt.sum
      intro j _
      exact (contDiffAt_apply ℝ (fun _ ↦ ℝ) j
        (sixNodeExternalReturnedCoreJointChart mu lam p)).comp p
          hchart
    have hsumContinuous : ContinuousAt massSum p :=
      hsumSmooth.continuousAt
    have hsumEvent : ∀ᶠ q in nhds p, massSum q ≠ 0 :=
      hsumContinuous.eventually_ne hp.2
    change ∀ᶠ q in nhds p,
      SixNodeExternalReturnedMovingRootRegular mu lam q ∧
        massSum q ≠ 0
    filter_upwards [hregularEvent, hsumEvent] with q hq hs
    exact ⟨hq, hs⟩
  have hKU : K ⊆ U := by
    intro p hp
    obtain ⟨base, hbase, rfl⟩ := hp
    rcases base with ⟨w, t0⟩
    have hwCluster : MapClusterPt w atTop r := by
      obtain ⟨phi, hphi, hsub⟩ := hbase.tendsto_subseq
      have hwSub : Tendsto (fun n ↦ r (N + phi n)) atTop
          (nhds w) := by
        simpa [r, Function.comp_def] using
          (continuous_fst.tendsto (w, t0)).comp hsub
      have hwTailCluster : MapClusterPt w atTop
          (fun n ↦ r (N + n)) :=
        hwSub.mapClusterPt.of_comp hphi.tendsto_atTop
      have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
        simpa [Nat.add_comm] using tendsto_add_atTop_nat N
      exact hwTailCluster.of_comp hshift
    obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero completion hcard hwCluster
    have hregular : SixNodeExternalReturnedMovingRootRegular
        mu lam ((w, t0), 0) :=
      sixNodeCompletionClusterFixedPair_movingRootRegular
        (lam := lam) lam hord completion.energy_pos d
    have hsum : massSum ((w, t0), 0) ≠ 0 := by
      simpa [massSum, sixNodeExternalReturnedCoreJointChart] using
        d.externalReturnedCoreChart_zero_sum_ne lam
          completion.energy_pos.ne'
    exact ⟨hregular, hsum⟩
  obtain ⟨delta, hdelta, htube⟩ :=
    hKcompact.exists_cthickening_subset_open hU hKU
  let T := Metric.cthickening delta K
  have hTcompact : IsCompact T := hKcompact.cthickening
  obtain ⟨C, hC, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt hTcompact
      (f := V) (by
        intro p hp
        have hpU := htube hp
        exact
          (contDiffAt_sixNodeExternalReturnedCoreNormalizedJointCoordinate
            mu lam i hpU.1.1 hpU.2).of_le (by norm_num))
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N t ht hdelta
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbox] with n hn
  let base : SixNodeExternalReturnBase :=
    (r (N + n), t n)
  let E : iota → ℝ :=
    sixNodeCompletionExternalMass completion (N + n)
  let outside : ℝ := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let p : SixNodeExternalReturnPoint iota := (base, 0)
  let q : SixNodeExternalReturnPoint iota := (base, E)
  have hE (k : iota) : 0 ≤ E k :=
    sixNodeCompletionExternalMass_nonneg completion (N + n) k
  have hsumE : ∑ k, E k = outside := by
    simpa [E, outside] using
      sum_sixNodeCompletionExternalMass completion (N + n)
  have houtside : 0 ≤ outside := by
    rw [← hsumE]
    exact Finset.sum_nonneg fun k _ ↦ hE k
  have hEnorm : ‖E‖ ≤ outside := by
    rw [pi_norm_le_iff_of_nonneg houtside]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hE k)]
    calc
      E k ≤ ∑ j, E j :=
        Finset.single_le_sum (fun j _ ↦ hE j) (Finset.mem_univ k)
      _ = outside := hsumE
  have hpT : p ∈ T := by
    apply hn 0
    intro k
    exact ⟨le_rfl, hE k⟩
  have hqT : q ∈ T := by
    apply hn E
    intro k
    exact ⟨hE k, le_rfl⟩
  have hdist : dist q p = ‖E‖ := by
    simp [q, p, base]
  have hbound : |V q - V p| ≤ C * outside := by
    calc
      |V q - V p| = dist (V q) (V p) := by rw [Real.dist_eq]
      _ ≤ C * dist q p := hLip q hqT p hpT
      _ = C * ‖E‖ := by rw [hdist]
      _ ≤ C * outside := mul_le_mul_of_nonneg_left hEnorm hC
  simpa [V, q, p, base, E, outside, mu, r] using hbound

/-- Projectively normalized zero-external return. The extra energy ratio
in the raw core chart cancels against its total mass, leaving the standard
two-block multiplier with denominator `H₀ H₁`. This is the coordinate law. -/
theorem sixNodeExternalReturnedCoreChart_zero_normalized_apply_eq_weight_mul_multiplier_sq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (mu : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) (i : Fin 6)
    (hH : threeStepWeightEnergy mu w ≠ 0)
    (hdetMap : (finiteMomentGram 3 mu
      (threeStepWeightMap mu w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu w)).det ≠ 0)
    (hJ : threeStepWeightEnergy mu
      (threeStepWeightMap mu w) ≠ 0) :
    sixNodeExternalReturnedCoreChart mu eta w 0 i /
        ∑ j, sixNodeExternalReturnedCoreChart mu eta w 0 j =
      w i *
        (threeStepWeightEval mu w (mu i) *
            threeStepWeightEval mu (threeStepWeightMap mu w) (mu i)) ^ 2 /
          (threeStepWeightEnergy mu w *
            threeStepWeightEnergy mu (threeStepWeightMap mu w)) := by
  have hcoord :=
    sixNodeExternalReturnedCoreChart_zero_apply_eq_weight_mul_multiplier_sq
      mu eta w i hH hdetMap hdetRaw hJ
  have hsum := sixNodeExternalReturnedCoreChart_zero_sum_eq_energy_ratio
    mu eta w hH hdetMap hdetRaw hJ
  rw [hcoord, hsum]
  field_simp [hH, hJ]

/-- The preceding multiplier identity specialized to an actual canonical
factor block.  All regularity hypotheses are discharged by the positive
six-node phase data. -/
theorem SixNodePseudoOrbitFactorSequenceData.externalReturnedCoreChart_zero_apply_eq_phaseMultiplier_sq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {mu w rho sigma rhoReturn sigmaReturn}
    (hmu : Function.Injective mu)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) (n : ℕ) (i : Fin 6) :
    sixNodeExternalReturnedCoreChart mu eta (w n) 0 i =
      w n i *
        (((factorData.block n).phase0.cubic.eval (mu i) *
            (factorData.block n).phase1.cubic.eval (mu i)) /
          (factorData.block n).phase0.energy) ^ 2 := by
  have hw (j : Fin 6) : 0 < w n j := by
    simpa using (factorData.block n).weight_positive (0 : Fin 4) j
  have hu (j : Fin 6) : 0 < threeStepWeightMap mu (w n) j := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (1 : Fin 4) j
  have hH : 0 < threeStepWeightEnergy mu (w n) :=
    sixNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hJ : 0 < threeStepWeightEnergy mu
      (threeStepWeightMap mu (w n)) :=
    sixNode_threeStepWeightEnergy_pos_of_positive hmu hu
  have hdetMap : (finiteMomentGram 3 mu
      (threeStepWeightMap mu (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hu
  have hrawEq : threeStepUnnormalizedNextWeight mu (w n) =
      fun j ↦ threeStepWeightEnergy mu (w n) *
        threeStepWeightMap mu (w n) j := by
    funext j
    unfold threeStepUnnormalizedNextWeight threeStepWeightMap
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hH.ne']
  have hrawPos (j : Fin 6) :
      0 < threeStepUnnormalizedNextWeight mu (w n) j := by
    rw [hrawEq]
    exact mul_pos hH (hu j)
  have hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hrawPos
  have h := sixNodeExternalReturnedCoreChart_zero_apply_eq_weight_mul_multiplier_sq
    mu eta (w n) i hH.ne' hdetMap hdetRaw hJ.ne'
  rw [h]
  have hc0 : threeStepWeightEval mu (w n) (mu i) =
      (factorData.block n).phase0.cubic.eval (mu i) := by
    calc
      threeStepWeightEval mu (w n) (mu i) =
          (sixNodeCanonicalCubic mu (w n)).eval (mu i) := by
        rw [sixNodeCanonicalCubic_eval]
      _ = (factorData.block n).phase0.cubic.eval (mu i) := by
        have hphase := congrArg (fun p : Polynomial ℝ ↦ p.eval (mu i))
          (factorData.block n).phase0_canonical.cubic_eq
        simpa using hphase.symm
  have hc1 : threeStepWeightEval mu
      (threeStepWeightMap mu (w n)) (mu i) =
      (factorData.block n).phase1.cubic.eval (mu i) := by
    rw [← sixNodeCanonicalCubic_eval,
      (factorData.block n).phase1_canonical.cubic_eq]
    rfl
  have henergy : threeStepWeightEnergy mu (w n) =
      (factorData.block n).phase0.energy :=
    (factorData.block n).phase0_canonical.energy_eq.symm
  rw [hc0, hc1, henergy]

/-- Canonical-factor specialization of the projectively normalized
multiplier law. -/
theorem SixNodePseudoOrbitFactorSequenceData.externalReturnedCoreChart_zero_normalized_apply_eq_phaseMultiplier_sq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {mu w rho sigma rhoReturn sigmaReturn}
    (hmu : Function.Injective mu)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) (n : ℕ) (i : Fin 6) :
    sixNodeExternalReturnedCoreChart mu eta (w n) 0 i /
        ∑ j, sixNodeExternalReturnedCoreChart mu eta (w n) 0 j =
      w n i *
        ((factorData.block n).phase0.cubic.eval (mu i) *
          (factorData.block n).phase1.cubic.eval (mu i)) ^ 2 /
        ((factorData.block n).phase0.energy *
          (factorData.block n).phase1.energy) := by
  have hw (j : Fin 6) : 0 < w n j := by
    simpa using (factorData.block n).weight_positive (0 : Fin 4) j
  have hu (j : Fin 6) : 0 < threeStepWeightMap mu (w n) j := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (1 : Fin 4) j
  have hH : 0 < threeStepWeightEnergy mu (w n) :=
    sixNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hJ : 0 < threeStepWeightEnergy mu
      (threeStepWeightMap mu (w n)) :=
    sixNode_threeStepWeightEnergy_pos_of_positive hmu hu
  have hdetMap : (finiteMomentGram 3 mu
      (threeStepWeightMap mu (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hu
  have hrawEq : threeStepUnnormalizedNextWeight mu (w n) =
      fun j ↦ threeStepWeightEnergy mu (w n) *
        threeStepWeightMap mu (w n) j := by
    funext j
    unfold threeStepUnnormalizedNextWeight threeStepWeightMap
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hH.ne']
  have hrawPos (j : Fin 6) :
      0 < threeStepUnnormalizedNextWeight mu (w n) j := by
    rw [hrawEq]
    exact mul_pos hH (hu j)
  have hdetRaw : (finiteMomentGram 3 mu
      (threeStepUnnormalizedNextWeight mu (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hmu hrawPos
  have h :=
    sixNodeExternalReturnedCoreChart_zero_normalized_apply_eq_weight_mul_multiplier_sq
      mu eta (w n) i hH.ne' hdetMap hdetRaw hJ.ne'
  have hc0 : threeStepWeightEval mu (w n) (mu i) =
      (factorData.block n).phase0.cubic.eval (mu i) := by
    rw [← sixNodeCanonicalCubic_eval,
      (factorData.block n).phase0_canonical.cubic_eq]
    rfl
  have hc1 : threeStepWeightEval mu
      (threeStepWeightMap mu (w n)) (mu i) =
      (factorData.block n).phase1.cubic.eval (mu i) := by
    rw [← sixNodeCanonicalCubic_eval,
      (factorData.block n).phase1_canonical.cubic_eq]
    rfl
  have henergy0 : threeStepWeightEnergy mu (w n) =
      (factorData.block n).phase0.energy :=
    (factorData.block n).phase0_canonical.energy_eq.symm
  have henergy1 : threeStepWeightEnergy mu
      (threeStepWeightMap mu (w n)) =
      (factorData.block n).phase1.energy := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).phase1_canonical.energy_eq.symm
  simpa only [hc0, hc1, henergy0, henergy1] using h

/-- Upper completion-coordinate instance of the zero-external
multiplier law: the omitted mass is multiplied by the square of
the exact two-cubic factor multiplier. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalZeroExternalMass_eq_phaseMultiplier_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    sixNodeExternalReturnedCoreChart
        (orderedCompletionSpectrum hlam completion hcard) eta
        (orderedCompletionRetraction hlam completion hcard (N + n)) 0 4 =
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        (((factorData.block n).phase0.cubic.eval
              (orderedCompletionSpectrum hlam completion hcard 4) *
            (factorData.block n).phase1.cubic.eval
              (orderedCompletionSpectrum hlam completion hcard 4)) /
          (factorData.block n).phase0.energy) ^ 2 := by
  simpa only [sixNodeUpperExceptionalOmittedMass, orderedCompletionSpectrum] using
    factorData.externalReturnedCoreChart_zero_apply_eq_phaseMultiplier_sq
      (mu := orderedCompletionSpectrum hlam completion hcard)
      (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
      eta n 4

/-- Reflected lower completion-coordinate instance of the normalized square. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalZeroExternalMass_eq_phaseMultiplier_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    sixNodeExternalReturnedCoreChart
        (orderedCompletionSpectrum hlam completion hcard) eta
        (orderedCompletionRetraction hlam completion hcard (N + n)) 0 1 =
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        (((factorData.block n).phase0.cubic.eval
              (orderedCompletionSpectrum hlam completion hcard 1) *
            (factorData.block n).phase1.cubic.eval
              (orderedCompletionSpectrum hlam completion hcard 1)) /
          (factorData.block n).phase0.energy) ^ 2 := by
  simpa only [sixNodeLowerExceptionalOmittedMass, orderedCompletionSpectrum] using
    factorData.externalReturnedCoreChart_zero_apply_eq_phaseMultiplier_sq
      (mu := orderedCompletionSpectrum hlam completion hcard)
      (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
      eta n 1

/-- Projectively normalized upper-face specialization of the zero-external multiplier. Unlike the raw chart coordinate, this
is on the same probability-simplex normalization as the next completion
retraction. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalZeroExternalNormalizedMass_eq_phaseMultiplier_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) eta
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 4 /
        ∑ j, sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) eta
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 j =
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        ((factorData.block n).phase0.cubic.eval
            (orderedCompletionSpectrum hlam completion hcard 4) *
          (factorData.block n).phase1.cubic.eval
            (orderedCompletionSpectrum hlam completion hcard 4)) ^ 2 /
        ((factorData.block n).phase0.energy *
          (factorData.block n).phase1.energy) := by
  simpa only [sixNodeUpperExceptionalOmittedMass,
    orderedCompletionSpectrum] using
    factorData.externalReturnedCoreChart_zero_normalized_apply_eq_phaseMultiplier_sq
      (mu := orderedCompletionSpectrum hlam completion hcard)
      (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
      eta n 4

/-- Reflected projectively normalized zero-external multiplier law. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalZeroExternalNormalizedMass_eq_phaseMultiplier_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (eta : κ → ℝ) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) eta
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 1 /
        ∑ j, sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) eta
          (orderedCompletionRetraction hlam completion hcard (N + n)) 0 j =
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        ((factorData.block n).phase0.cubic.eval
            (orderedCompletionSpectrum hlam completion hcard 1) *
          (factorData.block n).phase1.cubic.eval
            (orderedCompletionSpectrum hlam completion hcard 1)) ^ 2 /
        ((factorData.block n).phase0.energy *
          (factorData.block n).phase1.energy) := by
  simpa only [sixNodeLowerExceptionalOmittedMass,
    orderedCompletionSpectrum] using
    factorData.externalReturnedCoreChart_zero_normalized_apply_eq_phaseMultiplier_sq
      (mu := orderedCompletionSpectrum hlam completion hcard)
      (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
      eta n 1

/-- The next completion retraction is the projective normalization
of the finite-external returned core chart. This removes the positive
common scale in the completion adapter and is the exact finite-external
counterpart of the zero-external multiplier law. -/
theorem orderedCompletionRetraction_succ_eq_normalized_externalReturnedCoreChart
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (n : ℕ) (i : Fin 6) :
    orderedCompletionRetraction hlam completion hcard (n + 1) i =
      sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard n)
          (sixNodeCompletionExternalMass completion n) i /
        ∑ j, sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard n)
          (sixNodeCompletionExternalMass completion n) j := by
  let c := sixNodeCompletionExternalReturnScale
    hlam completion hcard n
  let wNext := orderedCompletionRetraction
    hlam completion hcard (n + 1)
  have hc : 0 < c := by
    exact sixNodeCompletionExternalReturnScale_pos
      hlam hblock hnonzero completion hcard n
  have hchart := sixNodeExternalReturnedCoreChart_completion_eq_scale_next
    hlam hblock hnonzero completion hcard n
  have hsum : ∑ j, wNext j = 1 := by
    exact (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by norm_num) (n + 1)).2
  rw [hchart]
  change wNext i = c * wNext i / ∑ j, c * wNext j
  rw [← Finset.mul_sum, hsum, mul_one]
  field_simp [hc.ne']

/-- Upper omitted-mass specialization of the normalized actual-return
identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalOmittedMass_succ_eq_normalized_externalReturnedCoreChart
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N (n + 1) =
      sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (sixNodeCompletionExternalMass completion (N + n)) 4 /
        ∑ j, sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (sixNodeCompletionExternalMass completion (N + n)) j := by
  unfold sixNodeUpperExceptionalOmittedMass
  simpa only [Nat.add_assoc] using
    orderedCompletionRetraction_succ_eq_normalized_externalReturnedCoreChart
      hlam hblock hnonzero completion hcard (N + n) 4

/-- Reflected lower omitted-mass specialization. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalOmittedMass_succ_eq_normalized_externalReturnedCoreChart
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (_factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N (n + 1) =
      sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (sixNodeCompletionExternalMass completion (N + n)) 1 /
        ∑ j, sixNodeExternalReturnedCoreChart
          (orderedCompletionSpectrum hlam completion hcard) lam
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (sixNodeCompletionExternalMass completion (N + n)) j := by
  unfold sixNodeLowerExceptionalOmittedMass
  simpa only [Nat.add_assoc] using
    orderedCompletionRetraction_succ_eq_normalized_externalReturnedCoreChart
      hlam hblock hnonzero completion hcard (N + n) 1

/-- At zero external mass, the upper physical slice is exactly the core
phase-two returned normal divided by its exact returned root gap. This is
the completion zero-external reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalExternalPhysicalQSlice_zero_eq_returned
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 =
      -factorData.upperReturnedNormal n /
        (sigmaReturn n - rhoReturn n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  unfold sixNodeUpperExceptionalExternalPhysicalQSlice
  exact factorData.externalReturnedMovingUpperPhysicalQJoint_zero_eq_returned
    hord lam n (sigma n)

/-- Reflected zero-external reduction to the lower core returned normal. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalExternalPhysicalQSlice_zero_eq_returned
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 =
      -factorData.lowerReturnedNormal n /
        (sigmaReturn n - rhoReturn n) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  unfold sixNodeLowerExceptionalExternalPhysicalQSlice
  exact factorData.externalReturnedMovingLowerPhysicalQJoint_zero_eq_returned
    hord lam n (rho n)

/-- Exact cross-time identification of the upper external slice.
This is the missing bookkeeping bridge before applying a Taylor theorem:
there is no pseudo-orbit error in this identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalExternalPhysicalQSlice_actual_eq_next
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
    (n : ℕ) :
    sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n
          (sixNodeCompletionExternalMass completion (N + n)) =
      factorData.upperExceptionalPhysicalQ (n + 1) := by
  unfold sixNodeUpperExceptionalExternalPhysicalQSlice
  exact factorData.externalReturnedMovingUpperPhysicalQJoint_eq_next
    hblock hnonzero n (sigma n)

/-- Reflected exact cross-time identification. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalExternalPhysicalQSlice_actual_eq_next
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
    (n : ℕ) :
    sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n
          (sixNodeCompletionExternalMass completion (N + n)) =
      factorData.lowerExceptionalPhysicalQ (n + 1) := by
  unfold sixNodeLowerExceptionalExternalPhysicalQSlice
  exact factorData.externalReturnedMovingLowerPhysicalQJoint_eq_next
    hblock hnonzero n (rho n)

/-- Smoothness of the actual upper external slice at every regular point. -/
theorem contDiffAt_sixNodeUpperExceptionalExternalPhysicalQSlice
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) {Z : iota → ℝ}
    (hregular : SixNodeExternalReturnedMovingRootRegular
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), Z))
    (hgap : sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), Z) ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n) Z := by
  let inclusion : (iota → ℝ) → SixNodeExternalReturnPoint iota :=
    fun E ↦
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), E)
  have hinclusion : ContDiffAt ℝ ⊤ inclusion Z := by fun_prop
  have hphysical : ContDiffAt ℝ ⊤
      (fun E : iota → ℝ ↦
        sixNodeExternalReturnedMovingUpperPhysicalQJoint
          (orderedCompletionSpectrum hlam completion hcard) lam
          ((orderedCompletionRetraction hlam completion hcard (N + n),
            sigma n), E)) Z :=
    (contDiffAt_sixNodeExternalReturnedMovingUpperPhysicalQJoint
      lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hregular hgap).comp Z hinclusion
  unfold sixNodeUpperExceptionalExternalPhysicalQSlice
  exact hphysical

/-- Reflected smoothness of the actual external slice. -/
theorem contDiffAt_sixNodeLowerExceptionalExternalPhysicalQSlice
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) {Z : iota → ℝ}
    (hregular : SixNodeExternalReturnedMovingRootRegular
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), Z))
    (hgap : sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), Z) ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n) Z := by
  let inclusion : (iota → ℝ) → SixNodeExternalReturnPoint iota :=
    fun E ↦
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), E)
  have hinclusion : ContDiffAt ℝ ⊤ inclusion Z := by fun_prop
  have hphysical : ContDiffAt ℝ ⊤
      (fun E : iota → ℝ ↦
        sixNodeExternalReturnedMovingLowerPhysicalQJoint
          (orderedCompletionSpectrum hlam completion hcard) lam
          ((orderedCompletionRetraction hlam completion hcard (N + n),
            rho n), E)) Z :=
    (contDiffAt_sixNodeExternalReturnedMovingLowerPhysicalQJoint
      lam (orderedCompletionSpectrum_strictMono
        hlam completion hcard).injective hregular hgap).comp Z hinclusion
  unfold sixNodeLowerExceptionalExternalPhysicalQSlice
  exact hphysical

/-- Pointwise genuine-chart quadratic Taylor expansion at zero external
mass. Uniformizing these constants over the moving compact cluster is the
only extra step needed to obtain the `A * E²` part of the root-gap identity. -/
theorem exists_sixNodeUpperExceptionalExternalPhysicalQSlice_quadratic_remainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n),
        (0 : iota → ℝ)))
    (hgap : sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n),
        (0 : iota → ℝ)) ≠ 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ Z : iota → ℝ,
      ‖Z‖ < r →
        |sixNodeUpperExceptionalExternalPhysicalQSlice
              hlam completion hcard N factorData n Z -
            sixNodeUpperExceptionalExternalPhysicalQSlice
              hlam completion hcard N factorData n 0 -
            (fderiv ℝ
              (sixNodeUpperExceptionalExternalPhysicalQSlice
                hlam completion hcard N factorData n) 0) Z| ≤
          C * ‖Z‖ ^ 2 := by
  have hsmooth : ContDiffAt ℝ 2
      (sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n) 0 :=
    (contDiffAt_sixNodeUpperExceptionalExternalPhysicalQSlice
      hlam completion hcard N factorData n hregular hgap).of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hsmooth
  refine ⟨C, r, hC, hr, fun Z hZ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hbound Z (by simpa using hZ)

/-- Reflected pointwise genuine-chart quadratic Taylor expansion. -/
theorem exists_sixNodeLowerExceptionalExternalPhysicalQSlice_quadratic_remainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n),
        (0 : iota → ℝ)))
    (hgap : sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n),
        (0 : iota → ℝ)) ≠ 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ Z : iota → ℝ,
      ‖Z‖ < r →
        |sixNodeLowerExceptionalExternalPhysicalQSlice
              hlam completion hcard N factorData n Z -
            sixNodeLowerExceptionalExternalPhysicalQSlice
              hlam completion hcard N factorData n 0 -
            (fderiv ℝ
              (sixNodeLowerExceptionalExternalPhysicalQSlice
                hlam completion hcard N factorData n) 0) Z| ≤
          C * ‖Z‖ ^ 2 := by
  have hsmooth : ContDiffAt ℝ 2
      (sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n) 0 :=
    (contDiffAt_sixNodeLowerExceptionalExternalPhysicalQSlice
      hlam completion hcard N factorData n hregular hgap).of_le (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hsmooth
  refine ⟨C, r, hC, hr, fun Z hZ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hbound Z (by simpa using hZ)

/-! ### Compact uniformization of the moving-base Taylor estimate -/

/-- A single quadratic Taylor constant works for every chord contained in a
compact `C²` locus. This is the finite-cover step in the root-gap identity, separated from
the established pointwise moving-root expansions: compactness makes
the first derivative uniformly Lipschitz, and the segment mean-value bound
then supplies the second factor of the chord length. -/
theorem IsCompact.exists_uniform_quadratic_remainder_of_segment_subset
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ∀ p ∈ K, ContDiffAt ℝ 2 f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : E,
      segment ℝ p q ⊆ K →
        ‖f q - f p - fderiv ℝ f p (q - p)‖ ≤
          C * ‖q - p‖ ^ 2 := by
  have hdf (p : E) (hp : p ∈ K) :
      ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (hf p hp).fderiv_right (m := 1) (by norm_num)
  obtain ⟨C, hC, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt hK hdf
  refine ⟨C, hC, fun p q hpq ↦ ?_⟩
  have hp : p ∈ K := hpq (left_mem_segment ℝ p q)
  have hdiff (z : E) (hz : z ∈ segment ℝ p q) :
      DifferentiableAt ℝ f z :=
    (hf z (hpq hz)).differentiableAt (by norm_num)
  have hbound (z : E) (hz : z ∈ segment ℝ p q) :
      ‖fderiv ℝ f z - fderiv ℝ f p‖ ≤ C * ‖q - p‖ := by
    have hzp := hLip z (hpq hz) p hp
    have hzpNorm : ‖z - p‖ ≤ ‖q - p‖ :=
      norm_sub_le_of_mem_segment hz
    calc
      ‖fderiv ℝ f z - fderiv ℝ f p‖ =
          dist (fderiv ℝ f z) (fderiv ℝ f p) :=
        (dist_eq_norm _ _).symm
      _ ≤ C * dist z p := hzp
      _ = C * ‖z - p‖ := by rw [dist_eq_norm]
      _ ≤ C * ‖q - p‖ := mul_le_mul_of_nonneg_left hzpNorm hC
  have hmvt := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ p q) (f := f) (x := p) (y := q)
    (C := C * ‖q - p‖) (φ := fderiv ℝ f p)
    hdiff hbound (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [pow_two, mul_assoc] using hmvt

/-- The compact Taylor constant applies uniformly along the actual moving
completion bases and their whole finite external-mass insertion segments.
The right side is written with the total outside mass, exactly as required
by the quadratic term in the root-gap identity. -/
theorem ThreeStepCompletionData.exists_eventually_externalMovingJoint_quadratic_remainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (t : ℕ → ℝ) {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b)
    (M : SixNodeExternalReturnPoint iota → ℝ)
    {delta : ℝ} (hdelta : 0 < delta)
    (hsmooth : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N t),
      ContDiffAt ℝ 2 M p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |M ((orderedCompletionRetraction hlam completion hcard (N + n), t n),
            sixNodeCompletionExternalMass completion (N + n)) -
          M ((orderedCompletionRetraction hlam completion hcard (N + n), t n), 0) -
          (fderiv ℝ M
            ((orderedCompletionRetraction hlam completion hcard (N + n), t n), 0))
              (sixNodeExternalJointInclusion
                (sixNodeCompletionExternalMass completion (N + n)))| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N t
  let T := Metric.cthickening delta K
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N t ht
  have hTcompact : IsCompact T := hKcompact.cthickening
  obtain ⟨C, hC, hTaylor⟩ :=
    ProofProject.IsCompact.exists_uniform_quadratic_remainder_of_segment_subset
      hTcompact (fun p hp ↦ hsmooth p hp)
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N t ht hdelta
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbox] with n hn
  let base : SixNodeExternalReturnBase :=
    (orderedCompletionRetraction hlam completion hcard (N + n), t n)
  let E : iota → ℝ :=
    sixNodeCompletionExternalMass completion (N + n)
  let outside : ℝ := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  let p : SixNodeExternalReturnPoint iota := (base, 0)
  let q : SixNodeExternalReturnPoint iota := (base, E)
  have hE (i : iota) : 0 ≤ E i := by
    exact sixNodeCompletionExternalMass_nonneg completion (N + n) i
  have hsumE : ∑ i, E i = outside := by
    simpa [E, outside] using
      sum_sixNodeCompletionExternalMass completion (N + n)
  have houtside : 0 ≤ outside := by
    rw [← hsumE]
    exact Finset.sum_nonneg fun i _ ↦ hE i
  have hEnorm : ‖E‖ ≤ outside := by
    rw [pi_norm_le_iff_of_nonneg houtside]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hE i)]
    calc
      E i ≤ ∑ j, E j :=
        Finset.single_le_sum (fun j _ ↦ hE j) (Finset.mem_univ i)
      _ = outside := hsumE
  have hsegment : segment ℝ p q ⊆ T := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨theta, htheta, rfl⟩ := hz
    have hthetaE (i : iota) : theta • E i ∈ Icc 0 (E i) := by
      change theta * E i ∈ Icc 0 (E i)
      exact ⟨mul_nonneg htheta.1 (hE i), by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right htheta.2 (hE i)⟩
    have hzT := hn (theta • E) hthetaE
    change ((1 - theta) • p + theta • q) ∈ T
    convert hzT using 1 <;>
      simp [p, q, base, E, sub_add_cancel, add_comm] <;> ring
  have hpq : q - p = sixNodeExternalJointInclusion E := by
    ext <;> simp [p, q, sixNodeExternalJointInclusion]
  have hpqNorm : ‖q - p‖ = ‖E‖ := by
    rw [hpq]
    simp [sixNodeExternalJointInclusion]
  have hraw := hTaylor p q hsegment
  have hsq : ‖E‖ ^ 2 ≤ outside ^ 2 := by
    nlinarith [norm_nonneg E]
  have hbound :
      ‖M q - M p - (fderiv ℝ M p) (sixNodeExternalJointInclusion E)‖ ≤
        C * outside ^ 2 := by
    calc
      ‖M q - M p - (fderiv ℝ M p) (sixNodeExternalJointInclusion E)‖ =
          ‖M q - M p - (fderiv ℝ M p) (q - p)‖ := by rw [hpq]
      _ ≤ C * ‖q - p‖ ^ 2 := hraw
      _ = C * ‖E‖ ^ 2 := by rw [hpqNorm]
      _ ≤ C * outside ^ 2 := mul_le_mul_of_nonneg_left hsq hC
  simpa [p, q, base, E, outside, Real.norm_eq_abs] using hbound

/-- Uniform quadratic Taylor term for the moving upper
returned normal. Regularity is required only on one compact completion
cluster tube, uniformly in the time-dependent base point. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExternalMovingNormalJoint_quadratic_remainder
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N sigma),
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n),
              sixNodeCompletionExternalMass completion (N + n)) -
          sixNodeExternalReturnedMovingUpperNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0) -
          (fderiv ℝ
            (sixNodeExternalReturnedMovingUpperNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam)
            ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0))
              (sixNodeExternalJointInclusion
                (sixNodeCompletionExternalMass completion (N + n)))| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  apply completion.exists_eventually_externalMovingJoint_quadratic_remainder
    hlam hblock hnonzero hcard N sigma hsigma
      (sixNodeExternalReturnedMovingUpperNormalJoint
        (orderedCompletionSpectrum hlam completion hcard) lam)
      hdelta
  intro p hp
  exact (contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
    lam (orderedCompletionSpectrum_strictMono
      hlam completion hcard).injective (hregular p hp)).of_le (by norm_num)

/-- Reflected moving-lower counterpart of the preceding compact-uniform
Taylor estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExternalMovingNormalJoint_quadratic_remainder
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N rho),
      SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n), rho n),
              sixNodeCompletionExternalMass completion (N + n)) -
          sixNodeExternalReturnedMovingLowerNormalJoint
            (orderedCompletionSpectrum hlam completion hcard) lam
            ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0) -
          (fderiv ℝ
            (sixNodeExternalReturnedMovingLowerNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam)
            ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0))
              (sixNodeExternalJointInclusion
                (sixNodeCompletionExternalMass completion (N + n)))| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  apply completion.exists_eventually_externalMovingJoint_quadratic_remainder
    hlam hblock hnonzero hcard N rho hrho
      (sixNodeExternalReturnedMovingLowerNormalJoint
        (orderedCompletionSpectrum hlam completion hcard) lam)
      hdelta
  intro p hp
  exact (contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
    lam (orderedCompletionSpectrum_strictMono
      hlam completion hcard).injective (hregular p hp)).of_le (by norm_num)

/-- Dividing a Taylor expansion by a positive, uniformly separated root gap
preserves its quadratic bound with the expected reciprocal gap constant. -/
private theorem exceptional_divided_quadratic_remainder_le
    {x y z gap gapMin C X : ℝ}
    (hC : 0 ≤ C) (hgapMin : 0 < gapMin) (hgap : gapMin ≤ gap)
    (hrem : |x - y - z| ≤ C * X ^ 2) :
    |-x / gap - -y / gap - (-z / gap)| ≤
      (C / gapMin) * X ^ 2 := by
  have hgapPos : 0 < gap := hgapMin.trans_le hgap
  have heq : -x / gap - -y / gap - (-z / gap) =
      -(x - y - z) / gap := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos hgapPos]
  calc
    |x - y - z| / gap ≤ (C * X ^ 2) / gap :=
      div_le_div_of_nonneg_right hrem hgapPos.le
    _ ≤ (C * X ^ 2) / gapMin :=
      div_le_div_of_nonneg_left
        (mul_nonneg hC (sq_nonneg X)) hgapMin hgap
    _ = (C / gapMin) * X ^ 2 := by ring

/-- The compact Taylor estimate after the actual upper physical-`q` root-gap
division. The displayed first variation is the moving-joint
external derivative, so this theorem is already in the raw chart
form and carries no time-dependent Taylor constant. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalExternalPhysicalQSlice_quadratic_remainder_uniform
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N sigma),
      SixNodeExternalReturnedMovingRootRegular
          (orderedCompletionSpectrum hlam completion hcard) lam p ∧
        sixNodeExternalReturnedMovingRootGapJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n
              (sixNodeCompletionExternalMass completion (N + n)) -
          sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          (-(fderiv ℝ
              (sixNodeExternalReturnedMovingUpperSourceJoint
                (orderedCompletionSpectrum hlam completion hcard) lam)
              ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0))
                (sixNodeExternalJointInclusion
                  (sixNodeCompletionExternalMass completion (N + n))))| ≤
        A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  obtain ⟨C, hC, hTaylor⟩ :=
    completion.exists_eventually_externalMovingJoint_quadratic_remainder
      hlam hblock hnonzero hcard N sigma hsigma
        (sixNodeExternalReturnedMovingUpperPhysicalQJoint mu lam)
        hdelta (by
          intro p hp
          exact (contDiffAt_sixNodeExternalReturnedMovingUpperPhysicalQJoint
            lam (orderedCompletionSpectrum_strictMono
              hlam completion hcard).injective
              (hregular p hp).1 (hregular p hp).2).of_le (by norm_num))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTaylor] with n hn
  have hfun :
      sixNodeExternalReturnedMovingUpperPhysicalQJoint mu lam =
        fun p ↦ -sixNodeExternalReturnedMovingUpperSourceJoint mu lam p := rfl
  rw [hfun, fderiv_fun_neg] at hn
  simpa [sixNodeUpperExceptionalExternalPhysicalQSlice,
    sixNodeExternalReturnedMovingUpperPhysicalQJoint, mu] using hn

/-- Reflected physical-`q` compact-uniform Taylor estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalExternalPhysicalQSlice_quadratic_remainder_uniform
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N rho),
      SixNodeExternalReturnedMovingRootRegular
          (orderedCompletionSpectrum hlam completion hcard) lam p ∧
        sixNodeExternalReturnedMovingRootGapJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n
              (sixNodeCompletionExternalMass completion (N + n)) -
          sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam completion hcard N factorData n 0 -
          (-(fderiv ℝ
              (sixNodeExternalReturnedMovingLowerSourceJoint
                (orderedCompletionSpectrum hlam completion hcard) lam)
              ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0))
                (sixNodeExternalJointInclusion
                  (sixNodeCompletionExternalMass completion (N + n))))| ≤
        A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  obtain ⟨C, hC, hTaylor⟩ :=
    completion.exists_eventually_externalMovingJoint_quadratic_remainder
      hlam hblock hnonzero hcard N rho hrho
        (sixNodeExternalReturnedMovingLowerPhysicalQJoint mu lam)
        hdelta (by
          intro p hp
          exact (contDiffAt_sixNodeExternalReturnedMovingLowerPhysicalQJoint
            lam (orderedCompletionSpectrum_strictMono
              hlam completion hcard).injective
              (hregular p hp).1 (hregular p hp).2).of_le (by norm_num))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTaylor] with n hn
  have hfun :
      sixNodeExternalReturnedMovingLowerPhysicalQJoint mu lam =
        fun p ↦ -sixNodeExternalReturnedMovingLowerSourceJoint mu lam p := rfl
  rw [hfun, fderiv_fun_neg] at hn
  simpa [sixNodeLowerExceptionalExternalPhysicalQSlice,
    sixNodeExternalReturnedMovingLowerPhysicalQJoint, mu] using hn

/-! ### Exact signed-source splitting of exceptional-face coefficient -/

/-- A pure external first variation is the sum of its coordinate
variations. This is the linear-algebra bridge from the compact joint Taylor
theorem to the coordinatewise source coefficients in the six-node normal form. -/
theorem continuousLinearMap_apply_sixNodeExternalJointInclusion_eq_sum
    (L : SixNodeExternalReturnPoint iota →L[ℝ] ℝ) (E : iota → ℝ) :
    L (sixNodeExternalJointInclusion E) =
      ∑ i, E i * L (sixNodeExternalJointDirection i) := by
  calc
    L (sixNodeExternalJointInclusion E) =
        L (sixNodeExternalJointInclusion
          (∑ i, E i • Pi.single i 1)) := by
      rw [← pi_eq_sum_univ' E]
    _ = ∑ i, E i * L (sixNodeExternalJointDirection i) := by
      simp [sixNodeExternalJointDirection, map_sum, map_smul, smul_eq_mul]

/-- The actual upper external source coefficient: the coordinate derivative
of the returned normal divided by the returned gap on the same joint chart.
Its contribution to `q⁺-q` carries a minus sign. -/
def sixNodeUpperExceptionalExternalSourceCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (i : iota) : ℝ :=
  (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperSourceJoint
        (orderedCompletionSpectrum hlam completion hcard) lam)
      ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0))
        (sixNodeExternalJointDirection i)

/-- Reflected external source coefficient. -/
def sixNodeLowerExceptionalExternalSourceCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (i : iota) : ℝ :=
  (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerSourceJoint
        (orderedCompletionSpectrum hlam completion hcard) lam)
      ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0))
        (sixNodeExternalJointDirection i)

/-- The upper finite-external Taylor residual after subtracting the
zero-external return and every exact coordinate first variation. -/
def sixNodeUpperExceptionalExternalTaylorRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) : ℝ :=
  factorData.upperExceptionalPhysicalQ (n + 1) -
      sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 +
    ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i *
      sixNodeCompletionExternalMass completion (N + n) i

/-- Reflected external Taylor residual. -/
def sixNodeLowerExceptionalExternalTaylorRemainder
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) : ℝ :=
  factorData.lowerExceptionalPhysicalQ (n + 1) -
      sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 +
    ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i *
      sixNodeCompletionExternalMass completion (N + n) i

/-- The remaining zero-external upper signed source after removing the
displayed `v q² f₂` term. This is the unique intrinsic field not
controlled by the external Taylor theorem. -/
def sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 -
      factorData.upperExceptionalPhysicalQ n -
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      factorData.upperExceptionalPhysicalQ n ^ 2 * f₂ n

/-- Reflected zero-external signed source. -/
def sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalExternalPhysicalQSlice
        hlam completion hcard N factorData n 0 -
      factorData.lowerExceptionalPhysicalQ n -
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      factorData.lowerExceptionalPhysicalQ n ^ 2 * f₂ n

/-- Exact returned/incoming-normal form of the intrinsic upper source. Consequently intrinsic coercivity is now purely a core
ordinary-return estimate; no external-mass Taylor term remains. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalFaceCoefficientIntrinsicSource_eq_returned
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) :
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n =
      -factorData.upperReturnedNormal n /
          (sigmaReturn n - rhoReturn n) +
        factorData.upperIncomingNormal n / (sigma n - rho n) -
        sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n *
          (factorData.upperIncomingNormal n /
            (sigma n - rho n)) ^ 2 * f₂ n := by
  unfold sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
  rw [factorData.upperExceptionalExternalPhysicalQSlice_zero_eq_returned
    hlam completion hcard n]
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
  ring

/-- Reflected returned/incoming-normal form of the intrinsic lower source. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalFaceCoefficientIntrinsicSource_eq_returned
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) :
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n =
      -factorData.lowerReturnedNormal n /
          (sigmaReturn n - rhoReturn n) +
        factorData.lowerIncomingNormal n / (sigma n - rho n) -
        sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n *
          (factorData.lowerIncomingNormal n /
            (sigma n - rho n)) ^ 2 * f₂ n := by
  unfold sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
  rw [factorData.lowerExceptionalExternalPhysicalQSlice_zero_eq_returned
    hlam completion hcard n]
  unfold SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ
  ring

/-- Exact upper splitting: intrinsic signed source, negative exact
external first variation, and the finite-external Taylor residual. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) :
    sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
        hlam completion hcard N factorData f₂ n =
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n -
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i +
        sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n := by
  unfold sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
    sixNodeUpperExceptionalExternalTaylorRemainder
  ring

/-- Reflected exact splitting. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (n : ℕ) :
    sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
        hlam completion hcard N factorData f₂ n =
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n -
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i +
        sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n := by
  unfold sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
    sixNodeLowerExceptionalExternalTaylorRemainder
  ring

/-- The summed upper source coefficient is exactly the full joint external
first variation of the normalized returned source. -/
theorem SixNodePseudoOrbitFactorSequenceData.sum_upperExceptionalExternalSourceCoefficient_mul_eq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (E : iota → ℝ) :
    (∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i) =
      (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperSourceJoint
            (orderedCompletionSpectrum hlam completion hcard) lam)
          ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0))
            (sixNodeExternalJointInclusion E) := by
  let L := fderiv ℝ
    (sixNodeExternalReturnedMovingUpperSourceJoint
      (orderedCompletionSpectrum hlam completion hcard) lam)
    ((orderedCompletionRetraction hlam completion hcard (N + n), sigma n), 0)
  have hlinear :=
    continuousLinearMap_apply_sixNodeExternalJointInclusion_eq_sum L E
  unfold sixNodeUpperExceptionalExternalSourceCoefficient
  change (∑ i, L (sixNodeExternalJointDirection i) * E i) = _
  rw [hlinear]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reflected exact summed first variation. -/
theorem SixNodePseudoOrbitFactorSequenceData.sum_lowerExceptionalExternalSourceCoefficient_mul_eq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (E : iota → ℝ) :
    (∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i * E i) =
      (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerSourceJoint
            (orderedCompletionSpectrum hlam completion hcard) lam)
          ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0))
            (sixNodeExternalJointInclusion E) := by
  let L := fderiv ℝ
    (sixNodeExternalReturnedMovingLowerSourceJoint
      (orderedCompletionSpectrum hlam completion hcard) lam)
    ((orderedCompletionRetraction hlam completion hcard (N + n), rho n), 0)
  have hlinear :=
    continuousLinearMap_apply_sixNodeExternalJointInclusion_eq_sum L E
  unfold sixNodeLowerExceptionalExternalSourceCoefficient
  change (∑ i, L (sixNodeExternalJointDirection i) * E i) = _
  rw [hlinear]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual upper residual has a uniform quadratic outside-mass
bound on the compact regular tail. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalExternalTaylorRemainder_le_outside_sq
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N sigma),
      SixNodeExternalReturnedMovingRootRegular
          (orderedCompletionSpectrum hlam completion hcard) lam p ∧
        sixNodeExternalReturnedMovingRootGapJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  obtain ⟨A, hA, hTaylor⟩ :=
    factorData.exists_eventually_upperExceptionalExternalPhysicalQSlice_quadratic_remainder_uniform
      hlam hblock hnonzero completion hcard hdelta hregular
  refine ⟨A, hA, ?_⟩
  filter_upwards [hTaylor] with n hn
  rw [factorData.upperExceptionalExternalPhysicalQSlice_actual_eq_next
    hlam hblock hnonzero completion hcard n] at hn
  have hsum := factorData.sum_upperExceptionalExternalSourceCoefficient_mul_eq
    hlam completion hcard n
      (sixNodeCompletionExternalMass completion (N + n))
  unfold sixNodeUpperExceptionalExternalTaylorRemainder
  rw [hsum]
  convert hn using 1 <;> ring

/-- Reflected actual quadratic residual bound. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalExternalTaylorRemainder_le_outside_sq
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
    {delta : ℝ} (hdelta : 0 < delta)
    (hregular : ∀ p ∈ Metric.cthickening delta
        (sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N rho),
      SixNodeExternalReturnedMovingRootRegular
          (orderedCompletionSpectrum hlam completion hcard) lam p ∧
        sixNodeExternalReturnedMovingRootGapJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 := by
  obtain ⟨A, hA, hTaylor⟩ :=
    factorData.exists_eventually_lowerExceptionalExternalPhysicalQSlice_quadratic_remainder_uniform
      hlam hblock hnonzero completion hcard hdelta hregular
  refine ⟨A, hA, ?_⟩
  filter_upwards [hTaylor] with n hn
  rw [factorData.lowerExceptionalExternalPhysicalQSlice_actual_eq_next
    hlam hblock hnonzero completion hcard n] at hn
  have hsum := factorData.sum_lowerExceptionalExternalSourceCoefficient_mul_eq
    hlam completion hcard n
      (sixNodeCompletionExternalMass completion (N + n))
  unfold sixNodeLowerExceptionalExternalTaylorRemainder
  rw [hsum]
  convert hn using 1 <;> ring

/-- Scalar assembly of the signed intrinsic source, the negative exact
external first variation, and the Taylor residual. -/
theorem exceptional_faceCoefficient_source_of_intrinsic_and_external_coefficients
    {J : Type*} [Fintype J]
    {intrinsic remainder c0 d a mixed : ℝ}
    {coefficient external : J → ℝ}
    (hexternal : ∀ i, 0 ≤ external i)
    (hintrinsic : intrinsic ≤ -c0 * (d * a ^ 2) + mixed)
    (hcoefficient : ∀ i, c0 ≤ coefficient i) :
    intrinsic - (∑ i, coefficient i * external i) + remainder ≤
      -c0 * (d * a ^ 2 + ∑ i, external i) + mixed + |remainder| := by
  have hsum : c0 * (∑ i, external i) ≤
      ∑ i, coefficient i * external i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hcoefficient i) (hexternal i)
  have hremainder : remainder ≤ |remainder| := le_abs_self remainder
  linarith

/-- Actual upper source inequality reduced to precisely the two
signed zero-external fields: coercivity of the intrinsic return and a lower
bound for each external response coefficient. The residual is the Taylor remainder bounded above. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalFaceCoefficientSource_of_intrinsic_and_externalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ)
    (hintrinsic : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) +
        C * (sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n|))
    (hcoefficient : ∀ n i,
      c0 ≤ sixNodeUpperExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C * (sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n|) +
        |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  rw [factorData.upperExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  have h := exceptional_faceCoefficient_source_of_intrinsic_and_external_coefficients
    (external := sixNodeCompletionExternalMass completion (N + n))
    (coefficient := sixNodeUpperExceptionalExternalSourceCoefficient
      hlam completion hcard N factorData n)
    (intrinsic := sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
      hlam completion hcard N factorData f₂ n)
    (remainder := sixNodeUpperExceptionalExternalTaylorRemainder
      hlam completion hcard N factorData n)
    (d := sixNodeUpperExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) rho n)
    (a := factorData.upperExceptionalPhysicalA n)
    (mixed := C * (sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n *
      sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
      |factorData.upperExceptionalPhysicalA n *
        factorData.upperExceptionalPhysicalQ n|))
    (fun i ↦ sixNodeCompletionExternalMass_nonneg completion (N + n) i)
    (hintrinsic n) (hcoefficient n)
  simpa [sum_sixNodeCompletionExternalMass] using h

/-- Reflected actual source reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalFaceCoefficientSource_of_intrinsic_and_externalCoefficient
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ)
    (hintrinsic : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) +
        C * (sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n|))
    (hcoefficient : ∀ n i,
      c0 ≤ sixNodeLowerExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C * (sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n|) +
        |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  rw [factorData.lowerExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  have h := exceptional_faceCoefficient_source_of_intrinsic_and_external_coefficients
    (external := sixNodeCompletionExternalMass completion (N + n))
    (coefficient := sixNodeLowerExceptionalExternalSourceCoefficient
      hlam completion hcard N factorData n)
    (intrinsic := sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
      hlam completion hcard N factorData f₂ n)
    (remainder := sixNodeLowerExceptionalExternalTaylorRemainder
      hlam completion hcard N factorData n)
    (d := sixNodeLowerExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (a := factorData.lowerExceptionalPhysicalA n)
    (mixed := C * (sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n *
      sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
      |factorData.lowerExceptionalPhysicalA n *
        factorData.lowerExceptionalPhysicalQ n|))
    (fun i ↦ sixNodeCompletionExternalMass_nonneg completion (N + n) i)
    (hintrinsic n) (hcoefficient n)
  simpa [sum_sixNodeCompletionExternalMass] using h

/-! ### correction envelope and the minimal signed-source data -/

/-- The complete upper bracket before Young absorption. Keeping
the mixed `v d_theta |a q|` term here is essential: in it is
produced by the `v ell_a a` part of the omitted-mass increment. -/
def sixNodeUpperExceptionalFactoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      (sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n *
          factorData.upperExceptionalPhysicalA n ^ 2 +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) +
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ^ 2 *
      factorData.upperExceptionalPhysicalQ n ^ 2 +
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
      sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
      |factorData.upperExceptionalPhysicalA n *
        factorData.upperExceptionalPhysicalQ n| +
    (|factorData.upperExceptionalPhysicalA n| +
        |factorData.upperExceptionalPhysicalQ n| +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) *
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n

/-- Reflected complete bracket. -/
def sixNodeLowerExceptionalFactoredProductEnvelope
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      (sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n *
          factorData.lowerExceptionalPhysicalA n ^ 2 +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) +
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ^ 2 *
      factorData.lowerExceptionalPhysicalQ n ^ 2 +
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
      sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
      |factorData.lowerExceptionalPhysicalA n *
        factorData.lowerExceptionalPhysicalQ n| +
    (|factorData.lowerExceptionalPhysicalA n| +
        |factorData.lowerExceptionalPhysicalQ n| +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) *
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n

/-- A coefficient obtained by evaluating a continuous local Taylor
coefficient along a convergent chart is eventually bounded. This is the
compactness step used for the analytic coefficient `f₂` in the exceptional-face coefficient. -/
theorem exists_nonnegative_eventual_abs_bound_of_tendsto
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (nhds u₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |u n| ≤ B := by
  refine ⟨|u₀| + 1, by positivity, ?_⟩
  have habs : Tendsto (fun n ↦ |u n|) atTop (nhds |u₀|) :=
    by simpa [Function.comp_def] using (continuous_abs.tendsto u₀).comp hu
  have hlt : ∀ᶠ n in atTop, |u n| < |u₀| + 1 :=
    (tendsto_order.1 habs).2 _ (by linarith)
  exact hlt.mono fun _ hn ↦ hn.le

theorem eventually_abs_le_one_of_tendsto_zero
    {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    ∀ᶠ n in atTop, |u n| ≤ 1 := by
  have habs : Tendsto (fun n ↦ |u n|) atTop (nhds 0) := by
    simpa using hu.abs
  exact (habs.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ hn ↦ hn.le

/-- The four factors needed in adapted quotient are subterms of the
source's bracket. This scalar statement is shared by the upper
face and its order reflection. -/
theorem exceptional_productEnvelope_factored_envelope_component_bounds
    {v d a q E : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) (hE : 0 ≤ E) :
    let T := d * a ^ 2 + v * q ^ 2 + E
    let F := v * (d * a ^ 2 + E) + v ^ 2 * q ^ 2 +
      v * d * |a * q| + (|a| + |q| + E) * T
    0 ≤ T ∧ 0 ≤ F ∧
      v * T ≤ F ∧
      v * d * |a * q| ≤ F ∧
      v ^ 2 * q ^ 2 ≤ F ∧
      |q| * T ≤ F ∧
      (|a| + |q| + E) * T ≤ F := by
  dsimp only
  have hda : 0 ≤ d * a ^ 2 := mul_nonneg hd (sq_nonneg a)
  have hvq : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg q)
  have hT : 0 ≤ d * a ^ 2 + v * q ^ 2 + E := by positivity
  have hfirst : 0 ≤ v * (d * a ^ 2 + E) := by positivity
  have hv2q2 : 0 ≤ v ^ 2 * q ^ 2 := by positivity
  have hmixed : 0 ≤ v * d * |a * q| := by positivity
  have hchart : 0 ≤
      (|a| + |q| + E) * (d * a ^ 2 + v * q ^ 2 + E) := by positivity
  have hF : 0 ≤
      v * (d * a ^ 2 + E) + v ^ 2 * q ^ 2 + v * d * |a * q| +
        (|a| + |q| + E) * (d * a ^ 2 + v * q ^ 2 + E) := by
    positivity
  refine ⟨hT, hF, ?_, ?_, ?_, ?_, ?_⟩
  · have hvT : v * (d * a ^ 2 + v * q ^ 2 + E) =
        v * (d * a ^ 2 + E) + v ^ 2 * q ^ 2 := by ring
    rw [hvT]
    linarith
  · linarith
  · linarith
  · have hqchart : |q| ≤ |a| + |q| + E := by
      linarith [abs_nonneg a]
    have := mul_le_mul_of_nonneg_right hqchart hT
    linarith
  · linarith

/-- Fixed-`kappa` product reduction. The three
input bounds are the remainder, transverse increment,
and omitted-mass increment estimates. The four displayed inequalities
are precisely the corresponding components of the factored bracket. -/
theorem exceptional_adaptedQuotient_fixed_product_le_of_factored_source_bounds
    {v d a q T S F vRemainder dq dv Cr Cq Cv : ℝ}
    (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hCr : 0 ≤ Cr) (hCq : 0 ≤ Cq) (hCv : 0 ≤ Cv)
    (hvRemainder : |vRemainder| ≤ Cr * (v * d * |a| + T))
    (hdq : |dq| ≤ Cq * T)
    (hdv : |dv| ≤ Cv * S)
    (hmixed : v * d * |a * q| ≤ F)
    (hvT : v * T ≤ F)
    (hqT : |q| * T ≤ F)
    (hchartT : S * T ≤ F) :
    |vRemainder| * |q| + |v| * |dq| + |dv| * |dq| ≤
      (2 * Cr + Cq + Cv * Cq) * F := by
  have hq : 0 ≤ |q| := abs_nonneg q
  have hCrTerm : 0 ≤ Cr * (v * d * |a| + T) :=
    le_trans (abs_nonneg vRemainder) hvRemainder
  have hfixedRemainder : |vRemainder| * |q| ≤ 2 * Cr * F := by
    calc
      |vRemainder| * |q| ≤
          (Cr * (v * d * |a| + T)) * |q| :=
        mul_le_mul_of_nonneg_right hvRemainder hq
      _ = Cr * (v * d * |a * q| + |q| * T) := by
        rw [abs_mul]
        ring
      _ ≤ Cr * (F + F) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hmixed hqT) hCr
      _ = 2 * Cr * F := by ring
  have hdq_nonnegative : 0 ≤ Cq * T :=
    le_trans (abs_nonneg dq) hdq
  have hdv_nonnegative : 0 ≤ Cv * S :=
    le_trans (abs_nonneg dv) hdv
  have hvdq : |v| * |dq| ≤ Cq * F := by
    rw [abs_of_nonneg hv]
    calc
      v * |dq| ≤ v * (Cq * T) :=
        mul_le_mul_of_nonneg_left hdq hv
      _ = Cq * (v * T) := by ring
      _ ≤ Cq * F := mul_le_mul_of_nonneg_left hvT hCq
  have hdvdq : |dv| * |dq| ≤ Cv * Cq * F := by
    calc
      |dv| * |dq| ≤
          (Cv * S) * (Cq * T) :=
        mul_le_mul hdv hdq (abs_nonneg dq) hdv_nonnegative
      _ = (Cv * Cq) * (S * T) := by ring
      _ ≤ (Cv * Cq) * F :=
        mul_le_mul_of_nonneg_left hchartT (mul_nonneg hCv hCq)
  linarith

/-- Scalar reduction for the change-of-`kappa` product. The
right side consists only of the four monomial groups already present in
the bracket. -/
theorem exceptional_adaptedQuotient_change_product_core_le
    {v d A Q T F D Tmax : ℝ}
    (hv : 0 ≤ v) (hv_one : v ≤ 1)
    (hA : 0 ≤ A) (hA_one : A ≤ 1)
    (hQ : 0 ≤ Q) (hQ_one : Q ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D)
    (hT : 0 ≤ T) (hTTmax : T ≤ Tmax)
    (hmixed : v * d * A * Q ≤ F)
    (hv2q2 : v ^ 2 * Q ^ 2 ≤ F)
    (hqT : Q * T ≤ F)
    (hvT : v * T ≤ F) :
    v * (Q + T) * (d * A + v * Q + T) ≤
      (D + Tmax + 4) * F := by
  have hD : 0 ≤ D := hd.trans hdD
  have hTmax : 0 ≤ Tmax := hT.trans hTTmax
  have hvdAQT : v * d * A * Q ≤ F := hmixed
  have hv2Q2 : v ^ 2 * Q ^ 2 ≤ F := hv2q2
  have hvQT : v * Q * T ≤ F := by
    calc
      v * Q * T ≤ 1 * Q * T := by
        gcongr
      _ = Q * T := by ring
      _ ≤ F := hqT
  have hvTdA : v * T * (d * A) ≤ D * F := by
    have hdA : d * A ≤ D := by nlinarith
    calc
      v * T * (d * A) ≤ (v * T) * D := by
        exact mul_le_mul_of_nonneg_left hdA (mul_nonneg hv hT)
      _ ≤ F * D := mul_le_mul_of_nonneg_right hvT hD
      _ = D * F := by ring
  have hv2TQ : v ^ 2 * T * Q ≤ F := by
    have hv2_le_one : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    calc
      v ^ 2 * T * Q ≤ 1 * T * Q := by
        gcongr
      _ = Q * T := by ring
      _ ≤ F := hqT
  have hvT2 : v * T ^ 2 ≤ Tmax * F := by
    calc
      v * T ^ 2 = (v * T) * T := by ring
      _ ≤ F * Tmax := by
        exact mul_le_mul hvT hTTmax hT (le_trans (mul_nonneg hv hT) hvT)
      _ = Tmax * F := by ring
  calc
    v * (Q + T) * (d * A + v * Q + T) =
        (v * d * A * Q) + (v ^ 2 * Q ^ 2) + (v * Q * T) +
          (v * T * (d * A)) + (v ^ 2 * T * Q) + (v * T ^ 2) := by ring
    _ ≤ F + F + F + D * F + F + Tmax * F := by
      gcongr
    _ = (D + Tmax + 4) * F := by ring

/-- Estimates imply the full change-of-`kappa` product
bound once the common factored bracket controls its six monomial groups. -/
theorem exceptional_adaptedQuotient_kappa_change_product_le_of_factored_source_bounds
    {v d a q T F dk vPlus qPlus D Tmax Ck CvPlus CqPlus : ℝ}
    (hv : 0 ≤ v) (hv_one : v ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D)
    (hT : 0 ≤ T) (hTTmax : T ≤ Tmax)
    (ha_one : |a| ≤ 1) (hq_one : |q| ≤ 1)
    (hCk : 0 ≤ Ck) (hCvPlus : 0 ≤ CvPlus)
    (hCqPlus : 0 ≤ CqPlus)
    (hdk : |dk| ≤ Ck * (d * |a| + v * |q| + T))
    (hvPlus : |vPlus| ≤ CvPlus * v)
    (hqPlus : |qPlus| ≤ CqPlus * (|q| + T))
    (hmixed : v * d * |a * q| ≤ F)
    (hv2q2 : v ^ 2 * q ^ 2 ≤ F)
    (hqT : |q| * T ≤ F)
    (hvT : v * T ≤ F) :
    |dk| * |vPlus| * |qPlus| ≤
      (Ck * CvPlus * CqPlus * (D + Tmax + 4)) * F := by
  have hA : 0 ≤ |a| := abs_nonneg a
  have hQ : 0 ≤ |q| := abs_nonneg q
  have hcore := exceptional_adaptedQuotient_change_product_core_le
    hv hv_one hA ha_one hQ hq_one hd hdD hT hTTmax
    (by simpa only [abs_mul, mul_assoc] using hmixed)
    (by simpa [sq_abs] using hv2q2) hqT hvT
  have hkEnvelope : 0 ≤ Ck * (d * |a| + v * |q| + T) :=
    le_trans (abs_nonneg dk) hdk
  have hvEnvelope : 0 ≤ CvPlus * v :=
    le_trans (abs_nonneg vPlus) hvPlus
  calc
    |dk| * |vPlus| * |qPlus| ≤
        (Ck * (d * |a| + v * |q| + T)) *
          (CvPlus * v) * (CqPlus * (|q| + T)) := by
      gcongr
    _ = (Ck * CvPlus * CqPlus) *
        (v * (|q| + T) * (d * |a| + v * |q| + T)) := by ring
    _ ≤ (Ck * CvPlus * CqPlus) * ((D + Tmax + 4) * F) := by
      exact mul_le_mul_of_nonneg_left hcore
        (mul_nonneg (mul_nonneg hCk hCvPlus) hCqPlus)
    _ = (Ck * CvPlus * CqPlus * (D + Tmax + 4)) * F := by ring

/-- Concrete upper-face fixed-`kappa` product bound from the increment estimates. The bracket estimates follow from its definition. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_upperExceptionalAdaptedQuotient_fixedProduct_of_sourceBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) {Cr Cq Cv : ℝ}
    (hCr : 0 ≤ Cr) (hCq : 0 ≤ Cq) (hCv : 0 ≤ Cv)
    (hvRemainder : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| ≤
        Cr * (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hqIncrement : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ (n + 1) -
          factorData.upperExceptionalPhysicalQ n| ≤
        Cq * sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hvIncrement : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * (|factorData.upperExceptionalPhysicalA n| +
          |factorData.upperExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))))) :
    ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
      (2 * Cr + Cq + Cv * Cq) *
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
  filter_upwards [hvRemainder, hqIncrement, hvIncrement] with n hvr hq hvinc
  have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n)
    (d := sixNodeUpperExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) rho n)
    (a := factorData.upperExceptionalPhysicalA n)
    (q := factorData.upperExceptionalPhysicalQ n)
    (E := weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) hv hd hE
  have hc' :
      0 ≤ sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n ∧
      0 ≤ sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n| ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ^ 2 *
          factorData.upperExceptionalPhysicalQ n ^ 2 ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      |factorData.upperExceptionalPhysicalQ n| *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      (|factorData.upperExceptionalPhysicalA n| +
          |factorData.upperExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [sixNodeUpperExceptionalTailEnergy,
      sixNodeUpperExceptionalFactoredProductEnvelope] using hc
  exact exceptional_adaptedQuotient_fixed_product_le_of_factored_source_bounds
    hv hc'.1 hCr hCq hCv hvr hq hvinc hc'.2.2.2.1
      hc'.2.2.1 hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2

/-- Reflected concrete fixed-`kappa` product bound. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_lowerExceptionalAdaptedQuotient_fixedProduct_of_sourceBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell : ℕ → ℝ) {Cr Cq Cv : ℝ}
    (hCr : 0 ≤ Cr) (hCq : 0 ≤ Cq) (hCv : 0 ≤ Cv)
    (hvRemainder : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| ≤
        Cr * (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hqIncrement : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ (n + 1) -
          factorData.lowerExceptionalPhysicalQ n| ≤
        Cq * sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n)
    (hvIncrement : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| ≤
        Cv * (|factorData.lowerExceptionalPhysicalA n| +
          |factorData.lowerExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))))) :
    ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
      (2 * Cr + Cq + Cv * Cq) *
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
  filter_upwards [hvRemainder, hqIncrement, hvIncrement] with n hvr hq hvinc
  have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n)
    (d := sixNodeLowerExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (a := factorData.lowerExceptionalPhysicalA n)
    (q := factorData.lowerExceptionalPhysicalQ n)
    (E := weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) hv hd hE
  have hc' :
      0 ≤ sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n ∧
      0 ≤ sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n| ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ^ 2 *
          factorData.lowerExceptionalPhysicalQ n ^ 2 ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      |factorData.lowerExceptionalPhysicalQ n| *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      (|factorData.lowerExceptionalPhysicalA n| +
          |factorData.lowerExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [sixNodeLowerExceptionalTailEnergy,
      sixNodeLowerExceptionalFactoredProductEnvelope] using hc
  exact exceptional_adaptedQuotient_fixed_product_le_of_factored_source_bounds
    hv hc'.1 hCr hCq hCv hvr hq hvinc hc'.2.2.2.1
      hc'.2.2.1 hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2

/-- Concrete upper change-product reduction. The small-chart
hypotheses are separated from the three source bounds so that the
former can be discharged uniformly from completion convergence. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_upperExceptionalAdaptedQuotient_kappaChangeProduct_of_sourceBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ) {D Ck CvPlus CqPlus : ℝ}
    (hCk : 0 ≤ Ck) (hCvPlus : 0 ≤ CvPlus)
    (hCqPlus : 0 ≤ CqPlus)
    (hdBound : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n ≤ D)
    (hvSmall : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ≤ 1)
    (haSmall : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalA n| ≤ 1)
    (hqSmall : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ n| ≤ 1)
    (hTailSmall : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hvNext : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N (n + 1)| ≤
          CvPlus * sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)
    (hqNext : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        CqPlus * (|factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        (Ck * CvPlus * CqPlus * (D + 5)) *
          sixNodeUpperExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  filter_upwards [hdBound, hvSmall, haSmall, hqSmall, hTailSmall,
    hkappaIncrement, hvNext, hqNext] with n hdD hvone haone hqone hTone
      hdk hvnext hqnext
  have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n)
    (d := sixNodeUpperExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) rho n)
    (a := factorData.upperExceptionalPhysicalA n)
    (q := factorData.upperExceptionalPhysicalQ n)
    (E := weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) hv hd hE
  have hc' :
      0 ≤ sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n ∧
      0 ≤ sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n| ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ^ 2 *
          factorData.upperExceptionalPhysicalQ n ^ 2 ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      |factorData.upperExceptionalPhysicalQ n| *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      (|factorData.upperExceptionalPhysicalA n| +
          |factorData.upperExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [sixNodeUpperExceptionalTailEnergy,
      sixNodeUpperExceptionalFactoredProductEnvelope] using hc
  have hbound := exceptional_adaptedQuotient_kappa_change_product_le_of_factored_source_bounds
    hv hvone hd hdD hc'.1 hTone haone hqone hCk hCvPlus hCqPlus
      hdk hvnext hqnext hc'.2.2.2.1 hc'.2.2.2.2.1
      hc'.2.2.2.2.2.1 hc'.2.2.1
  convert hbound using 1 <;> ring

/-- Reflected concrete change-product reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_lowerExceptionalAdaptedQuotient_kappaChangeProduct_of_sourceBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ) {D Ck CvPlus CqPlus : ℝ}
    (hCk : 0 ≤ Ck) (hCvPlus : 0 ≤ CvPlus)
    (hCqPlus : 0 ≤ CqPlus)
    (hdBound : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n ≤ D)
    (hvSmall : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ≤ 1)
    (haSmall : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalA n| ≤ 1)
    (hqSmall : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ n| ≤ 1)
    (hTailSmall : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hvNext : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N (n + 1)| ≤
          CvPlus * sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)
    (hqNext : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        CqPlus * (|factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        (Ck * CvPlus * CqPlus * (D + 5)) *
          sixNodeLowerExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  filter_upwards [hdBound, hvSmall, haSmall, hqSmall, hTailSmall,
    hkappaIncrement, hvNext, hqNext] with n hdD hvone haone hqone hTone
      hdk hvnext hqnext
  have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hc := exceptional_productEnvelope_factored_envelope_component_bounds
    (v := sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n)
    (d := sixNodeLowerExceptionalPivotDissipation
      (orderedCompletionSpectrum hlam completion hcard) sigma n)
    (a := factorData.lowerExceptionalPhysicalA n)
    (q := factorData.lowerExceptionalPhysicalQ n)
    (E := weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))) hv hd hE
  have hc' :
      0 ≤ sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n ∧
      0 ≤ sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n| ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ^ 2 *
          factorData.lowerExceptionalPhysicalQ n ^ 2 ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      |factorData.lowerExceptionalPhysicalQ n| *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n ∧
      (|factorData.lowerExceptionalPhysicalA n| +
          |factorData.lowerExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n ≤
        sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [sixNodeLowerExceptionalTailEnergy,
      sixNodeLowerExceptionalFactoredProductEnvelope] using hc
  have hbound := exceptional_adaptedQuotient_kappa_change_product_le_of_factored_source_bounds
    hv hvone hd hdD hc'.1 hTone haone hqone hCk hCvPlus hCqPlus
      hdk hvnext hqnext hc'.2.2.2.1 hc'.2.2.2.2.1
      hc'.2.2.2.2.2.1 hc'.2.2.1
  convert hbound using 1 <;> ring

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalPivotDissipation_le_fixedGap_sq
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeUpperExceptionalPivotDissipation lam rho n ≤
      (lam 2 - lam 1) ^ 2 := by
  have hx0 : 0 ≤ rho n - lam 1 :=
    sub_nonneg.mpr (factorData.root0 n).2.1.1.le
  have hy0 : 0 ≤ lam 2 - rho n :=
    sub_nonneg.mpr (factorData.root0 n).2.1.2.le
  have hgap0 : 0 ≤ lam 2 - lam 1 := by
    linarith
  have hx : rho n - lam 1 ≤ lam 2 - lam 1 := by linarith
  have hy : lam 2 - rho n ≤ lam 2 - lam 1 := by linarith
  unfold sixNodeUpperExceptionalPivotDissipation
  calc
    (rho n - lam 1) * (lam 2 - rho n) ≤
        (lam 2 - lam 1) * (lam 2 - rho n) :=
      mul_le_mul_of_nonneg_right hx hy0
    _ ≤ (lam 2 - lam 1) * (lam 2 - lam 1) :=
      mul_le_mul_of_nonneg_left hy hgap0
    _ = (lam 2 - lam 1) ^ 2 := by ring

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPivotDissipation_le_fixedGap_sq
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeLowerExceptionalPivotDissipation lam sigma n ≤
      (lam 4 - lam 3) ^ 2 := by
  have hx0 : 0 ≤ sigma n - lam 3 :=
    sub_nonneg.mpr (factorData.root0 n).2.2.1.le
  have hy0 : 0 ≤ lam 4 - sigma n :=
    sub_nonneg.mpr (factorData.root0 n).2.2.2.le
  have hgap0 : 0 ≤ lam 4 - lam 3 := by
    linarith
  have hx : sigma n - lam 3 ≤ lam 4 - lam 3 := by linarith
  have hy : lam 4 - sigma n ≤ lam 4 - lam 3 := by linarith
  unfold sixNodeLowerExceptionalPivotDissipation
  calc
    (sigma n - lam 3) * (lam 4 - sigma n) ≤
        (lam 4 - lam 3) * (lam 4 - sigma n) :=
      mul_le_mul_of_nonneg_right hx hy0
    _ ≤ (lam 4 - lam 3) * (lam 4 - lam 3) :=
      mul_le_mul_of_nonneg_left hy hgap0
    _ = (lam 4 - lam 3) ^ 2 := by ring

/-- Completion convergence discharges every small-chart premise in the
upper reduction. Only the three local Taylor estimates
remain as inputs. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_upperExceptionalAdaptedQuotient_kappaChangeProduct_of_actualSourceBounds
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (kappa : ℕ → ℝ) {Ck CvPlus CqPlus : ℝ}
    (hCk : 0 ≤ Ck) (hCvPlus : 0 ≤ CvPlus)
    (hCqPlus : 0 ≤ CqPlus)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n| +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hvNext : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N (n + 1)| ≤
          CvPlus * sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)
    (hqNext : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        CqPlus * (|factorData.upperExceptionalPhysicalQ n| +
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        (Ck * CvPlus * CqPlus *
          ((orderedCompletionSpectrum hlam completion hcard 2 -
              orderedCompletionSpectrum hlam completion hcard 1) ^ 2 + 5)) *
          sixNodeUpperExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  have hv0 := factorData.upperExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hsigma
  have ha0 : Tendsto factorData.upperExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.lowerIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using (factorData.lowerIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hT0 : Tendsto (sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData) atTop (nhds 0) :=
    (factorData.upperExceptionalTailEnergy_summable
      hlam hblock completion hcard hsigma).tendsto_atTop_zero
  have hvSmall : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hv0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  have haSmall := eventually_abs_le_one_of_tendsto_zero ha0
  have hqSmall := eventually_abs_le_one_of_tendsto_zero hq0
  have hTSmall : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hT0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  exact factorData.eventually_upperExceptionalAdaptedQuotient_kappaChangeProduct_of_sourceBounds
    hlam completion hcard kappa hCk hCvPlus hCqPlus
      (Filter.Eventually.of_forall fun n ↦
        factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n)
      hvSmall haSmall hqSmall hTSmall hkappaIncrement hvNext hqNext

/-- Reflected actual reduction. -/
theorem SixNodePseudoOrbitFactorSequenceData.eventually_lowerExceptionalAdaptedQuotient_kappaChangeProduct_of_actualSourceBounds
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (kappa : ℕ → ℝ) {Ck CvPlus CqPlus : ℝ}
    (hCk : 0 ≤ Ck) (hCvPlus : 0 ≤ CvPlus)
    (hCqPlus : 0 ≤ CqPlus)
    (hkappaIncrement : ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| ≤
        Ck * (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n| +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            |factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n))
    (hvNext : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N (n + 1)| ≤
          CvPlus * sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)
    (hqNext : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        CqPlus * (|factorData.lowerExceptionalPhysicalQ n| +
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n)) :
    ∀ᶠ n in atTop,
      |kappa (n + 1) - kappa n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        (Ck * CvPlus * CqPlus *
          ((orderedCompletionSpectrum hlam completion hcard 4 -
              orderedCompletionSpectrum hlam completion hcard 3) ^ 2 + 5)) *
          sixNodeLowerExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  have hv0 := factorData.lowerExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hrho
  have ha0 : Tendsto factorData.lowerExceptionalPhysicalA atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.upperIncomingNormal n)
      atTop (nhds 0)
    simpa only [neg_zero] using (factorData.upperIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hT0 : Tendsto (sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData) atTop (nhds 0) :=
    (factorData.lowerExceptionalTailEnergy_summable
      hlam hblock completion hcard hrho).tendsto_atTop_zero
  have hvSmall : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hv0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  have haSmall := eventually_abs_le_one_of_tendsto_zero ha0
  have hqSmall := eventually_abs_le_one_of_tendsto_zero hq0
  have hTSmall : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hT0).mono
      fun n hn ↦ (le_abs_self _).trans hn
  exact factorData.eventually_lowerExceptionalAdaptedQuotient_kappaChangeProduct_of_sourceBounds
    hlam completion hcard kappa hCk hCvPlus hCqPlus
      (Filter.Eventually.of_forall fun n ↦
        factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n)
      hvSmall haSmall hqSmall hTSmall hkappaIncrement hvNext hqNext

/-- Pure scalar assembly. The two hypotheses are exactly the
fixed-`kappa` product group and the change-of-`kappa` group in the product estimate;
all Taylor/chart work can therefore be performed independently of the
adapted-product algebra. -/
theorem exceptional_adaptedQuotient_correctionEnvelope_le_of_component_bounds
    {kappa vRemainder q v dq dv dk vPlus qPlus F K Bfixed Bchange : ℝ}
    (hK : 0 ≤ K) (hBfixed : 0 ≤ Bfixed) (hBchange : 0 ≤ Bchange)
    (hF : 0 ≤ F) (hkappa : |kappa| ≤ K)
    (hfixed : |vRemainder| * |q| + |v| * |dq| + |dv| * |dq| ≤
      Bfixed * F)
    (hchange : |dk| * |vPlus| * |qPlus| ≤ Bchange * F) :
    |kappa| *
          (|vRemainder| * |q| + |v| * |dq| + |dv| * |dq|) +
        |dk| * |vPlus| * |qPlus| ≤
      (K * Bfixed + Bchange) * F := by
  have hinside : 0 ≤
      |vRemainder| * |q| + |v| * |dq| + |dv| * |dq| := by positivity
  calc
    |kappa| *
          (|vRemainder| * |q| + |v| * |dq| + |dv| * |dq|) +
        |dk| * |vPlus| * |qPlus| ≤
        K * (Bfixed * F) + Bchange * F := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_right hkappa hinside).trans
          (mul_le_mul_of_nonneg_left hfixed hK)) hchange
    _ = (K * Bfixed + Bchange) * F := by ring

/-- The upper correction is reduced to its two component
bounds, with no asymptotic or sign information hidden in the wrapper. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell kappa : ℕ → ℝ) (K Bfixed Bchange : ℝ)
    (hK : 0 ≤ K) (hBfixed : 0 ≤ Bfixed) (hBchange : 0 ≤ Bchange)
    (hkappa : ∀ n, |kappa n| ≤ K)
    (hfixed : ∀ n,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        Bfixed * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ n,
      |kappa (n + 1) - kappa n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        Bchange * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        (K * Bfixed + Bchange) *
          sixNodeUpperExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  intro n
  apply exceptional_adaptedQuotient_correctionEnvelope_le_of_component_bounds
    hK hBfixed hBchange
  · unfold sixNodeUpperExceptionalFactoredProductEnvelope
      sixNodeUpperExceptionalTailEnergy
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      unfold sixNodeUpperExceptionalOmittedMass
        orderedCompletionRetraction
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  · exact hkappa n
  · exact hfixed n
  · exact hchange n

/-- Reflected component assembly. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell kappa : ℕ → ℝ) (K Bfixed Bchange : ℝ)
    (hK : 0 ≤ K) (hBfixed : 0 ≤ Bfixed) (hBchange : 0 ≤ Bchange)
    (hkappa : ∀ n, |kappa n| ≤ K)
    (hfixed : ∀ n,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        Bfixed * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ n,
      |kappa (n + 1) - kappa n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        Bchange * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        (K * Bfixed + Bchange) *
          sixNodeLowerExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n := by
  intro n
  apply exceptional_adaptedQuotient_correctionEnvelope_le_of_component_bounds
    hK hBfixed hBchange
  · unfold sixNodeLowerExceptionalFactoredProductEnvelope
      sixNodeLowerExceptionalTailEnergy
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      unfold sixNodeLowerExceptionalOmittedMass
        orderedCompletionRetraction
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  · exact hkappa n
  · exact hfixed n
  · exact hchange n

/-- The two signed upper fields left by the exceptional-face coefficient: intrinsic
zero-external coercivity and coercivity of the *total* external first
variation. The aggregate formulation is the narrow one needed by the
completion and, unlike coordinatewise positivity, allows stable modes to
be absorbed against the neutral mass. -/
structure SixNodeUpperExceptionalFaceCoefficientSignedSourceData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ) : Prop where
  intrinsic_coercive : ∀ n,
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) +
        C * (sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n|)
  external_coercive : ∀ n,
    c0 * weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) ≤
      ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i *
        sixNodeCompletionExternalMass completion (N + n) i

/-- Reflected two-field package. -/
structure SixNodeLowerExceptionalFaceCoefficientSignedSourceData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ) : Prop where
  intrinsic_coercive : ∀ n,
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) +
        C * (sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n|)
  external_coercive : ∀ n,
    c0 * weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) ≤
      ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i *
        sixNodeCompletionExternalMass completion (N + n) i

/-- Aggregate scalar form of the exact split. -/
theorem exceptional_faceCoefficient_source_of_intrinsic_and_external_sum
    {intrinsic externalSum remainder c0 d a E mixed : ℝ}
    (hintrinsic : intrinsic ≤ -c0 * (d * a ^ 2) + mixed)
    (hexternal : c0 * E ≤ externalSum) :
    intrinsic - externalSum + remainder ≤
      -c0 * (d * a ^ 2 + E) + mixed + |remainder| := by
  have hremainder : remainder ≤ |remainder| := le_abs_self remainder
  linarith

/-- The upper two-field package is exactly sufficient for the full signed
source inequality with the external Taylor residual. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalFaceCoefficientSource_of_signedSourceData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ)
    (data : SixNodeUpperExceptionalFaceCoefficientSignedSourceData
      hlam completion hcard N factorData f₂ c0 C) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C * (sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
          |factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n|) +
        |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  rw [factorData.upperExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  exact exceptional_faceCoefficient_source_of_intrinsic_and_external_sum
    (data.intrinsic_coercive n) (data.external_coercive n)

/-- Reflected source assembly from the two-field package. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalFaceCoefficientSource_of_signedSourceData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ : ℕ → ℝ) (c0 C : ℝ)
    (data : SixNodeLowerExceptionalFaceCoefficientSignedSourceData
      hlam completion hcard N factorData f₂ c0 C) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
          (sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C * (sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n *
          sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
          |factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n|) +
        |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  rw [factorData.lowerExceptionalFaceCoefficientQIncrementRemainder_eq_intrinsic_sub_external_add
    hlam completion hcard f₂ n]
  exact exceptional_faceCoefficient_source_of_intrinsic_and_external_sum
    (data.intrinsic_coercive n) (data.external_coercive n)

/-- Scalar combination and correction when
both are measured in the full bracket. -/
theorem exceptional_literal_productEnvelope_of_signed_source_and_factored_correction
    {qRemainder correction c0 sourceCoeff correctionCoeff sourceDissipation
      mixed F remainder : ℝ}
    (hsourceCoeff : 0 ≤ sourceCoeff) (hmixedF : mixed ≤ F)
    (hsource : qRemainder ≤
      -c0 * sourceDissipation + sourceCoeff * mixed + |remainder|)
    (hcorrection : correction ≤ correctionCoeff * F) :
    qRemainder + correction ≤
      -c0 * sourceDissipation +
        (sourceCoeff + correctionCoeff) * F + |remainder| := by
  have hsource' : qRemainder ≤
      -c0 * sourceDissipation + sourceCoeff * F + |remainder| :=
    hsource.trans (by gcongr)
  calc
    qRemainder + correction ≤
        (-c0 * sourceDissipation + sourceCoeff * F + |remainder|) +
          correctionCoeff * F := add_le_add hsource' hcorrection
    _ = -c0 * sourceDissipation +
        (sourceCoeff + correctionCoeff) * F + |remainder| := by ring

/-- Upper product estimate at the narrow completion interface: the two
signed fields plus the assembled correction estimate. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 sourceCoeff correctionCoeff : ℝ)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (sourceData : SixNodeUpperExceptionalFaceCoefficientSignedSourceData
      hlam completion hcard N factorData f₂ c0 sourceCoeff)
    (hcorrection : ∀ n,
      sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        correctionCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        (sourceCoeff + correctionCoeff) *
          sixNodeUpperExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n +
        |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  have hsource := factorData.upperExceptionalFaceCoefficientSource_of_signedSourceData
    hlam completion hcard f₂ c0 sourceCoeff sourceData n
  apply exceptional_literal_productEnvelope_of_signed_source_and_factored_correction
    hsourceCoeff _ hsource (hcorrection n)
  unfold sixNodeUpperExceptionalFactoredProductEnvelope
    sixNodeUpperExceptionalTailEnergy
  have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n := by
    unfold sixNodeUpperExceptionalOmittedMass orderedCompletionRetraction
    apply faceRetraction_nonneg
    · exact fun i ↦ sq_nonneg _
    · unfold faceMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfirst : 0 ≤
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        (sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by positivity
  have hsecond : 0 ≤
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n ^ 2 *
        factorData.upperExceptionalPhysicalQ n ^ 2 := by positivity
  have hlast : 0 ≤
      (|factorData.upperExceptionalPhysicalA n| +
          |factorData.upperExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
        (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2 +
          sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.upperExceptionalPhysicalQ n ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by positivity
  nlinarith

/-- Reflected product estimate at the same interface. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ kappa : ℕ → ℝ) (c0 sourceCoeff correctionCoeff : ℝ)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (sourceData : SixNodeLowerExceptionalFaceCoefficientSignedSourceData
      hlam completion hcard N factorData f₂ c0 sourceCoeff)
    (hcorrection : ∀ n,
      sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
        correctionCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell kappa n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        (sourceCoeff + correctionCoeff) *
          sixNodeLowerExceptionalFactoredProductEnvelope
            hlam completion hcard N factorData n +
        |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| := by
  intro n
  have hsource := factorData.lowerExceptionalFaceCoefficientSource_of_signedSourceData
    hlam completion hcard f₂ c0 sourceCoeff sourceData n
  apply exceptional_literal_productEnvelope_of_signed_source_and_factored_correction
    hsourceCoeff _ hsource (hcorrection n)
  unfold sixNodeLowerExceptionalFactoredProductEnvelope
    sixNodeLowerExceptionalTailEnergy
  have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n := by
    unfold sixNodeLowerExceptionalOmittedMass orderedCompletionRetraction
    apply faceRetraction_nonneg
    · exact fun i ↦ sq_nonneg _
    · unfold faceMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hE : 0 ≤ weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) := by
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfirst : 0 ≤
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        (sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by positivity
  have hsecond : 0 ≤
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n ^ 2 *
        factorData.lowerExceptionalPhysicalQ n ^ 2 := by positivity
  have hlast : 0 ≤
      (|factorData.lowerExceptionalPhysicalA n| +
          |factorData.lowerExceptionalPhysicalQ n| +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) *
        (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2 +
          sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.lowerExceptionalPhysicalQ n ^ 2 +
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) := by positivity
  nlinarith

/-! ### external coercivity from neutral/stable mode separation -/

/-- A coefficient which is uniformly positive on selected modes and only
bounded below on the remaining modes controls the corresponding signed
sum up to the selected/unselected mass split. -/
theorem sum_coefficient_mul_external_lower_of_selected_bounds
    {selected : Finset iota} {external coefficient : iota → ℝ}
    {k0 L : ℝ} (hexternal : ∀ i, 0 ≤ external i)
    (hselected : ∀ i ∈ selected, k0 ≤ coefficient i)
    (hall : ∀ i, -L ≤ coefficient i) :
    k0 * (∑ i, if i ∈ selected then external i else 0) -
        L * (∑ i, if i ∈ selected then 0 else external i) ≤
      ∑ i, coefficient i * external i := by
  classical
  have hpoint (i : iota) :
      (if i ∈ selected then k0 else -L) * external i ≤
        coefficient i * external i := by
    apply mul_le_mul_of_nonneg_right _ (hexternal i)
    by_cases hi : i ∈ selected
    · simpa [hi] using hselected i hi
    · simpa [hi] using hall i
  calc
    k0 * (∑ i, if i ∈ selected then external i else 0) -
          L * (∑ i, if i ∈ selected then 0 else external i) =
        ∑ i, (if i ∈ selected then k0 else -L) * external i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ selected <;> simp [hi]
    _ ≤ ∑ i, coefficient i * external i :=
      Finset.sum_le_sum fun i _ ↦ hpoint i

/-- Stable little-oh absorption turns the preceding signed lower bound into
coercivity by one positive multiple of the *total* external mass. -/
theorem exists_eventually_total_external_coercive_of_selected_bounds
    {selected : Finset iota}
    {external : ℕ → iota → ℝ} {coefficient : ℕ → iota → ℝ}
    {k0 L : ℝ} (hk0 : 0 < k0) (hL : 0 ≤ L)
    (hexternal : ∀ n i, 0 ≤ external n i)
    (hbounds : ∀ᶠ n in atTop,
      (∀ i ∈ selected, k0 ≤ coefficient n i) ∧
        (∀ i, -L ≤ coefficient n i))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ i, if i ∈ selected then 0 else external n i) ≤
        epsilon * (∑ i, if i ∈ selected then external n i else 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * ((∑ i, if i ∈ selected then external n i else 0) +
        (∑ i, if i ∈ selected then 0 else external n i)) ≤
          ∑ i, coefficient n i * external n i := by
  classical
  let c := k0 / 4
  let selectedMass : ℕ → ℝ := fun n ↦
    ∑ i, if i ∈ selected then external n i else 0
  let unselectedMass : ℕ → ℝ := fun n ↦
    ∑ i, if i ∈ selected then 0 else external n i
  have hc : 0 < c := div_pos hk0 (by norm_num)
  have hselectedMass (n : ℕ) : 0 ≤ selectedMass n := by
    dsimp [selectedMass]
    exact Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : i ∈ selected <;> simp [hi, hexternal n i]
  have hLplus : 0 ≤ L + c := add_nonneg hL hc.le
  have hkremain : 0 < k0 - c := by dsimp [c]; linarith
  have habsorb : ∀ᶠ n in atTop,
      (L + c) * unselectedMass n ≤
        (k0 - c) * selectedMass n := by
    apply eventually_mul_stable_le_mul_neutral_of_littleO
      hkremain hLplus hselectedMass
    intro epsilon hepsilon
    simpa [selectedMass, unselectedMass] using hlittle epsilon hepsilon
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbounds, habsorb] with n hboundsN habsorbN
  have hlower := sum_coefficient_mul_external_lower_of_selected_bounds
    (selected := selected) (external := external n)
    (coefficient := coefficient n) (k0 := k0) (L := L)
    (hexternal n) hboundsN.1 hboundsN.2
  dsimp only [selectedMass, unselectedMass] at habsorbN
  nlinarith

/-- Positive numerator response divided by a positive, uniformly bounded
root gap retains a positive lower bound. -/
theorem div_lower_of_nonnegative_num_lower_and_den_upper
    {k0 numerator denominator D : ℝ}
    (hk0 : 0 ≤ k0) (hD : 0 < D) (hden : 0 < denominator)
    (hdenD : denominator ≤ D) (hnum : k0 ≤ numerator) :
    k0 / D ≤ numerator / denominator := by
  rw [div_le_div_iff₀ hD hden]
  calc
    k0 * denominator ≤ k0 * D :=
      mul_le_mul_of_nonneg_left hdenD hk0
    _ ≤ numerator * D := mul_le_mul_of_nonneg_right hnum hD.le

/-- A possibly negative numerator with lower bound `-L`, divided by a gap
bounded below by `gapMin`, has lower bound `-L/gapMin`. -/
theorem neg_div_lower_of_num_lower_and_den_lower
    {L numerator denominator gapMin : ℝ}
    (hL : 0 ≤ L) (hgapMin : 0 < gapMin)
    (hgap : gapMin ≤ denominator) (hnum : -L ≤ numerator) :
    -(L / gapMin) ≤ numerator / denominator := by
  have hden : 0 < denominator := hgapMin.trans_le hgap
  rw [le_div_iff₀ hden]
  have hratio : L ≤ (L / gapMin) * denominator := by
    calc
      L = (L / gapMin) * gapMin := by field_simp
      _ ≤ (L / gapMin) * denominator :=
        mul_le_mul_of_nonneg_left hgap (div_nonneg hL hgapMin.le)
  nlinarith

/-- Existing moving-root conormal signs, compact continuation, and the
stable/neutral mass separation discharge the upper aggregate external
field of `SixNodeUpperExceptionalFaceCoefficientSignedSourceData` on a tail. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalExternalSource_sum_coercive_of_movingClusterSigns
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {U : Set (SixNodeExternalReturnPoint iota)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N sigma ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingPhysicalQRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N sigma,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperSourceJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let selected := threeStepCompletionNeutralIndices completion
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N sigma
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N sigma hsigma
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N sigma hsigma
  obtain ⟨delta, k0, L, hdelta, hk0, hL, _htubeU,
      htubeSelected, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_external_jointMap_derivative_bounds
      (sixNodeExternalReturnedMovingUpperSourceJoint mu lam)
      hKcompact hKne hneutral hU hKU
      (continuousOn_sixNodeExternalReturnedMovingUpperSourceJoint_fderiv_apply
        lam (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective hregular) hpos
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N sigma hsigma hdelta
  have hbounds : ∀ᶠ n in atTop,
      (∀ i ∈ selected, k0 ≤
        sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i) ∧
      (∀ i, -L ≤ sixNodeUpperExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i) := by
    filter_upwards [hbox] with n hboxN
    have hp : ((orderedCompletionRetraction
          hlam completion hcard (N + n), sigma n),
        (0 : iota → ℝ)) ∈ Metric.cthickening delta K := by
      apply hboxN 0
      intro i
      exact ⟨le_rfl,
        sixNodeCompletionExternalMass_nonneg completion (N + n) i⟩
    constructor
    · intro i hi
      unfold sixNodeUpperExceptionalExternalSourceCoefficient
      exact htubeSelected _ hp i hi
    · intro i
      unfold sixNodeUpperExceptionalExternalSourceCoefficient
      exact htubeAll _ hp i
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ i, if i ∈ selected then 0 else
          sixNodeCompletionExternalMass completion (N + n) i) ≤
        epsilon * (∑ i, if i ∈ selected then
          sixNodeCompletionExternalMass completion (N + n) i else 0) := by
    intro epsilon hepsilon
    have hraw := completion.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral epsilon hepsilon
    have hshift := (tendsto_add_atTop_nat N).eventually hraw
    filter_upwards [hshift] with n hn
    rw [sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
        hblock hnonzero completion (N + n),
      sum_sixNodeCompletionExternalMass_selected_eq_neutralMass
        completion (N + n)]
    simpa [Nat.add_comm] using hn
  obtain ⟨c0, hc0, hcoercive⟩ :=
    exists_eventually_total_external_coercive_of_selected_bounds
      (selected := selected)
      (external := fun n ↦ sixNodeCompletionExternalMass completion (N + n))
      (coefficient := sixNodeUpperExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData)
      hk0 hL (fun n i ↦
        sixNodeCompletionExternalMass_nonneg completion (N + n) i)
      hbounds hlittle
  refine ⟨c0, hc0, ?_⟩
  filter_upwards [hcoercive] with n hn
  rw [completion.outsideMass_eq_stableMass_add_neutralMass
      hblock hnonzero]
  calc
    c0 *
        (threeStepCompletionStableMass completion (y (2 * (N + n))) +
          threeStepCompletionNeutralMass completion (y (2 * (N + n)))) =
      c0 *
        (threeStepCompletionNeutralMass completion (y (2 * (N + n))) +
          threeStepCompletionStableMass completion (y (2 * (N + n)))) := by ring
    _ = c0 *
        ((∑ i, if i ∈ selected then
            sixNodeCompletionExternalMass completion (N + n) i else 0) +
          (∑ i, if i ∈ selected then 0 else
            sixNodeCompletionExternalMass completion (N + n) i)) := by
      rw [sum_sixNodeCompletionExternalMass_selected_eq_neutralMass,
        sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
          hblock hnonzero]
    _ ≤ ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i *
        sixNodeCompletionExternalMass completion (N + n) i := hn

/-- Reflected completion-level discharge of the aggregate external field. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalExternalSource_sum_coercive_of_movingClusterSigns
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    {U : Set (SixNodeExternalReturnPoint iota)}
    (hU : IsOpen U)
    (hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N rho ⊆ U)
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingPhysicalQRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p)
    (hpos : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N rho,
      ∀ k ∈ threeStepCompletionNeutralIndices completion,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerSourceJoint
            (orderedCompletionSpectrum hlam completion hcard) lam) p)
              (sixNodeExternalJointDirection k)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let selected := threeStepCompletionNeutralIndices completion
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N rho
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hKcompact : IsCompact K :=
    isCompact_sixNodeCompletionZeroExternalMovingClusterSet
      hlam hnonzero completion hcard N rho hrho
  have hKne : K.Nonempty :=
    sixNodeCompletionZeroExternalMovingClusterSet_nonempty
      hlam hnonzero completion hcard N rho hrho
  obtain ⟨delta, k0, L, hdelta, hk0, hL, _htubeU,
      htubeSelected, htubeAll⟩ :=
    ProofProject.IsCompact.exists_cthickening_external_jointMap_derivative_bounds
      (sixNodeExternalReturnedMovingLowerSourceJoint mu lam)
      hKcompact hKne hneutral hU hKU
      (continuousOn_sixNodeExternalReturnedMovingLowerSourceJoint_fderiv_apply
        lam (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective hregular) hpos
  have hbox := completion.eventually_externalMovingBox_mem_cluster_cthickening
    hlam hblock hnonzero hcard N rho hrho hdelta
  have hbounds : ∀ᶠ n in atTop,
      (∀ i ∈ selected, k0 ≤
        sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i) ∧
      (∀ i, -L ≤ sixNodeLowerExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData n i) := by
    filter_upwards [hbox] with n hboxN
    have hp : ((orderedCompletionRetraction
          hlam completion hcard (N + n), rho n),
        (0 : iota → ℝ)) ∈ Metric.cthickening delta K := by
      apply hboxN 0
      intro i
      exact ⟨le_rfl,
        sixNodeCompletionExternalMass_nonneg completion (N + n) i⟩
    constructor
    · intro i hi
      unfold sixNodeLowerExceptionalExternalSourceCoefficient
      exact htubeSelected _ hp i hi
    · intro i
      unfold sixNodeLowerExceptionalExternalSourceCoefficient
      exact htubeAll _ hp i
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ i, if i ∈ selected then 0 else
          sixNodeCompletionExternalMass completion (N + n) i) ≤
        epsilon * (∑ i, if i ∈ selected then
          sixNodeCompletionExternalMass completion (N + n) i else 0) := by
    intro epsilon hepsilon
    have hraw := completion.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral epsilon hepsilon
    have hshift := (tendsto_add_atTop_nat N).eventually hraw
    filter_upwards [hshift] with n hn
    rw [sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
        hblock hnonzero completion (N + n),
      sum_sixNodeCompletionExternalMass_selected_eq_neutralMass
        completion (N + n)]
    simpa [Nat.add_comm] using hn
  obtain ⟨c0, hc0, hcoercive⟩ :=
    exists_eventually_total_external_coercive_of_selected_bounds
      (selected := selected)
      (external := fun n ↦ sixNodeCompletionExternalMass completion (N + n))
      (coefficient := sixNodeLowerExceptionalExternalSourceCoefficient
        hlam completion hcard N factorData)
      hk0 hL (fun n i ↦
        sixNodeCompletionExternalMass_nonneg completion (N + n) i)
      hbounds hlittle
  refine ⟨c0, hc0, ?_⟩
  filter_upwards [hcoercive] with n hn
  rw [completion.outsideMass_eq_stableMass_add_neutralMass
      hblock hnonzero]
  calc
    c0 *
        (threeStepCompletionStableMass completion (y (2 * (N + n))) +
          threeStepCompletionNeutralMass completion (y (2 * (N + n)))) =
      c0 *
        (threeStepCompletionNeutralMass completion (y (2 * (N + n))) +
          threeStepCompletionStableMass completion (y (2 * (N + n)))) := by ring
    _ = c0 *
        ((∑ i, if i ∈ selected then
            sixNodeCompletionExternalMass completion (N + n) i else 0) +
          (∑ i, if i ∈ selected then 0 else
            sixNodeCompletionExternalMass completion (N + n) i)) := by
      rw [sum_sixNodeCompletionExternalMass_selected_eq_neutralMass,
        sum_sixNodeCompletionExternalMass_unselected_eq_stableMass
          hblock hnonzero]
    _ ≤ ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
          hlam completion hcard N factorData n i *
        sixNodeCompletionExternalMass completion (N + n) i := hn

/-- Explicit coefficient extracted from the source description of
`R_E`: a bounded quadratic term in the total exterior mass, plus a linear
term whose coefficient tends to zero. -/
def sixNodeExceptionalRootGapRemainderCoefficient
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    (A : ℝ) (small : ℕ → ℝ) (n : ℕ) : ℝ :=
  A * weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) + |small n|

/-- Coordinatewise coefficient for the duplicated
completion-external mass vector. -/
def sixNodeExceptionalRootGapFiniteRemainderCoefficient
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    (A : ℝ) (small : ℕ → iota → ℝ) (n : ℕ) : ℝ :=
  A * weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))) +
    ∑ i, |small n i|

theorem sixNodeExceptionalRootGapRemainderCoefficient_nonnegative
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (small : ℕ → ℝ) (n : ℕ) :
    0 ≤ sixNodeExceptionalRootGapRemainderCoefficient
      completion N A small n := by
  unfold sixNodeExceptionalRootGapRemainderCoefficient weightOutsideMass
  exact add_nonneg
    (mul_nonneg hA (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (abs_nonneg _)

/-- The coefficient tends to zero on every completion tail. -/
theorem ThreeStepCompletionData.sixNodeExceptionalRootGapRemainderCoefficient_tendsto_zero
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    (A : ℝ) {small : ℕ → ℝ}
    (hsmall : Tendsto small atTop (nhds 0)) :
    Tendsto
      (sixNodeExceptionalRootGapRemainderCoefficient
        completion N A small) atTop (nhds 0) := by
  have hout : Tendsto
      (fun n ↦ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    have h := completion.even_outside_summable.tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hmul : Tendsto (fun n ↦ A *
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout :
      Tendsto (fun n : ℕ ↦ A *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) atTop (nhds (A * 0)))
  change Tendsto (fun n ↦ A *
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) + |small n|)
    atTop (nhds 0)
  simpa only [abs_zero, add_zero] using hmul.add hsmall.abs

/-- The coordinatewise coefficient tends to zero when each external
first-jet defect does. Finiteness of the ambient spectrum is the only
uniformity input needed in this last summation. -/
theorem ThreeStepCompletionData.sixNodeExceptionalRootGapFiniteRemainderCoefficient_tendsto_zero
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    (A : ℝ) {small : ℕ → iota → ℝ}
    (hsmall : ∀ i, Tendsto (fun n ↦ small n i) atTop (nhds 0)) :
    Tendsto
      (sixNodeExceptionalRootGapFiniteRemainderCoefficient
        completion N A small) atTop (nhds 0) := by
  have hout : Tendsto
      (fun n ↦ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    have h := completion.even_outside_summable.tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hmul : Tendsto (fun n ↦ A *
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout :
      Tendsto (fun n : ℕ ↦ A *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) atTop (nhds (A * 0)))
  have hsum := tendsto_sum_abs_externalCoefficient_zero hsmall
  change Tendsto (fun n ↦ A *
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) + ∑ i, |small n i|)
    atTop (nhds 0)
  simpa only [zero_add] using hmul.add hsum

theorem sixNodeExceptionalRootGapFiniteRemainderCoefficient_nonnegative
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (small : ℕ → iota → ℝ) (n : ℕ) :
    0 ≤ sixNodeExceptionalRootGapFiniteRemainderCoefficient
      completion N A small n := by
  unfold sixNodeExceptionalRootGapFiniteRemainderCoefficient weightOutsideMass
  exact add_nonneg
    (mul_nonneg hA (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)

/-- The duplicated external vector specializes the coordinatewise
estimate exactly: its total mass is the completion outside mass. -/
theorem sixNodeExceptionalRootGap_completionExternal_bound
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y) (N n : ℕ)
    {A remainder tail : ℝ} (hA : 0 ≤ A)
    (small : iota → ℝ)
    (houtsideTail :
      weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤ tail)
    (hraw : |remainder| ≤
      A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2 +
        ∑ i, |small i| *
          sixNodeCompletionExternalMass completion (N + n) i) :
    |remainder| ≤
      (A * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) + ∑ i, |small i|) * tail := by
  have h := exceptional_rootGap_finite_external_remainder_le_tail
    (external := sixNodeCompletionExternalMass completion (N + n))
    (small := small) hA
    (by
      intro i
      unfold sixNodeCompletionExternalMass
      split <;> simp [spectralWeight, sq_nonneg])
    (by simpa [sum_sixNodeCompletionExternalMass] using houtsideTail)
    (by simpa [sum_sixNodeCompletionExternalMass] using hraw)
  simpa [sum_sixNodeCompletionExternalMass] using h

/-- Upper completion specialization of the root-gap identity. Once the actual external
Taylor expansion has the shape
`A * E² + |small| * E`, its tail-energy bound and vanishing coefficient
are automatic. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalRootGapRemainder_bound_of_externalQuadratic
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {A : ℝ} (hA : 0 ≤ A) (small remainder : ℕ → ℝ)
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          |small n| * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) :
    ∀ n, |remainder n| ≤
      sixNodeExceptionalRootGapRemainderCoefficient
          completion N A small n *
        sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  intro n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hETail : E ≤ sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      have h := (factorData.block n).weight_positive (0 : Fin 4) 4
      simpa [sixNodeUpperExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using h.le
    unfold sixNodeUpperExceptionalTailEnergy
    dsimp only [E] at hE ⊢
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.upperExceptionalPhysicalA n)),
      mul_nonneg hv
        (sq_nonneg (factorData.upperExceptionalPhysicalQ n))]
  exact exceptional_rootGap_remainder_le_tail_of_external_quadratic
    hA hE hETail (by simpa [E] using hraw n)

/-- Reflected lower completion specialization of the root-gap identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalRootGapRemainder_bound_of_externalQuadratic
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {A : ℝ} (hA : 0 ≤ A) (small remainder : ℕ → ℝ)
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          |small n| * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) :
    ∀ n, |remainder n| ≤
      sixNodeExceptionalRootGapRemainderCoefficient
          completion N A small n *
        sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  intro n
  let E := weightOutsideMass completion.completion
    (spectralWeight (y (2 * (N + n))))
  have hE : 0 ≤ E := by
    dsimp only [E]
    unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hETail : E ≤ sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n := by
    have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      have h := (factorData.block n).weight_positive (0 : Fin 4) 1
      simpa [sixNodeLowerExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using h.le
    unfold sixNodeLowerExceptionalTailEnergy
    dsimp only [E] at hE ⊢
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.lowerExceptionalPhysicalA n)),
      mul_nonneg hv
        (sq_nonneg (factorData.lowerExceptionalPhysicalQ n))]
  exact exceptional_rootGap_remainder_le_tail_of_external_quadratic
    hA hE hETail (by simpa [E] using hraw n)

/-- Upper root-gap identity with the individual external masses retained.
This is the direct completion specialization phrase “one
external squared weight times a quantity tending to zero.” -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalRootGapRemainder_bound_of_finiteExternalTaylor
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {A : ℝ} (hA : 0 ≤ A) (small : ℕ → iota → ℝ)
    (remainder : ℕ → ℝ)
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          ∑ i, |small n i| *
            sixNodeCompletionExternalMass completion (N + n) i) :
    ∀ n, |remainder n| ≤
      sixNodeExceptionalRootGapFiniteRemainderCoefficient
          completion N A small n *
        sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  intro n
  have houtsideTail :
      weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        sixNodeUpperExceptionalTailEnergy
          hlam completion hcard N factorData n := by
    have hd := factorData.upperExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      have h := (factorData.block n).weight_positive (0 : Fin 4) 4
      simpa [sixNodeUpperExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using h.le
    unfold sixNodeUpperExceptionalTailEnergy
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.upperExceptionalPhysicalA n)),
      mul_nonneg hv
        (sq_nonneg (factorData.upperExceptionalPhysicalQ n))]
  exact sixNodeExceptionalRootGap_completionExternal_bound
    completion N n hA (small n) houtsideTail (hraw n)

/-- Reflected coordinatewise completion. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalRootGapRemainder_bound_of_finiteExternalTaylor
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {A : ℝ} (hA : 0 ≤ A) (small : ℕ → iota → ℝ)
    (remainder : ℕ → ℝ)
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          ∑ i, |small n i| *
            sixNodeCompletionExternalMass completion (N + n) i) :
    ∀ n, |remainder n| ≤
      sixNodeExceptionalRootGapFiniteRemainderCoefficient
          completion N A small n *
        sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n := by
  intro n
  have houtsideTail :
      weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        sixNodeLowerExceptionalTailEnergy
          hlam completion hcard N factorData n := by
    have hd := factorData.lowerExceptionalPivotDissipation_nonnegative n
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      have h := (factorData.block n).weight_positive (0 : Fin 4) 1
      simpa [sixNodeLowerExceptionalOmittedMass,
        sixNodeCanonicalWeightOrbit] using h.le
    unfold sixNodeLowerExceptionalTailEnergy
    nlinarith [mul_nonneg hd
      (sq_nonneg (factorData.lowerExceptionalPhysicalA n)),
      mul_nonneg hv
        (sq_nonneg (factorData.lowerExceptionalPhysicalQ n))]
  exact sixNodeExceptionalRootGap_completionExternal_bound
    completion N n hA (small n) houtsideTail (hraw n)

/-- Every term in the explicit upper small coefficient vanishes;
only the source remainder coefficient must be supplied. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalTailCocycleSmallCoefficient_tendsto_zero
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (C : ℝ) {remainderCoeff : ℕ → ℝ}
    (hremainderCoeff : Tendsto remainderCoeff atTop (nhds 0)) :
    Tendsto
      (sixNodeUpperExceptionalTailCocycleSmallCoefficient
        hlam completion hcard N factorData C remainderCoeff)
      atTop (nhds 0) := by
  have hv := factorData.upperExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hsigma
  have ha0 : Tendsto factorData.upperExceptionalPhysicalA
      atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.lowerIncomingNormal n)
      atTop (nhds 0)
    simpa using (factorData.lowerIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.upperExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hout : Tendsto
      (fun n ↦ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    have h := completion.even_outside_summable.tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using h
  let small : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n +
      |factorData.upperExceptionalPhysicalA n| +
      |factorData.upperExceptionalPhysicalQ n| +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))
  have hsmall : Tendsto small atTop (nhds 0) := by
    simpa [small] using ((hv.add ha0.abs).add hq0.abs).add hout
  have hmul : Tendsto (fun n ↦ C * small n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hsmall :
      Tendsto (fun n : ℕ ↦ C * small n) atTop (nhds (C * 0)))
  have htotal := hmul.add hremainderCoeff
  change Tendsto (fun n ↦ C *
      (sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n +
        |factorData.upperExceptionalPhysicalA n| +
        |factorData.upperExceptionalPhysicalQ n| +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) + remainderCoeff n)
    atTop (nhds 0)
  simpa only [small, zero_add] using htotal

/-- Reflected vanishing of the explicit coefficient. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalTailCocycleSmallCoefficient_tendsto_zero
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (C : ℝ) {remainderCoeff : ℕ → ℝ}
    (hremainderCoeff : Tendsto remainderCoeff atTop (nhds 0)) :
    Tendsto
      (sixNodeLowerExceptionalTailCocycleSmallCoefficient
        hlam completion hcard N factorData C remainderCoeff)
      atTop (nhds 0) := by
  have hv := factorData.lowerExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hrho
  have ha0 : Tendsto factorData.lowerExceptionalPhysicalA
      atTop (nhds 0) := by
    change Tendsto (fun n ↦ -factorData.upperIncomingNormal n)
      atTop (nhds 0)
    simpa using (factorData.upperIncomingNormal_tendsto_zero
      hlam hblock hnonzero completion hcard).neg
  have hq0 := factorData.lowerExceptionalPhysicalQ_tendsto_zero_of_completion
    hlam hblock hnonzero completion hcard
  have hout : Tendsto
      (fun n ↦ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))) atTop (nhds 0) := by
    have h := completion.even_outside_summable.tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat N)
    simpa [Function.comp_def, Nat.add_comm] using h
  let small : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n +
      |factorData.lowerExceptionalPhysicalA n| +
      |factorData.lowerExceptionalPhysicalQ n| +
      weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n))))
  have hsmall : Tendsto small atTop (nhds 0) := by
    simpa [small] using ((hv.add ha0.abs).add hq0.abs).add hout
  have hmul : Tendsto (fun n ↦ C * small n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hsmall :
      Tendsto (fun n : ℕ ↦ C * small n) atTop (nhds (C * 0)))
  have htotal := hmul.add hremainderCoeff
  change Tendsto (fun n ↦ C *
      (sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n +
        |factorData.lowerExceptionalPhysicalA n| +
        |factorData.lowerExceptionalPhysicalQ n| +
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) + remainderCoeff n)
    atTop (nhds 0)
  simpa only [small, zero_add] using htotal

/-! ## Direct completion -/

/-- Once the upper chart inequality is known, the finite-external Taylor remainder, its vanishing coefficient, Young
absorption, and the exact quotient cancellation produce the complete
adapted descent. No further tail hypothesis is exposed. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (ell f₂ : ℕ → ℝ) (small : ℕ → iota → ℝ)
    (remainder : ℕ → ℝ) (c0 C A eta : ℝ)
    (hell : ∀ n, ell n ≠ 0) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (heta : 0 < eta)
    (hsmall : ∀ i, Tendsto (fun n ↦ small n i) atTop (nhds 0))
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          ∑ i, |small n i| *
            sixNodeCompletionExternalMass completion (N + n) i)
    (hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n| +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n|) :
    Tendsto
        (sixNodeUpperExceptionalTailCocycleSmallCoefficient
          hlam completion hcard N factorData C
            (sixNodeExceptionalRootGapFiniteRemainderCoefficient
              completion N A small)) atTop (nhds 0) ∧
      SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
        hlam completion hcard N factorData
          (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
          (sixNodeUpperExceptionalTailCocycleRemainder
            hlam completion hcard N factorData
              (C + C ^ 2 *
                (orderedCompletionSpectrum hlam completion hcard 2 -
                  orderedCompletionSpectrum hlam completion hcard 1) ^ 2 /
                (4 * eta))
              (sixNodeUpperExceptionalTailCocycleSmallCoefficient
                hlam completion hcard N factorData C
                  (sixNodeExceptionalRootGapFiniteRemainderCoefficient
                    completion N A small)))
          (c0 - eta) := by
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient completion N A small
  let epsilon := sixNodeUpperExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData C remainderCoeff
  let C183 := C + C ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 2 -
      orderedCompletionSpectrum hlam completion hcard 1) ^ 2 / (4 * eta)
  have hcoeffZero : Tendsto remainderCoeff atTop (nhds 0) := by
    exact completion.sixNodeExceptionalRootGapFiniteRemainderCoefficient_tendsto_zero
      N A hsmall
  have hepsilon : Tendsto epsilon atTop (nhds 0) := by
    exact factorData.upperExceptionalTailCocycleSmallCoefficient_tendsto_zero
      hlam hblock hnonzero completion hcard hsigma C hcoeffZero
  have hcoeffNonnegative : ∀ n, 0 ≤ remainderCoeff n := by
    intro n
    exact sixNodeExceptionalRootGapFiniteRemainderCoefficient_nonnegative
      completion N hA small n
  have hremainder : ∀ n, |remainder n| ≤ remainderCoeff n *
      sixNodeUpperExceptionalTailEnergy
        hlam completion hcard N factorData n := by
    exact factorData.upperExceptionalRootGapRemainder_bound_of_finiteExternalTaylor
      hlam completion hcard hA small remainder hraw
  have hpoint := factorData.upperExceptionalTailCocyclePointwise_of_literalProductEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      c0 C eta remainder remainderCoeff hC heta hcoeffNonnegative
        hremainder hproductEnvelope
  have hdescent : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C183 epsilon) (c0 - eta) := by
    apply factorData.upperExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
      hlam completion hcard ell f₂ epsilon C183 (c0 - eta) hell
    simpa only [epsilon, C183] using hpoint
  exact ⟨by simpa only [epsilon, remainderCoeff] using hepsilon,
    by simpa only [epsilon, remainderCoeff, C183] using hdescent⟩

/-- Reflected direct completion. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (ell f₂ : ℕ → ℝ) (small : ℕ → iota → ℝ)
    (remainder : ℕ → ℝ) (c0 C A eta : ℝ)
    (hell : ∀ n, ell n ≠ 0) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (heta : 0 < eta)
    (hsmall : ∀ i, Tendsto (fun n ↦ small n i) atTop (nhds 0))
    (hraw : ∀ n,
      |remainder n| ≤
        A * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
          ∑ i, |small n i| *
            sixNodeCompletionExternalMass completion (N + n) i)
    (hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData ell
            (sixNodeExceptionalAdaptedQuotientKappa f₂ ell) n ≤
      -c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        C *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n| +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n|) :
    Tendsto
        (sixNodeLowerExceptionalTailCocycleSmallCoefficient
          hlam completion hcard N factorData C
            (sixNodeExceptionalRootGapFiniteRemainderCoefficient
              completion N A small)) atTop (nhds 0) ∧
      SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
        hlam completion hcard N factorData
          (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
          (sixNodeLowerExceptionalTailCocycleRemainder
            hlam completion hcard N factorData
              (C + C ^ 2 *
                (orderedCompletionSpectrum hlam completion hcard 4 -
                  orderedCompletionSpectrum hlam completion hcard 3) ^ 2 /
                (4 * eta))
              (sixNodeLowerExceptionalTailCocycleSmallCoefficient
                hlam completion hcard N factorData C
                  (sixNodeExceptionalRootGapFiniteRemainderCoefficient
                    completion N A small)))
          (c0 - eta) := by
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient completion N A small
  let epsilon := sixNodeLowerExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData C remainderCoeff
  let C183 := C + C ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 4 -
      orderedCompletionSpectrum hlam completion hcard 3) ^ 2 / (4 * eta)
  have hcoeffZero : Tendsto remainderCoeff atTop (nhds 0) := by
    exact completion.sixNodeExceptionalRootGapFiniteRemainderCoefficient_tendsto_zero
      N A hsmall
  have hepsilon : Tendsto epsilon atTop (nhds 0) := by
    exact factorData.lowerExceptionalTailCocycleSmallCoefficient_tendsto_zero
      hlam hblock hnonzero completion hcard hrho C hcoeffZero
  have hcoeffNonnegative : ∀ n, 0 ≤ remainderCoeff n := by
    intro n
    exact sixNodeExceptionalRootGapFiniteRemainderCoefficient_nonnegative
      completion N hA small n
  have hremainder : ∀ n, |remainder n| ≤ remainderCoeff n *
      sixNodeLowerExceptionalTailEnergy
        hlam completion hcard N factorData n := by
    exact factorData.lowerExceptionalRootGapRemainder_bound_of_finiteExternalTaylor
      hlam completion hcard hA small remainder hraw
  have hpoint := factorData.lowerExceptionalTailCocyclePointwise_of_literalProductEnvelope
    hlam completion hcard ell f₂ (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
      c0 C eta remainder remainderCoeff hC heta hcoeffNonnegative
        hremainder hproductEnvelope
  have hdescent : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData
        (sixNodeExceptionalAdaptedQuotientKappa f₂ ell)
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C183 epsilon) (c0 - eta) := by
    apply factorData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_productEnvelope_quotient
      hlam completion hcard ell f₂ epsilon C183 (c0 - eta) hell
    simpa only [epsilon, C183] using hpoint
  exact ⟨by simpa only [epsilon, remainderCoeff] using hepsilon,
    by simpa only [epsilon, remainderCoeff, C183] using hdescent⟩

/-! ## Concrete adapted-cocycle certificates from cocycle estimate -/

/-- The upper source coordinate `e` at the omitted endpoint. -/
def sixNodeUpperExceptionalPhysicalTransverse
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  factorData.upperExceptionalFaceE
    (orderedCompletionSpectrum hlam completion hcard 4) n

/-- The reflected source orientation is `-e`, since its full-root normal is
`q = -e + O(va)`. -/
def sixNodeLowerExceptionalPhysicalTransverse
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  -factorData.lowerExceptionalFaceE
    (orderedCompletionSpectrum hlam completion hcard 1) n

/-- The positive coefficient of the upper face shear in the cancelled
first variation.  Neutrality gives
`2 D_J(h) / energy = 4 / (mu 4 - h)`; spelling the simplified expression
here avoids carrying an unnecessary nodal-polynomial quotient through the
adapted descent. -/
def sixNodeUpperExceptionalCanonicalTransverseScale
    (mu : Fin 6 → ℝ) (h : ℝ) : ℝ :=
  4 / (mu 4 - h)

/-- Reflected positive coefficient.  Since the oriented physical
transverse is `-e`, the coefficient is `4 / (h - mu 1)`. -/
def sixNodeLowerExceptionalCanonicalTransverseScale
    (mu : Fin 6 → ℝ) (h : ℝ) : ℝ :=
  4 / (h - mu 1)

theorem sixNodeUpperExceptionalCanonicalTransverseScale_pos
    {mu : Fin 6 → ℝ} (hmu : StrictMono mu) {h : ℝ}
    (hh : h ∈ Ioo (mu 0) (mu 1)) :
    0 < sixNodeUpperExceptionalCanonicalTransverseScale mu h := by
  unfold sixNodeUpperExceptionalCanonicalTransverseScale
  exact div_pos (by norm_num) (sub_pos.mpr
    (hh.2.trans (hmu (show (1 : Fin 6) < 4 by decide))))

theorem sixNodeLowerExceptionalCanonicalTransverseScale_pos
    {mu : Fin 6 → ℝ} (hmu : StrictMono mu) {h : ℝ}
    (hh : h ∈ Ioo (mu 4) (mu 5)) :
    0 < sixNodeLowerExceptionalCanonicalTransverseScale mu h := by
  unfold sixNodeLowerExceptionalCanonicalTransverseScale
  exact div_pos (by norm_num) (sub_pos.mpr
    ((hmu (show (1 : Fin 6) < 4 by decide)).trans hh.1))

/-- Neutrality identifies the simplified upper scale with the retained five-node nodal coefficient in the exceptional-face estimates. -/
theorem ThreeStepCompletionData.upperExceptionalCanonicalTransverseScale_eq_faceNodal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) {external : iota}
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1)) :
    2 * (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4
            (orderedCompletionSpectrum hlam completion hcard))).eval
          (lam external) / completion.energy =
      sixNodeUpperExceptionalCanonicalTransverseScale
        (orderedCompletionSpectrum hlam completion hcard) (lam external) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D₅ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have hnodal := completion.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutral
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 4 mu
  have heval := congrArg
    (fun P : Polynomial ℝ ↦ P.eval (lam external)) hfactor
  have hgap : mu 4 - lam external ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (hexternal.2.trans
      (orderedCompletionSpectrum_strictMono hlam completion hcard
        (show (1 : Fin 6) < 4 by decide)))
  have hface : (lam external - mu 4) * D₅.eval (lam external) =
      -2 * completion.energy := by
    simpa [mu, D₅] using (by
      have heval' :
          (sixNodeNodalPolynomial mu).eval (lam external) =
            (lam external - mu 4) * D₅.eval (lam external) := by
        simpa only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] using heval
      exact heval'.symm.trans (by simpa [mu] using hnodal))
  unfold sixNodeUpperExceptionalCanonicalTransverseScale
  dsimp only [mu] at hgap hface ⊢
  field_simp [completion.energy_pos.ne', hgap]
  nlinarith

/-- Reflected neutral-scale identity. -/
theorem ThreeStepCompletionData.lowerExceptionalCanonicalTransverseScale_eq_faceNodal
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) {external : iota}
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5)) :
    -2 * (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1
            (orderedCompletionSpectrum hlam completion hcard))).eval
          (lam external) / completion.energy =
      sixNodeLowerExceptionalCanonicalTransverseScale
        (orderedCompletionSpectrum hlam completion hcard) (lam external) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let D₅ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have hnodal := completion.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutral
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 1 mu
  have heval := congrArg
    (fun P : Polynomial ℝ ↦ P.eval (lam external)) hfactor
  have hgap : lam external - mu 1 ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((orderedCompletionSpectrum_strictMono
      hlam completion hcard
      (show (1 : Fin 6) < 4 by decide)).trans hexternal.1)
  have hface : (lam external - mu 1) * D₅.eval (lam external) =
      -2 * completion.energy := by
    simpa [mu, D₅] using (by
      have heval' :
          (sixNodeNodalPolynomial mu).eval (lam external) =
            (lam external - mu 1) * D₅.eval (lam external) := by
        simpa only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] using heval
      exact heval'.symm.trans (by simpa [mu] using hnodal))
  unfold sixNodeLowerExceptionalCanonicalTransverseScale
  dsimp only [mu] at hgap hface ⊢
  field_simp [completion.energy_pos.ne', hgap]
  nlinarith

/-! ## Exact-return form of the canonical first variation

The pseudo-orbit supplies a summable mismatch between the next current root
and the exact returned root.  Since the logarithmic correction is uniformly
Lipschitz on either fixed labelled-root interval, that mismatch can be
removed from the local cancellation calculation and restored as
one summable raw error. -/

/-- Upper canonical first variation with the exact returned lower root in
place of the next current lower root. -/
def sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (rho rhoReturn : ℕ → ℝ) (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      completion.energy * dD.eval (mu 4)) +
    (sixNodeUpperExceptionalCorrection mu (lam external) (rhoReturn n) -
      sixNodeUpperExceptionalCorrection mu (lam external) (rho n))

/-- Reflected exact-return first variation. -/
def sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (sigma sigmaReturn : ℕ → ℝ) (external : iota) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam completion hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint completion
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    completion.cEven completion.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      completion.energy * dD.eval (mu 1)) +
    (sixNodeLowerExceptionalCorrection mu (lam external) (sigmaReturn n) -
      sixNodeLowerExceptionalCorrection mu (lam external) (sigma n))

/-- Raw-error enlargement which restores the next-current lower root after
an exact-return upper-face cancellation estimate. -/
def sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
    (mu : Fin 6 → ℝ) (h : ℝ) (rho rhoReturn rawError : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  rawError n +
    |sixNodeUpperExceptionalCorrection mu h (rho (n + 1)) -
      sixNodeUpperExceptionalCorrection mu h (rhoReturn n)|

/-- Reflected raw-error enlargement. -/
def sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
    (mu : Fin 6 → ℝ) (h : ℝ) (sigma sigmaReturn rawError : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  rawError n +
    |sixNodeLowerExceptionalCorrection mu h (sigma (n + 1)) -
      sixNodeLowerExceptionalCorrection mu h (sigmaReturn n)|

/-- Pointwise exact-return cancellation implies the canonical upper
cancellation after adding the explicit root-correction error. -/
theorem sixNodeUpperExceptionalCanonicalBound_of_exactReturnBound
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (rho rhoReturn : ℕ → ℝ) (external : iota)
    (scale : ℝ) (transverse rawError : ℕ → ℝ)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        scale * transverse n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N rho external n -
        scale * transverse n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
          (orderedCompletionSpectrum hlam completion hcard) (lam external)
          rho rhoReturn rawError n := by
  obtain ⟨K, hK, hbound⟩ := hbound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  let correction := sixNodeUpperExceptionalCorrection
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hdecomp :
      sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
            hlam completion hcard N rho external n - scale * transverse n =
        (sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N rho rhoReturn external n -
          scale * transverse n) +
        (correction (rho (n + 1)) - correction (rhoReturn n)) := by
    unfold sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
      sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
    dsimp only [correction]
    ring
  rw [hdecomp]
  calc
    |(sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N rho rhoReturn external n -
        scale * transverse n) +
      (correction (rho (n + 1)) - correction (rhoReturn n))| ≤
        |sixNodeUpperExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N rho rhoReturn external n -
          scale * transverse n| +
        |correction (rho (n + 1)) - correction (rhoReturn n)| :=
      abs_add_le _ _
    _ ≤
        (K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) +
        |correction (rho (n + 1)) - correction (rhoReturn n)| :=
      add_le_add hn le_rfl
    _ = K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
          (orderedCompletionSpectrum hlam completion hcard) (lam external)
          rho rhoReturn rawError n := by
      unfold sixNodeUpperExceptionalCanonicalRawErrorFromExactReturn
      dsimp only [correction]
      ring

/-- Reflected pointwise transfer from exact return to next current root. -/
theorem sixNodeLowerExceptionalCanonicalBound_of_exactReturnBound
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    (sigma sigmaReturn : ℕ → ℝ) (external : iota)
    (scale : ℝ) (transverse rawError : ℕ → ℝ)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        scale * transverse n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        rawError n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam completion hcard N sigma external n -
        scale * transverse n| ≤
      K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
          (orderedCompletionSpectrum hlam completion hcard) (lam external)
          sigma sigmaReturn rawError n := by
  obtain ⟨K, hK, hbound⟩ := hbound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with n hn
  let correction := sixNodeLowerExceptionalCorrection
    (orderedCompletionSpectrum hlam completion hcard) (lam external)
  have hdecomp :
      sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
            hlam completion hcard N sigma external n - scale * transverse n =
        (sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N sigma sigmaReturn external n -
          scale * transverse n) +
        (correction (sigma (n + 1)) - correction (sigmaReturn n)) := by
    unfold sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
      sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
    dsimp only [correction]
    ring
  rw [hdecomp]
  calc
    |(sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
          hlam completion hcard N sigma sigmaReturn external n -
        scale * transverse n) +
      (correction (sigma (n + 1)) - correction (sigmaReturn n))| ≤
        |sixNodeLowerExceptionalExactReturnCorrectedFirstVariation
            hlam completion hcard N sigma sigmaReturn external n -
          scale * transverse n| +
        |correction (sigma (n + 1)) - correction (sigmaReturn n)| :=
      abs_add_le _ _
    _ ≤
        (K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
          rawError n) +
        |correction (sigma (n + 1)) - correction (sigmaReturn n)| :=
      add_le_add hn le_rfl
    _ = K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2 +
        sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
          (orderedCompletionSpectrum hlam completion hcard) (lam external)
          sigma sigmaReturn rawError n := by
      unfold sixNodeLowerExceptionalCanonicalRawErrorFromExactReturn
      dsimp only [correction]
      ring

/-- The upper moving-gap correction transports a summable next/return root
error to a summable scalar correction error. -/
theorem SixNodePseudoOrbitFactorSequenceData.summable_upperExceptionalCorrection_next_sub_return
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦
      |sixNodeUpperExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (rho (n + 1)) -
        sixNodeUpperExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (rhoReturn n)|) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  obtain ⟨L, hL, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt
      (K := Icc (mu 1) (mu 2)) isCompact_Icc (f := correction) (by
        intro t ht
        have hgap : mu 4 - t ≠ 0 := by
          apply sub_ne_zero.mpr
          exact (ht.2.trans_lt
            (orderedCompletionSpectrum_strictMono hlam completion hcard
              (show (2 : Fin 6) < 4 by decide))).ne'
        unfold correction sixNodeUpperExceptionalCorrection
        exact contDiffAt_const.mul
          (((contDiffAt_const.sub contDiffAt_id).abs hgap).log
            (abs_ne_zero.mpr hgap)))
  have hmajor : Summable (fun n ↦ L * |rho (n + 1) - rhoReturn n|) :=
    hrootRho.mul_left L
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
    hmajor
  have hnext : rho (n + 1) ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 (n + 1)).2.1.1.le,
      (factorData.root0 (n + 1)).2.1.2.le⟩
  have hreturn : rhoReturn n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.rootReturn n).2.1.1.le,
      (factorData.rootReturn n).2.1.2.le⟩
  simpa only [mu, correction, Real.dist_eq] using
    hLip (rho (n + 1)) hnext (rhoReturn n) hreturn

/-- Reflected moving-gap correction transport. -/
theorem SixNodePseudoOrbitFactorSequenceData.summable_lowerExceptionalCorrection_next_sub_return
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦
      |sixNodeLowerExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (sigma (n + 1)) -
        sixNodeLowerExceptionalCorrection
            (orderedCompletionSpectrum hlam completion hcard) (lam external)
            (sigmaReturn n)|) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  obtain ⟨L, hL, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt
      (K := Icc (mu 3) (mu 4)) isCompact_Icc (f := correction) (by
        intro t ht
        have hgap : mu 1 - t ≠ 0 := by
          apply sub_ne_zero.mpr
          exact ((orderedCompletionSpectrum_strictMono
            hlam completion hcard (show (1 : Fin 6) < 3 by decide)).trans_le
              ht.1).ne
        unfold correction sixNodeLowerExceptionalCorrection
        exact contDiffAt_const.mul
          (((contDiffAt_const.sub contDiffAt_id).abs hgap).log
            (abs_ne_zero.mpr hgap)))
  have hmajor : Summable (fun n ↦ L * |sigma (n + 1) - sigmaReturn n|) :=
    hrootSigma.mul_left L
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
    hmajor
  have hnext : sigma (n + 1) ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 (n + 1)).2.2.1.le,
      (factorData.root0 (n + 1)).2.2.2.le⟩
  have hreturn : sigmaReturn n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.rootReturn n).2.2.1.le,
      (factorData.rootReturn n).2.2.2.le⟩
  simpa only [mu, correction, Real.dist_eq] using
    hLip (sigma (n + 1)) hnext (sigmaReturn n) hreturn

/-! ## The exact quotient simplification in root-gap identity -/

/-- Let `D = (X - alpha) D_J` and let `K` have roots `rho,sigma`.
Evaluation at the omitted node of `quo_K (D U)` is exactly the displayed
combination of the pivot normal `a = -U(rho)` and full-root normal
`q = -U(sigma)/(sigma-rho)`. This is the root-gap identity, before any Taylor or
smallness estimate. -/
theorem sixNodeExceptionalFactorQuotient_eval_physicalNormals
    {K DJ U : Polynomial ℝ} {rho sigma alpha : ℝ}
    (hK : K.IsMonicOfDegree 2)
    (hKfac : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma))
    (hrsigma : rho ≠ sigma) (hralpha : rho ≠ alpha)
    (hsalpha : sigma ≠ alpha) :
    ((((Polynomial.X - Polynomial.C alpha) * DJ) * U) /ₘ K).eval alpha =
      DJ.eval rho / (sigma - rho) * (-U.eval rho) -
        DJ.eval sigma * (-U.eval sigma / (sigma - rho)) := by
  let D := (Polynomial.X - Polynomial.C alpha) * DJ
  let F := D * U
  let R := sixNodeFactorRemainder K F
  have hdivision := Polynomial.modByMonic_add_div F K
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval alpha) hdivision
  have hFalpha : F.eval alpha = 0 := by
    simp [F, D]
  have hKalpha : K.eval alpha =
      (alpha - rho) * (alpha - sigma) := by
    rw [hKfac]
    simp
  have hKalphaNe : K.eval alpha ≠ 0 := by
    rw [hKalpha]
    exact mul_ne_zero (sub_ne_zero.mpr hralpha.symm)
      (sub_ne_zero.mpr hsalpha.symm)
  have hRalpha : R.eval alpha =
      sixNodeRootNormalFirstColumn D rho sigma alpha * U.eval rho +
        sixNodeRootNormalSecondColumn D rho sigma alpha * U.eval sigma := by
    simpa only [R, F] using
      sixNodeFactorRemainder_eval_rootNormals hK hKfac hrsigma alpha
  simp only [Polynomial.eval_add, Polynomial.eval_mul] at heval
  rw [hFalpha] at heval
  change R.eval alpha + K.eval alpha * (F /ₘ K).eval alpha = 0 at heval
  have hKQ : K.eval alpha * (F /ₘ K).eval alpha = -R.eval alpha := by
    linarith
  have hquot : (F /ₘ K).eval alpha = -R.eval alpha / K.eval alpha := by
    apply (eq_div_iff hKalphaNe).2
    rw [mul_comm]
    exact hKQ
  change (F /ₘ K).eval alpha = _
  rw [hquot, hRalpha, hKalpha]
  unfold sixNodeRootNormalFirstColumn sixNodeRootNormalSecondColumn
  dsimp only [D]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hrsigma' : sigma - rho ≠ 0 := sub_ne_zero.mpr hrsigma.symm
  have hsigmarho : rho - sigma ≠ 0 := sub_ne_zero.mpr hrsigma
  field_simp [hralpha, hsalpha, hralpha.symm, hsalpha.symm,
    hrsigma, hrsigma.symm, hrsigma', hsigmarho]
  ring

/-- Actual upper factor-block specialization of the root-gap identity. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalFactorQuotient_eval_eq_physical
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 4) =
      DJ.eval (rho n) / (sigma n - rho n) *
          factorData.upperExceptionalPhysicalA n -
        DJ.eval (sigma n) * factorData.upperExceptionalPhysicalQ n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hrsigma : rho n ≠ sigma n := ne_of_lt
    ((factorData.root0 n).2.1.2.trans
      ((hmono (show (2 : Fin 6) < 3 by decide)).trans
        (factorData.root0 n).2.2.1))
  have hralpha : rho n ≠ mu 4 := ne_of_lt
    ((factorData.root0 n).2.1.2.trans
      (hmono (show (2 : Fin 6) < 4 by decide)))
  have hsalpha : sigma n ≠ mu 4 := ne_of_lt
    (factorData.root0 n).2.2.2
  have hKfac : (factorData.block n).phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (factorData.block n).phase0.secondKind_monic
      (factorData.root0 n).1
  have h := sixNodeExceptionalFactorQuotient_eval_physicalNormals
    (K := (factorData.block n).phase0.secondKind) (DJ := DJ)
    (U := (factorData.block n).normal0)
    (rho := rho n) (sigma := sigma n) (alpha := mu 4)
    (factorData.block n).phase0.secondKind_monic
    hKfac hrsigma hralpha hsalpha
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 4 mu
  rw [← hfactor] at h
  dsimp only [mu, DJ]
  rw [h]
  unfold SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
    SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
    SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  field_simp [sub_ne_zero.mpr hrsigma.symm]
  ring

/-- Reflected actual factor-block specialization. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalFactorQuotient_eval_eq_physical
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
    ((sixNodeNodalPolynomial mu * (factorData.block n).normal0) /ₘ
        (factorData.block n).phase0.secondKind).eval (mu 1) =
      DJ.eval (rho n) * factorData.lowerExceptionalPhysicalQ n -
        DJ.eval (sigma n) / (sigma n - rho n) *
          factorData.lowerExceptionalPhysicalA n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hrsigma : rho n ≠ sigma n := ne_of_lt
    ((factorData.root0 n).2.1.2.trans
      ((hmono (show (2 : Fin 6) < 3 by decide)).trans
        (factorData.root0 n).2.2.1))
  have hralpha : rho n ≠ mu 1 := ne_of_gt
    (factorData.root0 n).2.1.1
  have hsalpha : sigma n ≠ mu 1 := ne_of_gt
    ((hmono (show (1 : Fin 6) < 3 by decide)).trans
      (factorData.root0 n).2.2.1)
  have hKfac : (factorData.block n).phase0.secondKind =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      (factorData.block n).phase0.secondKind_monic
      (factorData.root0 n).1
  have h := sixNodeExceptionalFactorQuotient_eval_physicalNormals
    (K := (factorData.block n).phase0.secondKind) (DJ := DJ)
    (U := (factorData.block n).normal0)
    (rho := rho n) (sigma := sigma n) (alpha := mu 1)
    (factorData.block n).phase0.secondKind_monic
    hKfac hrsigma hralpha hsalpha
  have hfactor := sixNodeNodalPolynomial_eq_face_mul 1 mu
  rw [← hfactor] at h
  dsimp only [mu, DJ]
  rw [h]
  unfold SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalA
    SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ
    SixNodePseudoOrbitFactorSequenceData.lowerIncomingNormal
    SixNodePseudoOrbitFactorSequenceData.upperIncomingNormal
  field_simp [sub_ne_zero.mpr hrsigma.symm]
  ring

/-! ## The omitted-mass coefficient

The exact quotient above identifies the coefficient of the oriented full-root
normal in the endpoint multiplier. Squaring the multiplier gives the source
coefficient `-2 D_J(sigma) / C_*` on the upper face. Reversing node order
changes the sign of the degree-five face nodal polynomial, so in the original
ordering the reflected coefficient is `2 D_J(rho) / C_*`. -/

/-- Upper coefficient `ell = -2 D_J(sigma) / C_*`. -/
def sixNodeUpperExceptionalEnergySlope
    (mu : Fin 6 → ℝ) (Cstar sigma : ℝ) : ℝ :=
  -2 * (Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum 4 mu)).eval sigma / Cstar

/-- Reflected coefficient in the original node ordering. -/
def sixNodeLowerExceptionalEnergySlope
    (mu : Fin 6 → ℝ) (Cstar rho : ℝ) : ℝ :=
  2 * (Lagrange.nodal Finset.univ
      (sixNodeFaceSpectrum 1 mu)).eval rho / Cstar

theorem sixNodeUpperExceptionalEnergySlope_pos
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar sigma : ℝ} (hCstar : 0 < Cstar)
    (hsigma : sigma ∈ Ioc (mu 3) (mu 4)) :
    0 < sixNodeUpperExceptionalEnergySlope mu Cstar sigma := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval :
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval sigma =
        (sigma - mu 0) * (sigma - mu 1) * (sigma - mu 2) *
          (sigma - mu 3) * (sigma - mu 5) := by
    have hface : sixNodeFaceSpectrum 4 mu =
        ![mu 0, mu 1, mu 2, mu 3, mu 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hface, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  have h0 : 0 < sigma - mu 0 :=
    sub_pos.mpr ((h01.trans (h12.trans h23)).trans hsigma.1)
  have h1 : 0 < sigma - mu 1 :=
    sub_pos.mpr ((h12.trans h23).trans hsigma.1)
  have h2 : 0 < sigma - mu 2 :=
    sub_pos.mpr (h23.trans hsigma.1)
  have h3 : 0 < sigma - mu 3 := sub_pos.mpr hsigma.1
  have h5 : sigma - mu 5 < 0 :=
    sub_neg.mpr (hsigma.2.trans_lt h45)
  have hDJ :
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval sigma < 0 := by
    rw [heval]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h5
  unfold sixNodeUpperExceptionalEnergySlope
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num) hDJ) hCstar

theorem sixNodeLowerExceptionalEnergySlope_pos
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar rho : ℝ} (hCstar : 0 < Cstar)
    (hrho : rho ∈ Ico (mu 1) (mu 2)) :
    0 < sixNodeLowerExceptionalEnergySlope mu Cstar rho := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval :
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval rho =
        (rho - mu 0) * (rho - mu 2) * (rho - mu 3) *
          (rho - mu 4) * (rho - mu 5) := by
    have hface : sixNodeFaceSpectrum 1 mu =
        ![mu 0, mu 2, mu 3, mu 4, mu 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hface, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  have h0 : 0 < rho - mu 0 := sub_pos.mpr (h01.trans_le hrho.1)
  have h2 : rho - mu 2 < 0 := sub_neg.mpr hrho.2
  have h3 : rho - mu 3 < 0 := sub_neg.mpr (hrho.2.trans h23)
  have h4 : rho - mu 4 < 0 :=
    sub_neg.mpr (hrho.2.trans (h23.trans h34))
  have h5 : rho - mu 5 < 0 :=
    sub_neg.mpr (hrho.2.trans (h23.trans (h34.trans h45)))
  have hDJ :
      0 < (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval rho := by
    rw [heval]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg h0 h2) h3) h4) h5
  unfold sixNodeLowerExceptionalEnergySlope
  exact div_pos (mul_pos (by norm_num) hDJ) hCstar

theorem tendsto_sixNodeUpperExceptionalEnergySlope
    {mu : Fin 6 → ℝ} {Cstar sigmaStar : ℝ}
    {sigma : ℕ → ℝ} (hsigma : Tendsto sigma atTop (nhds sigmaStar)) :
    Tendsto (fun n ↦ sixNodeUpperExceptionalEnergySlope
      mu Cstar (sigma n)) atTop
      (nhds (sixNodeUpperExceptionalEnergySlope mu Cstar sigmaStar)) := by
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 4 mu)
  have hDJ : Tendsto (fun n ↦ DJ.eval (sigma n)) atTop
      (nhds (DJ.eval sigmaStar)) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hsigma
  simpa [sixNodeUpperExceptionalEnergySlope, DJ] using
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (-2 : ℝ))
      atTop (nhds (-2))).mul hDJ).div_const Cstar)

theorem tendsto_sixNodeLowerExceptionalEnergySlope
    {mu : Fin 6 → ℝ} {Cstar rhoStar : ℝ}
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds rhoStar)) :
    Tendsto (fun n ↦ sixNodeLowerExceptionalEnergySlope
      mu Cstar (rho n)) atTop
      (nhds (sixNodeLowerExceptionalEnergySlope mu Cstar rhoStar)) := by
  let DJ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum 1 mu)
  have hDJ : Tendsto (fun n ↦ DJ.eval (rho n)) atTop
      (nhds (DJ.eval rhoStar)) :=
    (Polynomial.continuous DJ).continuousAt.tendsto.comp hrho
  simpa [sixNodeLowerExceptionalEnergySlope, DJ] using
    (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ))
      atTop (nhds 2)).mul hDJ).div_const Cstar)

/-- On an upper exceptional tail, the coefficient is
uniformly separated from zero; no abstract `ell` hypothesis is needed. -/
theorem exists_eventually_sixNodeUpperExceptionalEnergySlope_lowerBound
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar : ℝ} (hCstar : 0 < Cstar) {sigma : ℕ → ℝ}
    (hsigma : Tendsto sigma atTop (nhds (mu 4))) :
    ∃ ell0 : ℝ, 0 < ell0 ∧ ∀ᶠ n in atTop,
      ell0 ≤ sixNodeUpperExceptionalEnergySlope mu Cstar (sigma n) := by
  let ellStar := sixNodeUpperExceptionalEnergySlope mu Cstar (mu 4)
  have hellStar : 0 < ellStar := by
    exact sixNodeUpperExceptionalEnergySlope_pos hord hCstar
      ⟨hord.2.2.2.1, le_rfl⟩
  have ht : Tendsto (fun n ↦ sixNodeUpperExceptionalEnergySlope
      mu Cstar (sigma n)) atTop (nhds ellStar) := by
    simpa only [ellStar] using tendsto_sixNodeUpperExceptionalEnergySlope hsigma
  refine ⟨ellStar / 2, div_pos hellStar (by norm_num), ?_⟩
  exact (ht.eventually (eventually_gt_nhds (by linarith))).mono
    fun _ hn ↦ hn.le

/-- Reflected uniform separation of the coefficient. -/
theorem exists_eventually_sixNodeLowerExceptionalEnergySlope_lowerBound
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar : ℝ} (hCstar : 0 < Cstar) {rho : ℕ → ℝ}
    (hrho : Tendsto rho atTop (nhds (mu 1))) :
    ∃ ell0 : ℝ, 0 < ell0 ∧ ∀ᶠ n in atTop,
      ell0 ≤ sixNodeLowerExceptionalEnergySlope mu Cstar (rho n) := by
  let ellStar := sixNodeLowerExceptionalEnergySlope mu Cstar (mu 1)
  have hellStar : 0 < ellStar := by
    exact sixNodeLowerExceptionalEnergySlope_pos hord hCstar
      ⟨le_rfl, hord.2.1⟩
  have ht : Tendsto (fun n ↦ sixNodeLowerExceptionalEnergySlope
      mu Cstar (rho n)) atTop (nhds ellStar) := by
    simpa only [ellStar] using tendsto_sixNodeLowerExceptionalEnergySlope hrho
  refine ⟨ellStar / 2, div_pos hellStar (by norm_num), ?_⟩
  exact (ht.eventually (eventually_gt_nhds (by linarith))).mono
    fun _ hn ↦ hn.le

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalEnergySlope_pos
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    {Cstar : ℝ} (hCstar : 0 < Cstar) (n : ℕ) :
    0 < sixNodeUpperExceptionalEnergySlope mu Cstar (sigma n) := by
  exact sixNodeUpperExceptionalEnergySlope_pos hord hCstar
    ⟨(factorData.root0 n).2.2.1, (factorData.root0 n).2.2.2.le⟩

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalEnergySlope_pos
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      mu w rho sigma rhoReturn sigmaReturn)
    {Cstar : ℝ} (hCstar : 0 < Cstar) (n : ℕ) :
    0 < sixNodeLowerExceptionalEnergySlope mu Cstar (rho n) := by
  exact sixNodeLowerExceptionalEnergySlope_pos hord hCstar
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2⟩

/-- Once the unit has a positive lower bound, boundedness of the
analytic coefficient `f₂` is exactly sufficient for boundedness of
the adapted quotient `kappa = -f₂/ell`. -/
theorem eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_le_div
    {f₂ ell : ℕ → ℝ} {B ell0 : ℝ}
    (hB : 0 ≤ B) (hell0 : 0 < ell0)
    (hf₂ : ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hell : ∀ᶠ n in atTop, ell0 ≤ ell n) :
    ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ B / ell0 := by
  filter_upwards [hf₂, hell] with n hfn helln
  have hellnPos : 0 < ell n := hell0.trans_le helln
  simp only [sixNodeExceptionalAdaptedQuotientKappa, abs_div, abs_neg,
    abs_of_pos hellnPos]
  exact (div_le_div_of_nonneg_right hfn hellnPos.le).trans
    (div_le_div_of_nonneg_left hB hell0 helln)

theorem exists_eventually_upperExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar : ℝ} (hCstar : 0 < Cstar) {sigma f₂ : ℕ → ℝ}
    (hsigma : Tendsto sigma atTop (nhds (mu 4)))
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
        (fun n ↦ sixNodeUpperExceptionalEnergySlope mu Cstar (sigma n)) n| ≤ K := by
  obtain ⟨ell0, hell0, hell⟩ :=
    exists_eventually_sixNodeUpperExceptionalEnergySlope_lowerBound
      hord hCstar hsigma
  obtain ⟨B, hB, hf₂⟩ := hf₂
  refine ⟨B / ell0, div_nonneg hB hell0.le, ?_⟩
  exact eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_le_div
    hB hell0 hf₂ hell

theorem exists_eventually_lowerExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Cstar : ℝ} (hCstar : 0 < Cstar) {rho f₂ : ℕ → ℝ}
    (hrho : Tendsto rho atTop (nhds (mu 1)))
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
        (fun n ↦ sixNodeLowerExceptionalEnergySlope mu Cstar (rho n)) n| ≤ K := by
  obtain ⟨ell0, hell0, hell⟩ :=
    exists_eventually_sixNodeLowerExceptionalEnergySlope_lowerBound
      hord hCstar hrho
  obtain ⟨B, hB, hf₂⟩ := hf₂
  refine ⟨B / ell0, div_nonneg hB hell0.le, ?_⟩
  exact eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_le_div
    hB hell0 hf₂ hell

/-- The source five-face shear and the adapted full-root normal differ by
`o(X_n)` on the upper exceptional face.  This is now a consequence of the
exact affine identity, `a,q=O(X_n)`, endpoint convergence, bounded `kappa`,
and vanishing omitted mass. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalTransverse_sub_adapted_isLittleO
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
    (kappa : ℕ → ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hkappa : ∃ C : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ C) :
    (fun n ↦
      sixNodeUpperExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  obtain ⟨K, hK, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let coefficient : ℕ → ℝ := fun n ↦
    (orderedCompletionSpectrum hlam completion hcard 4 - sigma n) /
      ((orderedCompletionSpectrum hlam completion hcard 4 - rho n) *
        (sigma n - rho n))
  let v := sixNodeUpperExceptionalOmittedMass hlam completion hcard N
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hcoefficient : Tendsto coefficient atTop (nhds 0) := by
    simpa only [coefficient] using
      upperExceptionalPhysicalQ_face_coefficient_tendsto_zero
        hlam completion hcard factorData hsigma
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [v] using factorData.upperExceptionalOmittedMass_tendsto_zero
      hlam hblock completion hcard hsigma
  obtain ⟨Ckappa, hkappaBound⟩ := hkappa
  have hkappaV : Tendsto (fun n ↦ kappa n * v n) atTop (nhds 0) :=
    bdd_le_mul_tendsto_zero' Ckappa hkappaBound hv
  have hA : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalA n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.1
  have hQ : ∀ᶠ n in atTop,
      |factorData.upperExceptionalPhysicalQ n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.2.1
  have hcoefficientA : (fun n ↦
      (-coefficient n) * factorData.upperExceptionalPhysicalA n) =o[atTop]
      X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      (by simpa using hcoefficient.neg) hK.le hX hA
  have hkappaVQ : (fun n ↦
      (-(kappa n * v n)) * factorData.upperExceptionalPhysicalQ n) =o[atTop]
      X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      (by simpa using hkappaV.neg) hK.le hX hQ
  have hadd := hcoefficientA.add hkappaVQ
  apply hadd.congr
  · intro n
    rw [sixNodeUpperExceptionalPhysicalTransverse,
      sixNodeUpperExceptionalAdaptedQ,
      factorData.upperExceptionalPhysicalQ_eq_completionFaceE_add
        hlam completion hcard n]
    dsimp only [coefficient, v]
    ring
  · intro n
    rfl

/-- Reflected `o(X_n)` source/adapted comparison. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalTransverse_sub_adapted_isLittleO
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
    (kappa : ℕ → ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hkappa : ∃ C : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ C) :
    (fun n ↦
      sixNodeLowerExceptionalPhysicalTransverse
          hlam completion hcard N factorData n -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect completion (N + n)) := by
  obtain ⟨K, hK, hcoordinates⟩ :=
    factorData.exists_eventually_abs_exceptionalPhysicalCoordinates_le_energyDefect
      hlam hblock completion hcard
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect completion (N + n)
  let coefficient : ℕ → ℝ := fun n ↦
    (rho n - orderedCompletionSpectrum hlam completion hcard 1) /
      ((sigma n - orderedCompletionSpectrum hlam completion hcard 1) *
        (sigma n - rho n))
  let v := sixNodeLowerExceptionalOmittedMass hlam completion hcard N
  have hX : ∀ᶠ n in atTop, 0 ≤ X n := by
    apply Filter.Eventually.of_forall
    intro n
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto completion.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hcoefficient : Tendsto coefficient atTop (nhds 0) := by
    simpa only [coefficient] using
      lowerExceptionalPhysicalQ_face_coefficient_tendsto_zero
        hlam completion hcard factorData hrho
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [v] using factorData.lowerExceptionalOmittedMass_tendsto_zero
      hlam hblock completion hcard hrho
  obtain ⟨Ckappa, hkappaBound⟩ := hkappa
  have hkappaV : Tendsto (fun n ↦ kappa n * v n) atTop (nhds 0) :=
    bdd_le_mul_tendsto_zero' Ckappa hkappaBound hv
  have hA : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalA n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.2.2.1
  have hQ : ∀ᶠ n in atTop,
      |factorData.lowerExceptionalPhysicalQ n| ≤ K * X n := by
    simpa only [X] using hcoordinates.mono fun _ hn ↦ hn.2.2.2
  have hcoefficientA : (fun n ↦
      (-coefficient n) * factorData.lowerExceptionalPhysicalA n) =o[atTop]
      X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      (by simpa using hcoefficient.neg) hK.le hX hA
  have hkappaVQ : (fun n ↦
      (-(kappa n * v n)) * factorData.lowerExceptionalPhysicalQ n) =o[atTop]
      X :=
    isLittleO_mul_of_tendsto_zero_of_eventually_abs_le
      (by simpa using hkappaV.neg) hK.le hX hQ
  have hadd := hcoefficientA.add hkappaVQ
  apply hadd.congr
  · intro n
    rw [sixNodeLowerExceptionalPhysicalTransverse,
      sixNodeLowerExceptionalAdaptedQ,
      factorData.lowerExceptionalPhysicalQ_eq_completionFaceE_add
        hlam completion hcard n]
    dsimp only [coefficient, v]
    ring
  · intro n
    rfl

end

end ProofProject
