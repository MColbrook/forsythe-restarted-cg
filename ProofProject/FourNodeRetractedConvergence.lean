module

public import ProofProject.FourNodeParameterTail
public import ProofProject.FourNodePerturbedOrientation

@[expose] public section


/-!
# Convergence of a geometrically retracted four-node tail

This module is the final analytic assembly for the exceptional restart-two
face.  Coefficient convergence supplies a vanishing scalar defect.  The two
exact one-block identities then show that both transport multipliers tend to
one and that the return drift has a fixed orientation.  The geometric
pseudo-orbit theorem consequently forces convergence of the four-node
parameter.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1600000

private theorem exists_abs_bound_of_tendsto_real
    {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (nhds a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |f n| ≤ B := by
  have hb := Metric.isBounded_range_of_tendsto f hf
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  have hn := hB (Set.mem_range_self n)
  have hn' : |f n| ≤ B := by
    simpa [Real.dist_eq] using hn
  exact hn'.trans (le_max_left _ _)

private theorem tendsto_zero_of_abs_le_const_mul
    {f g : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C * |g n|)
    (hg : Tendsto g atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero f).mpr
  apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg (f n))
    (Eventually.of_forall hf)
  simpa using (tendsto_const_nhds.mul hg.abs)

/-- The four-node parameter of a regular geometrically perturbed return orbit
converges once its current, one-step, and returned monic quadratics converge
to a positive resonant pair. -/
theorem fourNode_retracted_geometric_alpha_tendsto
    {lam : ι → ℝ} (hlamPos : ∀ i, 0 < lam i)
    (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {v : ℕ → ι → ℝ} {delta energy D theta : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hD : 0 ≤ D) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hv : ∀ n, v n ∈ twoStepTransitionCompact lam delta energy)
    (hGv : ∀ n, twoStepWeightReturn lam (v n) ∈
      twoStepTransitionCompact lam delta energy)
    (hsupport : ∀ n i, i ∉ S → v n i = 0)
    (hpseudo : ∀ n,
      dist (v (n + 1)) (twoStepWeightReturn lam (v n)) ≤ D * theta ^ n)
    {aE bE aO bO h : ℝ}
    (hh : 0 < h)
    (hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h)
    (hcurrent : Tendsto (fun n ↦ twoMonicCoefficients lam (v n))
      atTop (nhds (aE, bE)))
    (hmapped : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (v n)))
      atTop (nhds (aO, bO)))
    (hreturned : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightReturn lam (v n)))
      atTop (nhds (aE, bE))) :
    ∃ a : ℝ, Tendsto (fun n ↦ fourNodeAlpha lam S (v n))
      atTop (nhds a) := by
  let PE := twoStepLimitPolynomial aE bE
  let PO := twoStepLimitPolynomial aO bO
  let K := fourNodeParameterRegion lam S PE
  have hfactor : PE * PO = fourNodeNodal lam S + Polynomial.C h := by
    simpa [PE, PO] using fourNode_limit_factorization hlam hS hprod
  have hPEnode (i : ι) (hi : i ∈ S) : PE.eval (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [show twoStepLimitEval aE bE (lam i) = PE.eval (lam i) by
      simp [PE, twoStepLimitPolynomial_eval], hz, zero_mul] at hp
    linarith
  have hPOnode (i : ι) (hi : i ∈ S) : PO.eval (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [show twoStepLimitEval aO bO (lam i) = PO.eval (lam i) by
      simp [PO, twoStepLimitPolynomial_eval], hz, mul_zero] at hp
    linarith
  have hnodeSame (i : ι) (hi : i ∈ S) :
      0 < PE.eval (lam i) * PO.eval (lam i) := by
    simpa [PE, PO, twoStepLimitPolynomial_eval, hprod i hi] using hh
  have hregions :
      fourNodeParameterRegion lam S PE = fourNodeParameterRegion lam S PO :=
    fourNodeParameterRegion_congr_of_nodewise_same_sign hnodeSame
  obtain ⟨hKcompact, hKbelow, hKabove, heventual⟩ :=
    (by
      simpa [K, PE] using
        eventually_fourNode_retracted_common_parameter_region
          hlam hS hdelta henergy hv hGv hsupport hh hprod
          hcurrent hmapped hreturned)
  obtain ⟨N, hN⟩ := heventual
  let u : ℕ → ι → ℝ := fun n ↦ v (n + N)
  have hu (n : ℕ) : u n ∈ twoStepTransitionCompact lam delta energy :=
    hv (n + N)
  have hGu (n : ℕ) : twoStepWeightReturn lam (u n) ∈
      twoStepTransitionCompact lam delta energy := hGv (n + N)
  have husupport (n : ℕ) (i : ι) (hi : i ∉ S) : u n i = 0 :=
    hsupport (n + N) i hi
  have huK (n : ℕ) : fourNodeAlpha lam S (u n) ∈ K :=
    (hN (n + N) (by omega)).1
  have hTuK (n : ℕ) :
      fourNodeAlpha lam S (twoStepWeightMap lam (u n)) ∈ K :=
    (hN (n + N) (by omega)).2.1
  have hGuK (n : ℕ) :
      fourNodeAlpha lam S (twoStepWeightReturn lam (u n)) ∈ K :=
    (hN (n + N) (by omega)).2.2.1
  have htransport0 (n : ℕ) :
      0 < fourNodeTransportFactor lam S (fourNodeAlpha lam S (u n))
            (twoStepWeightMap lam (u n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
            (twoStepWeightMap lam (u n)) :=
    (hN (n + N) (by omega)).2.2.2.1
  have htransport1 (n : ℕ) :
      0 < fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
            (twoStepWeightReturn lam (u n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightReturn lam (u n)))
            (twoStepWeightReturn lam (u n)) :=
    (hN (n + N) (by omega)).2.2.2.2
  have hL0 (n : ℕ) : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
      (twoStepWeightMap lam (u n)) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt (htransport0 n))).2
  have hL1 (n : ℕ) : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightReturn lam (u n)))
      (twoStepWeightReturn lam (u n)) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt (htransport1 n))).2
  have hexact0 (n : ℕ) := fourNodeWeight_exact_step hlam hS
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hu n).1)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hu n).2)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hGu n).1)
    (husupport n) (hL0 n)
  have hexact1 (n : ℕ) := fourNodeWeight_exact_step hlam hS
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hu n).2)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hGu n).1)
    (isRegularTwoStepWeight_of_mem_regularCompact hlamPos hdelta henergy (hGu n).2)
    (twoStepWeightMap_supported (husupport n)) (hL1 n)
  have hcurrentU : Tendsto (fun n ↦ twoMonicCoefficients lam (u n))
      atTop (nhds (aE, bE)) := by
    simpa [u, Function.comp_def] using
      hcurrent.comp (tendsto_add_atTop_nat N)
  have hmappedU : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightMap lam (u n)))
      atTop (nhds (aO, bO)) := by
    simpa [u, Function.comp_def] using
      hmapped.comp (tendsto_add_atTop_nat N)
  have hreturnedU : Tendsto
      (fun n ↦ twoMonicCoefficients lam (twoStepWeightReturn lam (u n)))
      atTop (nhds (aE, bE)) := by
    simpa [u, Function.comp_def] using
      hreturned.comp (tendsto_add_atTop_nat N)
  have hc0 : Tendsto (fun n ↦ fourNodeWeightDefect lam S (u n))
      atTop (nhds 0) :=
    fourNodeWeightDefect_tendsto_zero_of_coefficient_limits
      hcurrentU hmappedU hfactor
  have hKne : K.Nonempty := ⟨fourNodeAlpha lam S (u 0), huK 0⟩
  obtain ⟨BR, hBR, hRbound⟩ :=
    exists_abs_bound_on_compact_real
      (hKcompact.image (by fun_prop : Continuous (fourNodeNodal lam S).eval))
      (hKne.image (fourNodeNodal lam S).eval)
  have hRbound' (x : ℝ) (hx : x ∈ K) :
      |(fourNodeNodal lam S).eval x| ≤ BR :=
    hRbound _ ⟨x, hx, rfl⟩
  let BA : ℝ := BR / energy
  have hBA : 0 ≤ BA := div_nonneg hBR henergy.le
  have hA0bound (n : ℕ) :
      |fourNodeWeightDriftCoeff lam S (u n)| ≤ BA := by
    rw [fourNodeWeightDriftCoeff, abs_div,
      abs_of_pos (henergy.trans_le (hu n).2.2)]
    calc
      |(fourNodeNodal lam S).eval (fourNodeAlpha lam S (u n))| /
          twoMonicEnergy lam (twoStepWeightMap lam (u n)) ≤
        BR / twoMonicEnergy lam (twoStepWeightMap lam (u n)) :=
          div_le_div_of_nonneg_right (hRbound' _ (huK n))
            (henergy.trans_le (hu n).2.2).le
      _ ≤ BR / energy :=
        div_le_div_of_nonneg_left hBR henergy (hu n).2.2
  have hA1bound (n : ℕ) :
      |fourNodeWeightDriftCoeff lam S (twoStepWeightMap lam (u n))| ≤ BA := by
    rw [fourNodeWeightDriftCoeff]
    change |(fourNodeNodal lam S).eval
      (fourNodeAlpha lam S (twoStepWeightMap lam (u n))) /
        twoMonicEnergy lam (twoStepWeightReturn lam (u n))| ≤ BA
    rw [abs_div, abs_of_pos (henergy.trans_le (hGu n).1.2)]
    calc
      |(fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (twoStepWeightMap lam (u n)))| /
          twoMonicEnergy lam (twoStepWeightReturn lam (u n)) ≤
        BR / twoMonicEnergy lam (twoStepWeightReturn lam (u n)) :=
          div_le_div_of_nonneg_right (hRbound' _ (hTuK n))
            (henergy.trans_le (hGu n).1.2).le
      _ ≤ BR / energy :=
        div_le_div_of_nonneg_left hBR henergy (hGu n).1.2
  have halpha0 : Tendsto (fun n ↦
      fourNodeAlpha lam S (twoStepWeightMap lam (u n)) -
        fourNodeAlpha lam S (u n)) atTop (nhds 0) := by
    apply tendsto_zero_of_abs_le_const_mul hBA
      (g := fun n ↦ fourNodeWeightDefect lam S (u n))
    · intro n
      rw [(hexact0 n).2, abs_mul]
      exact mul_le_mul_of_nonneg_right (hA0bound n) (abs_nonneg _)
    · exact hc0
  have hmappedU_fst : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (twoStepWeightMap lam (u n)))
      atTop (nhds aO) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_fst.tendsto (aO, bO)).comp hmappedU
  have hmappedU_snd : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (twoStepWeightMap lam (u n)))
      atTop (nhds bO) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_snd.tendsto (aO, bO)).comp hmappedU
  have hPEneK (x : ℝ) (hx : x ∈ K) :
      fourNodeLimitTransportFactor lam S x aO bO ≠ 0 := by
    rw [fourNodeLimitTransportFactor_eq_other_eval hfactor]
    apply fourNode_other_factor_ne_zero_on_parameterRegion
      (P := PO) hlam hS hh
      (fun i hi ↦ by
        simpa [PO, twoStepLimitPolynomial_eval, mul_comm] using hprod i hi)
    rw [← hregions]
    exact hx
  have hM0 : Tendsto
      (fun n ↦ fourNodeWeightMultiplier lam S (u n))
      atTop (nhds 1) := by
    have ht := fourNode_transport_ratio_tendsto_one
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ fourNodeAlpha lam S (u n))
      (b := fun n ↦ fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (twoStepWeightMap lam (u n)))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (twoStepWeightMap lam (u n)))
      hKcompact huK hTuK hmappedU_fst hmappedU_snd hPEneK
      (by simpa only [neg_sub, neg_zero] using halpha0.neg)
    simpa [fourNodeWeightMultiplier, fourNodeTransportFactor,
      fourNodeLimitTransportFactor] using ht
  have hc1 : Tendsto
      (fun n ↦ fourNodeWeightDefect lam S (twoStepWeightMap lam (u n)))
      atTop (nhds 0) := by
    have ht := hM0.mul hc0
    convert ht using 1
    · ext n
      exact (hexact0 n).1
    · norm_num
  have halpha1 : Tendsto (fun n ↦
      fourNodeAlpha lam S (twoStepWeightReturn lam (u n)) -
        fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
      atTop (nhds 0) := by
    apply tendsto_zero_of_abs_le_const_mul hBA
      (g := fun n ↦ fourNodeWeightDefect lam S (twoStepWeightMap lam (u n)))
    · intro n
      rw [twoStepWeightReturn, (hexact1 n).2, abs_mul]
      exact mul_le_mul_of_nonneg_right (hA1bound n) (abs_nonneg _)
    · exact hc1
  have hreturnedU_fst : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (twoStepWeightReturn lam (u n)))
      atTop (nhds aE) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_fst.tendsto (aE, bE)).comp hreturnedU
  have hreturnedU_snd : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (twoStepWeightReturn lam (u n)))
      atTop (nhds bE) := by
    simpa [twoMonicCoefficients, Function.comp_def] using
      (continuous_snd.tendsto (aE, bE)).comp hreturnedU
  have hPOneK (x : ℝ) (hx : x ∈ K) :
      fourNodeLimitTransportFactor lam S x aE bE ≠ 0 := by
    have hfactorSwap : PO * PE = fourNodeNodal lam S + Polynomial.C h := by
      simpa [mul_comm] using hfactor
    rw [fourNodeLimitTransportFactor_eq_other_eval hfactorSwap]
    exact fourNode_other_factor_ne_zero_on_parameterRegion
      (P := PE) hlam hS hh
      (fun i hi ↦ by
        simpa [PE, twoStepLimitPolynomial_eval] using hprod i hi) hx
  have hM1 : Tendsto
      (fun n ↦ fourNodeWeightMultiplier lam S (twoStepWeightMap lam (u n)))
      atTop (nhds 1) := by
    have ht := fourNode_transport_ratio_tendsto_one
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ fourNodeAlpha lam S (twoStepWeightMap lam (u n)))
      (b := fun n ↦ fourNodeAlpha lam S (twoStepWeightReturn lam (u n)))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (twoStepWeightReturn lam (u n)))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (twoStepWeightReturn lam (u n)))
      hKcompact hTuK hGuK hreturnedU_fst hreturnedU_snd hPOneK
      (by simpa only [neg_sub, neg_zero] using halpha1.neg)
    simpa [twoStepWeightReturn, fourNodeWeightMultiplier, fourNodeTransportFactor,
      fourNodeLimitTransportFactor] using ht
  have hMreturn : Tendsto
      (fun n ↦ fourNodeWeightReturnMultiplier lam S (u n))
      atTop (nhds 1) := by
    simpa [fourNodeWeightReturnMultiplier] using hM1.mul hM0
  obtain ⟨BM, hBM, hMbound⟩ := exists_abs_bound_of_tendsto_real hM0
  let B : ℝ := BA + BM * BA
  have hB : 0 ≤ B := add_nonneg hBA (mul_nonneg hBM hBA)
  have hAbound (n : ℕ) :
      |fourNodeWeightReturnDriftCoeff lam S (u n)| ≤ B := by
    calc
      |fourNodeWeightReturnDriftCoeff lam S (u n)| ≤
          |fourNodeWeightDriftCoeff lam S (u n)| +
            |fourNodeWeightMultiplier lam S (u n)| *
              |fourNodeWeightDriftCoeff lam S (twoStepWeightMap lam (u n))| := by
        simpa only [fourNodeWeightReturnDriftCoeff, abs_mul] using
          abs_add_le (fourNodeWeightDriftCoeff lam S (u n))
            (fourNodeWeightMultiplier lam S (u n) *
              fourNodeWeightDriftCoeff lam S (twoStepWeightMap lam (u n)))
      _ ≤ BA + BM * BA := by
        gcongr
        · exact hA0bound n
        · exact hMbound n
        · exact hA1bound n
      _ = B := rfl
  let orient : ℝ :=
    ∏ i ∈ S, (Lagrange.nodalWeight S lam i * PE.eval (lam i))
  have horient_ne : orient ≠ 0 := by
    dsimp [orient]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact mul_ne_zero (Lagrange.nodalWeight_ne_zero hlam.injOn hi)
      (hPEnode i hi)
  have hM0pos (n : ℕ) : 0 < fourNodeWeightMultiplier lam S (u n) := by
    dsimp [fourNodeWeightMultiplier]
    exact div_pos_iff.mpr (mul_pos_iff.mp (htransport0 n))
  have hAsign :
      (∀ n, 0 ≤ fourNodeWeightReturnDriftCoeff lam S (u n)) ∨
      (∀ n, fourNodeWeightReturnDriftCoeff lam S (u n) ≤ 0) := by
    rcases lt_or_gt_of_ne horient_ne with horientNeg | horientPos
    · right
      intro n
      have hs0 := fourNode_nodal_eval_mul_factorProduct_nonneg hS (huK n)
      have hs1 := fourNode_nodal_eval_mul_factorProduct_nonneg hS (hTuK n)
      change 0 ≤ (fourNodeNodal lam S).eval
        (fourNodeAlpha lam S (u n)) * orient at hs0
      change 0 ≤ (fourNodeNodal lam S).eval
        (fourNodeAlpha lam S (twoStepWeightMap lam (u n))) * orient at hs1
      have hR0 : (fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (u n)) ≤ 0 := by nlinarith
      have hR1 : (fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (twoStepWeightMap lam (u n))) ≤ 0 := by nlinarith
      have hA0 : fourNodeWeightDriftCoeff lam S (u n) ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg hR0
          (henergy.trans_le (hu n).2.2).le
      have hA1 : fourNodeWeightDriftCoeff lam S
          (twoStepWeightMap lam (u n)) ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg hR1
          (henergy.trans_le (hGu n).1.2).le
      dsimp [fourNodeWeightReturnDriftCoeff]
      exact add_nonpos hA0
        (mul_nonpos_of_nonneg_of_nonpos (hM0pos n).le hA1)
    · left
      intro n
      have hs0 := fourNode_nodal_eval_mul_factorProduct_nonneg hS (huK n)
      have hs1 := fourNode_nodal_eval_mul_factorProduct_nonneg hS (hTuK n)
      change 0 ≤ (fourNodeNodal lam S).eval
        (fourNodeAlpha lam S (u n)) * orient at hs0
      change 0 ≤ (fourNodeNodal lam S).eval
        (fourNodeAlpha lam S (twoStepWeightMap lam (u n))) * orient at hs1
      have hR0 : 0 ≤ (fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (u n)) := by nlinarith
      have hR1 : 0 ≤ (fourNodeNodal lam S).eval
          (fourNodeAlpha lam S (twoStepWeightMap lam (u n))) := by nlinarith
      have hA0 : 0 ≤ fourNodeWeightDriftCoeff lam S (u n) :=
        div_nonneg hR0 (henergy.trans_le (hu n).2.2).le
      have hA1 : 0 ≤ fourNodeWeightDriftCoeff lam S
          (twoStepWeightMap lam (u n)) :=
        div_nonneg hR1 (henergy.trans_le (hGu n).1.2).le
      dsimp [fourNodeWeightReturnDriftCoeff]
      exact add_nonneg hA0 (mul_nonneg (hM0pos n).le hA1)
  have hbelow : BddBelow
      (Set.range (fun n ↦ fourNodeAlpha lam S (u n))) := by
    obtain ⟨lo, hlo⟩ := hKbelow
    exact ⟨lo, fun _ ⟨n, hn⟩ ↦ hn ▸ hlo (huK n)⟩
  have habove : BddAbove
      (Set.range (fun n ↦ fourNodeAlpha lam S (u n))) := by
    obtain ⟨hi, hhi⟩ := hKabove
    exact ⟨hi, fun _ ⟨n, hn⟩ ↦ hn ▸ hhi (huK n)⟩
  let Dshift : ℝ := D * theta ^ N
  have hDshift : 0 ≤ Dshift := mul_nonneg hD (pow_nonneg htheta0 N)
  have hpseudoU (n : ℕ) :
      dist (u (n + 1)) (twoStepWeightReturn lam (u n)) ≤
        Dshift * theta ^ n := by
    have hp := hpseudo (n + N)
    simpa [u, Dshift, pow_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, mul_assoc, mul_comm, mul_left_comm] using hp
  obtain ⟨a, ha⟩ := fourNodeWeightPseudoOrbit_alpha_tendsto
    hlamPos hlam hS hdelta henergy hDshift htheta0 htheta1 hB
    hu hGu husupport hL0 hL1 hpseudoU hbelow habove
    hMreturn hAbound hAsign
  exact ⟨a, (tendsto_add_atTop_iff_nat N).mp (by
    simpa [u, Nat.add_comm] using ha)⟩

end

end ProofProject
