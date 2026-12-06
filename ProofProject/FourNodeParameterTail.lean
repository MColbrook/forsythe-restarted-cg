module

public import ProofProject.FourNodeMultiplierAsymptotics

@[expose] public section


/-!
# A common parameter region for the retracted four-node tail

The current, one-step, and returned retracted weights eventually use the same
closed four-node parameter interval.  On that interval the two transport
denominators occur in positive products, uniformly covering endpoint cycles.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

theorem eventually_fourNode_retracted_common_parameter_region
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {v : ℕ → ι → ℝ} {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hv : ∀ n, v n ∈ twoStepTransitionCompact lam delta energy)
    (hGv : ∀ n, twoStepWeightReturn lam (v n) ∈
      twoStepTransitionCompact lam delta energy)
    (hsupport : ∀ n i, i ∉ S → v n i = 0)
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
    let K := fourNodeParameterRegion lam S (twoStepLimitPolynomial aE bE)
    IsCompact K ∧ BddBelow K ∧ BddAbove K ∧
      ∀ᶠ n in atTop,
        fourNodeAlpha lam S (v n) ∈ K ∧
        fourNodeAlpha lam S (twoStepWeightMap lam (v n)) ∈ K ∧
        fourNodeAlpha lam S (twoStepWeightReturn lam (v n)) ∈ K ∧
        0 < fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (v n))
            (twoStepWeightMap lam (v n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
            (twoStepWeightMap lam (v n)) ∧
        0 < fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
            (twoStepWeightReturn lam (v n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightReturn lam (v n)))
            (twoStepWeightReturn lam (v n)) := by
  let PE := twoStepLimitPolynomial aE bE
  let PO := twoStepLimitPolynomial aO bO
  let K := fourNodeParameterRegion lam S PE
  have hPEne (i : ι) (hi : i ∈ S) : twoStepLimitEval aE bE (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [hz, zero_mul] at hp
    linarith
  have hPOne (i : ι) (hi : i ∈ S) : twoStepLimitEval aO bO (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [hz, mul_zero] at hp
    linarith
  have hnodeSame (i : ι) (hi : i ∈ S) :
      0 < PE.eval (lam i) * PO.eval (lam i) := by
    simpa [PE, PO, twoStepLimitPolynomial_eval, hprod i hi] using hh
  have hregions :
      fourNodeParameterRegion lam S PE = fourNodeParameterRegion lam S PO :=
    fourNodeParameterRegion_congr_of_nodewise_same_sign hnodeSame
  have hKbdd : BddBelow K ∧ BddAbove K := by
    simpa [K, PE] using fourNodeParameterRegion_bdd hlam hS hPEne
  have hKcompact : IsCompact K := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨isClosed_fourNodeParameterRegion lam S PE,
      isBounded_iff_bddBelow_bddAbove.mpr hKbdd⟩
  have hevalV (i : ι) :=
    tendsto_twoMonicEval_of_twoMonicCoefficients hcurrent (t := lam i)
  have hevalTv (i : ι) :=
    tendsto_twoMonicEval_of_twoMonicCoefficients hmapped (t := lam i)
  have hevalGv (i : ι) :=
    tendsto_twoMonicEval_of_twoMonicCoefficients hreturned (t := lam i)
  have hsignV : ∀ᶠ n in atTop, ∀ i ∈ S,
      0 < twoMonicEval lam (v n) (lam i) * PE.eval (lam i) := by
    apply (S.eventually_all).2
    intro i hi
    have ht := (hevalV i).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ PE.eval (lam i))
        atTop (nhds (PE.eval (lam i))))
    apply ht.eventually
    have hsquare : 0 < twoStepLimitEval aE bE (lam i) ^ 2 :=
      sq_pos_of_ne_zero (hPEne i hi)
    simpa [PE, twoStepLimitPolynomial_eval, pow_two] using
      eventually_gt_nhds hsquare
  have hsignTv : ∀ᶠ n in atTop, ∀ i ∈ S,
      0 < twoMonicEval lam (twoStepWeightMap lam (v n)) (lam i) *
        PO.eval (lam i) := by
    apply (S.eventually_all).2
    intro i hi
    have ht := (hevalTv i).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ PO.eval (lam i))
        atTop (nhds (PO.eval (lam i))))
    apply ht.eventually
    have hsquare : 0 < twoStepLimitEval aO bO (lam i) ^ 2 :=
      sq_pos_of_ne_zero (hPOne i hi)
    simpa [PO, twoStepLimitPolynomial_eval, pow_two] using
      eventually_gt_nhds hsquare
  have hsignGv : ∀ᶠ n in atTop, ∀ i ∈ S,
      0 < twoMonicEval lam (twoStepWeightReturn lam (v n)) (lam i) *
        PE.eval (lam i) := by
    apply (S.eventually_all).2
    intro i hi
    have ht := (hevalGv i).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ PE.eval (lam i))
        atTop (nhds (PE.eval (lam i))))
    apply ht.eventually
    have hsquare : 0 < twoStepLimitEval aE bE (lam i) ^ 2 :=
      sq_pos_of_ne_zero (hPEne i hi)
    simpa [PE, twoStepLimitPolynomial_eval, pow_two] using
      eventually_gt_nhds hsquare
  have hparamV : ∀ᶠ n in atTop, fourNodeAlpha lam S (v n) ∈ K := by
    filter_upwards [hsignV] with n hn
    exact fourNodeAlpha_mem_parameterRegion hlam hS (hsupport n)
      (hv n).1.1.1.1
      (twoStepRegularCompact_det_ne hdelta (hv n).1)
      (henergy.trans_le (hv n).1.2) hn
  have hparamTv : ∀ᶠ n in atTop,
      fourNodeAlpha lam S (twoStepWeightMap lam (v n)) ∈ K := by
    filter_upwards [hsignTv] with n hn
    change fourNodeAlpha lam S (twoStepWeightMap lam (v n)) ∈
      fourNodeParameterRegion lam S PE
    rw [hregions]
    exact fourNodeAlpha_mem_parameterRegion hlam hS
      (twoStepWeightMap_supported (hsupport n))
      (hv n).2.1.1.1
      (twoStepRegularCompact_det_ne hdelta (hv n).2)
      (henergy.trans_le (hv n).2.2) hn
  have hparamGv : ∀ᶠ n in atTop,
      fourNodeAlpha lam S (twoStepWeightReturn lam (v n)) ∈ K := by
    filter_upwards [hsignGv] with n hn
    exact fourNodeAlpha_mem_parameterRegion hlam hS
      (by
        simpa [twoStepWeightReturn] using
          twoStepWeightMap_supported (lam := lam)
            (twoStepWeightMap_supported (lam := lam) (hsupport n)))
      (hGv n).1.1.1.1
      (twoStepRegularCompact_det_ne hdelta (hGv n).1)
      (henergy.trans_le (hGv n).1.2) hn
  have hfactor := fourNode_limit_factorization hlam hS hprod
  have hsamePE (x : ℝ) (hx : x ∈ K) (z : ℝ) (hz : z ∈ K) :
      0 < twoStepLimitEval aE bE x * twoStepLimitEval aE bE z := by
    apply fourNode_other_factor_same_sign_on_parameterRegion
      (P := PO) hlam hS hh
      (fun i hi ↦ by
        simpa [PO, twoStepLimitPolynomial_eval, mul_comm] using hprod i hi)
    · rw [← hregions]
      exact hx
    · rw [← hregions]
      exact hz
  have hsamePO (x : ℝ) (hx : x ∈ K) (z : ℝ) (hz : z ∈ K) :
      0 < twoStepLimitEval aO bO x * twoStepLimitEval aO bO z := by
    exact fourNode_other_factor_same_sign_on_parameterRegion
      (P := PE) hlam hS hh
      (fun i hi ↦ by
        simpa [PE, twoStepLimitPolynomial_eval] using hprod i hi)
      hx hz
  have htransport1 : ∀ᶠ n in atTop,
      0 < fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (v n)) (twoStepWeightMap lam (v n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
            (twoStepWeightMap lam (v n)) := by
    have ht := eventually_fourNodeTransportFactor_product_pos
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ fourNodeAlpha lam S (v n))
      (b := fun n ↦ fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (twoStepWeightMap lam (v n)))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (twoStepWeightMap lam (v n)))
      hKcompact hparamV hparamTv
      (by
        simpa [twoMonicCoefficients, Function.comp_def] using
          (continuous_fst.tendsto (aO, bO)).comp hmapped)
      (by
        simpa [twoMonicCoefficients, Function.comp_def] using
          (continuous_snd.tendsto (aO, bO)).comp hmapped)
      (fun x hx z hz ↦ by
        rw [fourNodeLimitTransportFactor_eq_other_eval hfactor,
          fourNodeLimitTransportFactor_eq_other_eval hfactor]
        exact hsamePE x hx z hz)
    simpa [fourNodeTransportFactor, fourNodeLimitTransportFactor] using ht
  have htransport2 : ∀ᶠ n in atTop,
      0 < fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
            (twoStepWeightReturn lam (v n)) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightReturn lam (v n)))
            (twoStepWeightReturn lam (v n)) := by
    have hfactorSwap :
        twoStepLimitPolynomial aO bO * twoStepLimitPolynomial aE bE =
          fourNodeNodal lam S + Polynomial.C h := by
      simpa [mul_comm] using hfactor
    have ht := eventually_fourNodeTransportFactor_product_pos
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ fourNodeAlpha lam S (twoStepWeightMap lam (v n)))
      (b := fun n ↦ fourNodeAlpha lam S (twoStepWeightReturn lam (v n)))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (twoStepWeightReturn lam (v n)))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (twoStepWeightReturn lam (v n)))
      hKcompact hparamTv hparamGv
      (by
        simpa [twoMonicCoefficients, Function.comp_def] using
          (continuous_fst.tendsto (aE, bE)).comp hreturned)
      (by
        simpa [twoMonicCoefficients, Function.comp_def] using
          (continuous_snd.tendsto (aE, bE)).comp hreturned)
      (fun x hx z hz ↦ by
        rw [fourNodeLimitTransportFactor_eq_other_eval hfactorSwap,
          fourNodeLimitTransportFactor_eq_other_eval hfactorSwap]
        exact hsamePO x hx z hz)
    simpa [fourNodeTransportFactor, fourNodeLimitTransportFactor] using ht
  refine ⟨hKcompact, hKbdd.1, hKbdd.2, ?_⟩
  filter_upwards [hparamV, hparamTv, hparamGv, htransport1, htransport2] with
      n hvK hTvK hGvK hL1 hL2
  exact ⟨hvK, hTvK, hGvK, hL1, hL2⟩

end

end ProofProject
