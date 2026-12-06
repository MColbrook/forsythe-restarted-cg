module

public import ProofProject.FourNodeLimit
public import ProofProject.TwoStepWeightRecovery

@[expose] public section


/-!
# Convergence on an exact resonant four-node face
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

theorem twoStepOrbit_fourFace_alpha_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hout : ∀ k i, i ∉ S → spectralWeight (y k) i = 0)
    {aE bE aO bO h : ℝ}
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (hh : 0 < h)
    (hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h) :
    ∃ alphaStar : ℝ,
      Tendsto
        (fun k ↦ fourNodeAlpha lam S (spectralWeight (y k)))
        atTop (nhds alphaStar) := by
  let PE := twoStepLimitPolynomial aE bE
  let PO := twoStepLimitPolynomial aO bO
  let K := fourNodeParameterRegion lam S PE
  let alpha : ℕ → ℝ := fun k ↦ fourNodeAlpha lam S (spectralWeight (y k))
  let defect : ℕ → ℝ := fun k ↦ fourNodeDefectCoeff lam S (y k) (y (k + 1))
  have hPEnode (i : ι) (hi : i ∈ S) : twoStepLimitEval aE bE (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i hi
    rw [hz, zero_mul] at hp
    linarith
  have hPOnode (i : ι) (hi : i ∈ S) : twoStepLimitEval aO bO (lam i) ≠ 0 := by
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
    simpa [K, PE] using fourNodeParameterRegion_bdd hlam hS hPEnode
  have hKcompact : IsCompact K := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨isClosed_fourNodeParameterRegion lam S PE,
      isBounded_iff_bddBelow_bddAbove.mpr hKbdd⟩
  have hevalEven (i : ι) : Tendsto
      (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n))) (lam i))
      atTop (nhds (twoStepLimitEval aE bE (lam i))) :=
    tendsto_twoMonicEval_of_coefficients haE hbE (lam i)
  have hevalOdd (i : ι) : Tendsto
      (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n + 1))) (lam i))
      atTop (nhds (twoStepLimitEval aO bO (lam i))) :=
    tendsto_twoMonicEval_of_coefficients haO hbO (lam i)
  have hevenSigns : ∀ᶠ n in atTop, ∀ i ∈ S,
      0 < twoMonicEval lam (spectralWeight (y (2 * n))) (lam i) *
        PE.eval (lam i) := by
    apply (S.eventually_all).2
    intro i hi
    have hlim : 0 < twoStepLimitEval aE bE (lam i) ^ 2 :=
      sq_pos_of_ne_zero (hPEnode i hi)
    have ht := (hevalEven i).mul
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ PE.eval (lam i)) atTop (nhds (PE.eval (lam i))))
    apply ht.eventually
    simpa [PE, twoStepLimitPolynomial_eval, pow_two] using eventually_gt_nhds hlim
  have hoddSigns : ∀ᶠ n in atTop, ∀ i ∈ S,
      0 < twoMonicEval lam (spectralWeight (y (2 * n + 1))) (lam i) *
        PE.eval (lam i) := by
    apply (S.eventually_all).2
    intro i hi
    have hlim : 0 < twoStepLimitEval aO bO (lam i) *
        twoStepLimitEval aE bE (lam i) := by
      rw [mul_comm, hprod i hi]
      exact hh
    have ht := (hevalOdd i).mul
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ PE.eval (lam i)) atTop (nhds (PE.eval (lam i))))
    apply ht.eventually
    simpa [PE, twoStepLimitPolynomial_eval] using eventually_gt_nhds hlim
  have hevenRegion : ∀ᶠ n in atTop, alpha (2 * n) ∈ K := by
    filter_upwards [hevenSigns] with n hn
    have hb := hblock (2 * n)
    exact fourNodeAlpha_mem_parameterRegion hlam hS (hout (2 * n))
      (fun i ↦ sq_nonneg _) hb.2.1 hb.2.2.2.1 hn
  have hoddRegion : ∀ᶠ n in atTop, alpha (2 * n + 1) ∈ K := by
    filter_upwards [hoddSigns] with n hn
    have hb := hblock (2 * n + 1)
    exact fourNodeAlpha_mem_parameterRegion hlam hS (hout (2 * n + 1))
      (fun i ↦ sq_nonneg _) hb.2.1 hb.2.2.2.1 hn
  have hallRegion : ∀ᶠ k in atTop, alpha k ∈ K :=
    eventually_atTop_of_even_odd hevenRegion hoddRegion
  have hfactor : PE * PO = fourNodeNodal lam S + Polynomial.C h := by
    simpa [PE, PO] using fourNode_limit_factorization hlam hS hprod
  have hprodPE : ∀ i ∈ S,
      PE.eval (lam i) * twoStepLimitEval aO bO (lam i) = h := by
    intro i hi
    simpa [PE, twoStepLimitPolynomial_eval] using hprod i hi
  have hsamePO (x : ℝ) (hx : x ∈ K) (z : ℝ) (hz : z ∈ K) :
      0 < twoStepLimitEval aO bO x * twoStepLimitEval aO bO z := by
    exact fourNode_other_factor_same_sign_on_parameterRegion
      (P := PE) hlam hS hh hprodPE hx hz
  have hprodSwap : ∀ i ∈ S,
      PO.eval (lam i) * twoStepLimitEval aE bE (lam i) = h := by
    intro i hi
    simpa [PO, twoStepLimitPolynomial_eval, mul_comm] using hprod i hi
  have hsamePE (x : ℝ) (hx : x ∈ K) (z : ℝ) (hz : z ∈ K) :
      0 < twoStepLimitEval aE bE x * twoStepLimitEval aE bE z := by
    apply fourNode_other_factor_same_sign_on_parameterRegion
      (P := PO) hlam hS hh hprodSwap
    · rw [← hregions]
      exact hx
    · rw [← hregions]
      exact hz
  have htransportEven : ∀ᶠ n in atTop,
      0 < fourNodeTransportFactor lam S (alpha (2 * n))
            (spectralWeight (y (2 * n + 1))) *
          fourNodeTransportFactor lam S (alpha (2 * n + 1))
            (spectralWeight (y (2 * n + 1))) := by
    have ht := eventually_fourNodeTransportFactor_product_pos
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ alpha (2 * n))
      (b := fun n ↦ alpha (2 * n + 1))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      hKcompact hevenRegion hoddRegion haO hbO (fun x hx z hz ↦ by
        rw [fourNodeLimitTransportFactor_eq_other_eval hfactor]
        rw [fourNodeLimitTransportFactor_eq_other_eval hfactor]
        exact hsamePE x hx z hz)
    simpa [fourNodeTransportFactor, fourNodeLimitTransportFactor] using ht
  have haEshift : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 2))))
      atTop (nhds aE) := by
    convert haE.comp (tendsto_add_atTop_nat 1) using 1
    ext n
    congr 3
  have hbEshift : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 2))))
      atTop (nhds bE) := by
    convert hbE.comp (tendsto_add_atTop_nat 1) using 1
    ext n
    congr 3
  have hevenRegionShift : ∀ᶠ n in atTop, alpha (2 * n + 2) ∈ K := by
    have ht := (tendsto_add_atTop_nat 1).eventually hevenRegion
    simpa [Nat.mul_add] using ht
  have htransportOdd : ∀ᶠ n in atTop,
      0 < fourNodeTransportFactor lam S (alpha (2 * n + 1))
            (spectralWeight (y (2 * n + 2))) *
          fourNodeTransportFactor lam S (alpha (2 * n + 2))
            (spectralWeight (y (2 * n + 2))) := by
    have ht := eventually_fourNodeTransportFactor_product_pos
      (lam := lam) (S := S) (K := K)
      (a := fun n ↦ alpha (2 * n + 1))
      (b := fun n ↦ alpha (2 * n + 2))
      (p₁ := fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 2))))
      (p₀ := fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 2))))
      hKcompact hoddRegion hevenRegionShift haEshift hbEshift (fun x hx z hz ↦ by
        rw [fourNodeLimitTransportFactor_eq_other_eval
          (by simpa [mul_comm] using hfactor)]
        rw [fourNodeLimitTransportFactor_eq_other_eval
          (by simpa [mul_comm] using hfactor)]
        exact hsamePO x hx z hz)
    simpa [fourNodeTransportFactor, fourNodeLimitTransportFactor] using ht
  have hallTransport : ∀ᶠ k in atTop,
      0 < fourNodeTransportFactor lam S (alpha k) (spectralWeight (y (k + 1))) *
          fourNodeTransportFactor lam S (alpha (k + 1)) (spectralWeight (y (k + 1))) := by
    apply eventually_atTop_of_even_odd htransportEven
    simpa [Nat.add_assoc] using htransportOdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hallRegion.and hallTransport)
  have hNregion (k : ℕ) (hk : N ≤ k) : alpha k ∈ K := (hN k hk).1
  have hNtransport (k : ℕ) (hk : N ≤ k) :
      0 < fourNodeTransportFactor lam S (alpha k) (spectralWeight (y (k + 1))) *
        fourNodeTransportFactor lam S (alpha (k + 1))
          (spectralWeight (y (k + 1))) := (hN k hk).2
  let M : ℕ → ℝ := fun k ↦
    fourNodeTransportFactor lam S (alpha k) (spectralWeight (y (k + 1))) /
      fourNodeTransportFactor lam S (alpha (k + 1)) (spectralWeight (y (k + 1)))
  let A : ℕ → ℝ := fun k ↦
    (fourNodeNodal lam S).eval (alpha k) /
      twoMonicEnergy lam (spectralWeight (y (k + 1)))
  have hrec (k : ℕ) (hk : N ≤ k) : defect (k + 1) = M k * defect k := by
    have ht := fourNode_sign_transport hlam hS (hout k) (hout (k + 1))
      (hout (k + 2)) (hblock k) (hblock (k + 1)) (hblock (k + 2))
    dsimp [defect, M, alpha]
    have hp := hNtransport k hk
    have hL : fourNodeTransportFactor lam S
        (fourNodeAlpha lam S (spectralWeight (y (k + 1))))
        (spectralWeight (y (k + 1))) ≠ 0 :=
      (mul_ne_zero_iff.mp (ne_of_gt hp)).2
    calc
      fourNodeDefectCoeff lam S (y (k + 1)) (y (k + 1 + 1)) =
          (fourNodeDefectCoeff lam S (y k) (y (k + 1)) *
            fourNodeTransportFactor lam S
              (fourNodeAlpha lam S (spectralWeight (y k)))
              (spectralWeight (y (k + 1)))) /
            fourNodeTransportFactor lam S
              (fourNodeAlpha lam S (spectralWeight (y (k + 1))))
              (spectralWeight (y (k + 1))) := by
        apply (eq_div_iff hL).2
        simpa [Nat.add_assoc] using ht
      _ = (fourNodeTransportFactor lam S
              (fourNodeAlpha lam S (spectralWeight (y k)))
              (spectralWeight (y (k + 1))) /
            fourNodeTransportFactor lam S
              (fourNodeAlpha lam S (spectralWeight (y (k + 1))))
              (spectralWeight (y (k + 1)))) *
            fourNodeDefectCoeff lam S (y k) (y (k + 1)) := by ring
  have hdrift (k : ℕ) : alpha (k + 1) - alpha k = A k * defect k := by
    have ht := fourNode_alpha_drift hlam hS (hout k) (hout (k + 1))
      (hblock k) (hblock (k + 1))
    convert ht using 1 <;> simp [alpha, defect, A] <;> ring
  let alphaShift : ℕ → ℝ := fun n ↦ alpha (n + N)
  let defectShift : ℕ → ℝ := fun n ↦ defect (n + N)
  let MShift : ℕ → ℝ := fun n ↦ M (n + N)
  let AShift : ℕ → ℝ := fun n ↦ A (n + N)
  have hMShift (n : ℕ) : 0 < MShift n := by
    have hp := hNtransport (n + N) (by omega)
    dsimp [MShift, M]
    exact div_pos_iff.mpr (mul_pos_iff.mp hp)
  have hrecShift (n : ℕ) : defectShift (n + 1) = MShift n * defectShift n := by
    simpa [defectShift, MShift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hrec (n + N) (by omega)
  have hdriftShift (n : ℕ) :
      alphaShift (n + 1) - alphaShift n = AShift n * defectShift n := by
    simpa [alphaShift, AShift, defectShift, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hdrift (n + N)
  let orient : ℝ :=
    ∏ i ∈ S, (Lagrange.nodalWeight S lam i * PE.eval (lam i))
  have horient_ne : orient ≠ 0 := by
    dsimp [orient]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact mul_ne_zero (Lagrange.nodalWeight_ne_zero hlam.injOn hi) (by
      simpa [PE, twoStepLimitPolynomial_eval] using hPEnode i hi)
  have hAsign : (∀ n, 0 ≤ AShift n) ∨ (∀ n, AShift n ≤ 0) := by
    rcases lt_or_gt_of_ne horient_ne with ho | ho
    · right
      intro n
      have hparam := hNregion (n + N) (by omega)
      have hs := fourNode_nodal_eval_mul_factorProduct_nonneg hS hparam
      have hHpos := (hblock (n + N + 1)).2.2.2.1
      change 0 ≤ (fourNodeNodal lam S).eval (alpha (n + N)) * orient at hs
      have hRnonpos : (fourNodeNodal lam S).eval (alpha (n + N)) ≤ 0 :=
        by nlinarith
      dsimp [AShift, A]
      exact div_nonpos_of_nonpos_of_nonneg hRnonpos hHpos.le
    · left
      intro n
      have hparam := hNregion (n + N) (by omega)
      have hs := fourNode_nodal_eval_mul_factorProduct_nonneg hS hparam
      have hHpos := (hblock (n + N + 1)).2.2.2.1
      change 0 ≤ (fourNodeNodal lam S).eval (alpha (n + N)) * orient at hs
      have hRnonneg : 0 ≤ (fourNodeNodal lam S).eval (alpha (n + N)) := by
        nlinarith
      dsimp [AShift, A]
      exact div_nonneg hRnonneg hHpos.le
  have hbelow : BddBelow (Set.range alphaShift) := by
    obtain ⟨lo, hlo⟩ := hKbdd.1
    refine ⟨lo, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hlo (hNregion (n + N) (by omega))
  have habove : BddAbove (Set.range alphaShift) := by
    obtain ⟨hi, hhi⟩ := hKbdd.2
    refine ⟨hi, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hhi (hNregion (n + N) (by omega))
  obtain ⟨alphaStar, hlim⟩ := exact_orientation_tendsto hrecShift hMShift
    hdriftShift hAsign habove hbelow
  exact ⟨alphaStar, (tendsto_add_atTop_iff_nat N).mp hlim⟩

theorem twoStepOrbit_even_weight_tendsto_of_exact_four_face
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hout : ∀ k i, i ∉ S → spectralWeight (y k) i = 0)
    {aE bE aO bO h : ℝ}
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (hh : 0 < h)
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h) :
    ∃ wStar : ι → ℝ,
      Tendsto (fun n ↦ spectralWeight (y (2 * n))) atTop (nhds wStar) := by
  obtain ⟨alphaStar, halpha⟩ := twoStepOrbit_fourFace_alpha_tendsto
    hlam hS hblock hout haE hbE haO hbO hh hprod
  let PE := twoStepLimitPolynomial aE bE
  let wStar : ι → ℝ := fun i ↦
    if i ∈ S then
      h * (lam i - alphaStar) * Lagrange.nodalWeight S lam i /
        PE.eval (lam i)
    else 0
  refine ⟨wStar, tendsto_pi_nhds.2 fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have hPEnode : PE.eval (lam i) ≠ 0 := by
      intro hz
      have hp := hprod i hi
      rw [show twoStepLimitEval aE bE (lam i) = PE.eval (lam i) by
        simp [PE, twoStepLimitPolynomial_eval], hz, zero_mul] at hp
      linarith
    have hphi : StrictMono (fun n : ℕ ↦ 2 * n) :=
      strictMono_id.const_mul (by omega)
    have halphaEven : Tendsto
        (fun n ↦ fourNodeAlpha lam S (spectralWeight (y (2 * n))))
        atTop (nhds alphaStar) := halpha.comp hphi.tendsto_atTop
    have hHEven : Tendsto
        (fun n ↦ twoMonicEnergy lam (spectralWeight (y (2 * n))))
        atTop (nhds h) := by
      simpa [twoStepOrbitEnergy, Function.comp_def] using
        hH.comp hphi.tendsto_atTop
    have hPEval : Tendsto
        (fun n ↦ twoMonicEval lam (spectralWeight (y (2 * n))) (lam i))
        atTop (nhds (PE.eval (lam i))) := by
      simpa [PE, twoStepLimitPolynomial_eval] using
        tendsto_twoMonicEval_of_coefficients haE hbE (lam i)
    have hnum : Tendsto
        (fun n ↦ twoMonicEnergy lam (spectralWeight (y (2 * n))) *
          (lam i - fourNodeAlpha lam S (spectralWeight (y (2 * n)))) *
            Lagrange.nodalWeight S lam i)
        atTop (nhds
          (h * (lam i - alphaStar) * Lagrange.nodalWeight S lam i)) := by
      exact (hHEven.mul (tendsto_const_nhds.sub halphaEven)).mul
        tendsto_const_nhds
    have hquot := hnum.div hPEval hPEnode
    have hdenom : ∀ᶠ n in atTop,
        twoMonicEval lam (spectralWeight (y (2 * n))) (lam i) ≠ 0 :=
      hPEval.eventually (eventually_ne_nhds hPEnode)
    have hcongr : ∀ᶠ n in atTop,
        spectralWeight (y (2 * n)) i =
          (twoMonicEnergy lam (spectralWeight (y (2 * n))) *
            (lam i - fourNodeAlpha lam S (spectralWeight (y (2 * n)))) *
              Lagrange.nodalWeight S lam i) /
            twoMonicEval lam (spectralWeight (y (2 * n))) (lam i) := by
      filter_upwards [hdenom] with n hne
      apply (eq_div_iff hne).2
      exact fourNode_weight_times_orthogonal_eval hlam hS (hout (2 * n))
        (hblock (2 * n)).2.1 (hblock (2 * n)).2.2.2.1.ne' i hi
    have hEq :
        (fun n ↦
          (twoMonicEnergy lam (spectralWeight (y (2 * n))) *
            (lam i - fourNodeAlpha lam S (spectralWeight (y (2 * n)))) *
              Lagrange.nodalWeight S lam i) /
            twoMonicEval lam (spectralWeight (y (2 * n))) (lam i)) =ᶠ[atTop]
          (fun n ↦ spectralWeight (y (2 * n)) i) :=
      hcongr.mono fun _ hn ↦ hn.symm
    have ht := hquot.congr' hEq
    simpa [wStar, hi] using ht
  · have hz : (fun n ↦ spectralWeight (y (2 * n)) i) = fun _ ↦ 0 := by
      funext n
      exact hout (2 * n) i hi
    rw [hz]
    simpa [wStar, hi] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))

theorem twoStepOrbit_even_odd_tendsto_of_exact_four_face
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hout : ∀ k i, i ∉ S → spectralWeight (y k) i = 0)
    {aE bE aO bO h : ℝ}
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (hh : 0 < h)
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨wStar, hw⟩ := twoStepOrbit_even_weight_tendsto_of_exact_four_face
    hlam hS hblock hout haE hbE haO hbO hh hH hprod
  exact twoStepOrbit_even_odd_tendsto_of_weight_tendsto hblock hw

end

end ProofProject
