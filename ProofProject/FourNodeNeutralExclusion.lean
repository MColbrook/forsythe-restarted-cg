module

public import ProofProject.FourNodeNeutralIncrement
public import ProofProject.TwoStepExternalVanishing

@[expose] public section


/-!
# Exclusion of a neutral external restart-two mode

The quartic coefficient tail makes the logarithmic-cocycle remainder quadratic
in the remaining energy defect.  Its positive linear energy term therefore
forces eventual monotonicity, contradicting the `-∞` subsequence created by a
vanishing external weight and an interior four-node cluster.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem twoStepOrbit_coord_ne_zero_of_cluster_ne_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u))
    {i : ι} (hui : u i ≠ 0) (k : ℕ) : y k i ≠ 0 := by
  intro hzero
  have habsorb := twoStepOrbit_zero_absorbing hblock hzero
  have hlate : ∀ᶠ n in atTop, k ≤ 2 * φ n :=
    (hφ.const_mul (by omega : 0 < 2)).tendsto_atTop.eventually
      (eventually_ge_atTop k)
  have hcoordZero : Tendsto (fun n ↦ y (2 * φ n) i) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    exact hlate.mono fun n hn ↦ (habsorb (2 * φ n) hn).symm
  have hcoord := tendsto_pi_nhds.1 hu i
  exact hui (tendsto_nhds_unique hcoord hcoordZero)

theorem twoStepOrbit_neutral_external_eventually_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (nhds (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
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
    (hprod : ∀ j ∈ S,
      twoStepLimitEval aE bE (lam j) * twoStepLimitEval aO bO (lam j) = h)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u))
    (huSupport : activeIndices u = S)
    (external : ι)
    (hneutral :
      twoStepLimitEval aE bE (lam external) *
        twoStepLimitEval aO bO (lam external) = -h) :
    ∃ K, ∀ k, K ≤ k → y k external = 0 := by
  have hexists : ∃ K, y K external = 0 := by
    by_contra hnever
    push Not at hnever
    let Lambda : ι → ℝ := fun j ↦
      fourNodeLagrangeCoeff lam S (lam external) j
    let J : ℕ → ℝ := fun n ↦ evenNeutralCocycle S y external Lambda n
    let He : ℕ → ℝ := fun n ↦ twoStepOrbitEnergy lam y (2 * n)
    let Ho : ℕ → ℝ := fun n ↦ twoStepOrbitEnergy lam y (2 * n + 1)
    let d : ℕ → ℝ := fun n ↦ h - He n
    have hLambda : ∑ j ∈ S, Lambda j = 1 := by
      simpa [Lambda] using sum_fourNodeLagrangeCoeff hlam.injOn hS (lam external)
    have hcoreNever (j : ι) (hj : j ∈ S) (k : ℕ) : y k j ≠ 0 := by
      apply twoStepOrbit_coord_ne_zero_of_cluster_ne_zero hblock hφ hu
      rw [← mem_activeIndices, huSupport]
      exact hj
    have hweightExternal (n : ℕ) : 0 < spectralWeight (y (2 * n)) external :=
      sq_pos_of_ne_zero (hnever (2 * n))
    have hweightCore (n : ℕ) (j : ι) (hj : j ∈ S) :
        0 < spectralWeight (y (2 * n)) j :=
      sq_pos_of_ne_zero (hcoreNever j hj (2 * n))
    have hmono := twoStepOrbit_energy_mono hblock
    have henergyLe (k : ℕ) : twoStepOrbitEnergy lam y k ≤ h := by
      apply ge_of_tendsto hH
      exact eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩
    have hHePos (n : ℕ) : 0 < He n := by
      simpa [He] using twoStepOrbit_energy_pos hblock (2 * n)
    have hHoPos (n : ℕ) : 0 < Ho n := by
      simpa [Ho] using twoStepOrbit_energy_pos hblock (2 * n + 1)
    have hHeHo (n : ℕ) : He n ≤ Ho n := by
      dsimp [He, Ho]
      exact hmono (by omega)
    have hHoUpper (n : ℕ) : Ho n ≤ h := by
      simpa [Ho] using henergyLe (2 * n + 1)
    have hHeLimit : Tendsto He atTop (nhds h) := by
      exact hH.comp ((strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop)
    have hHoLimit : Tendsto Ho atTop (nhds h) := by
      let psi : ℕ → ℕ := fun n ↦ 2 * n + 1
      have hpsi : StrictMono psi :=
        (strictMono_id.const_mul (by omega : 0 < 2)).add_const 1
      exact hH.comp hpsi.tendsto_atTop
    have hdLimit : Tendsto d atTop (nhds 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ h) atTop (nhds h) := tendsto_const_nhds
      simpa [d] using hc.sub hHeLimit
    have hdNonneg (n : ℕ) : 0 ≤ d n := by
      dsimp [d, He]
      exact sub_nonneg.mpr (henergyLe (2 * n))
    have hHoLower : ∀ᶠ n in atTop, h / 2 ≤ Ho n := by
      apply hHoLimit.eventually
      exact eventually_ge_nhds (by linarith)
    obtain ⟨C, hC, hresidual⟩ :=
      twoStepOrbit_eventually_even_quartic_residual_bound_all
        hblock hH haE hbE haO hbO
    let L := ∑ j ∈ S, |Lambda j|
    let R := (4 * C + 2 * C ^ 2 + 8 * C ^ 2 * L) / h ^ 2
    have hL : 0 ≤ L := by
      dsimp [L]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hR : 0 ≤ R := by
      dsimp [R]
      positivity
    have hsmall : ∀ᶠ n in atTop, C * d n ≤ h / 4 := by
      have hCdRaw :=
        (show Tendsto (fun _ : ℕ ↦ C) atTop (nhds C) from
          tendsto_const_nhds).mul hdLimit
      have hCd : Tendsto (fun n ↦ C * d n) atTop (nhds 0) := by
        simpa using hCdRaw
      exact hCd.eventually (eventually_le_nhds (by linarith))
    have hRd : ∀ᶠ n in atTop, R * d n ≤ 1 / h := by
      have hRdRaw :=
        (show Tendsto (fun _ : ℕ ↦ R) atTop (nhds R) from
          tendsto_const_nhds).mul hdLimit
      have hRdLim : Tendsto (fun n ↦ R * d n) atTop (nhds 0) := by
        simpa using hRdRaw
      have hevent := hRdLim.eventually
        (Metric.ball_mem_nhds 0 (one_div_pos.mpr hh))
      filter_upwards [hevent] with n hn
      have hn' : |R * d n| < 1 / h := by
        simpa [Real.dist_eq] using hn
      exact ((le_abs_self (R * d n)).trans_lt hn').le
    have hJmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n := by
      filter_upwards [hHoLower, hresidual, hsmall, hRd] with n hHoLow hres hsm hrd
      let eps := evenQuarticResidualPolynomial lam y aE bE aO bO h n
      have hinterp : eps.eval (lam external) =
          ∑ j ∈ S, Lambda j * eps.eval (lam j) := by
        simpa [eps, Lambda] using evenQuarticResidual_lagrange
          hlam.injOn hS y aE bE aO bO h (lam external) n
      have hExtBound : |eps.eval (lam external)| ≤ C * d n := by
        simpa [eps, d, He] using hres external
      have hCoreBound (j : ι) (hj : j ∈ S) :
          |eps.eval (lam j)| ≤ C * d n := by
        simpa [eps, d, He] using hres j
      have hApos : 0 < 2 * h - Ho n := by
        linarith [hHoUpper n]
      have hsmallExt : |eps.eval (lam external)| < 2 * h - Ho n := by
        calc
          |eps.eval (lam external)| ≤ C * d n := hExtBound
          _ ≤ h / 4 := hsm
          _ < 2 * h - Ho n := by linarith [hHoUpper n]
      have hsmallCore' (j : ι) (hj : j ∈ S) :
          |eps.eval (lam j)| < Ho n := by
        calc
          |eps.eval (lam j)| ≤ C * d n := hCoreBound j hj
          _ ≤ h / 4 := hsm
          _ < Ho n := by linarith
      have hinc := evenNeutralCocycle_increment
        hblock hLambda hprod hneutral n (hweightExternal n) (hweightCore n)
        (by simpa [Ho] using hApos)
        (by simpa [eps, Ho] using hsmallExt)
        (by intro j hj; simpa [eps, Ho] using hsmallCore' j hj)
      have hrem := fourNode_neutral_log_remainder_bound
        (S := S) (Lambda := Lambda) (eps := fun j ↦ eps.eval (lam j))
        (epsExternal := eps.eval (lam external))
        (h := h) (He := He n) (Ho := Ho n) (C := C)
        hh hC.le (hHePos n) (hHeHo n) hHoLow (hHoUpper n)
        hinterp hExtBound hCoreBound hsm
      have hbase : d n / h ≤ Real.log ((2 * h - Ho n) / He n) := by
        have hx : 0 < h / He n := div_pos hh (hHePos n)
        have hlog := Real.one_sub_inv_le_log_of_pos hx
        have hAdiv : h / He n ≤ (2 * h - Ho n) / He n := by
          apply div_le_div_of_nonneg_right _ (hHePos n).le
          linarith [hHoUpper n]
        have hlogMono := Real.log_le_log hx hAdiv
        calc
          d n / h = 1 - (h / He n)⁻¹ := by
            dsimp [d, He]
            field_simp [hh.ne', (hHePos n).ne']
          _ ≤ Real.log (h / He n) := hlog
          _ ≤ Real.log ((2 * h - Ho n) / He n) := hlogMono
      have hremLower : -R * d n ^ 2 ≤
          evenNeutralRemainder lam S y external Lambda aE bE aO bO h n := by
        have habs :
            |evenNeutralRemainder lam S y external Lambda aE bE aO bO h n| ≤
              R * d n ^ 2 := by
          simpa [evenNeutralRemainder, eps, He, Ho, d, R, L] using hrem
        simpa only [neg_mul] using (neg_le_neg habs).trans (neg_abs_le _)
      dsimp [J]
      rw [hinc]
      have hd := hdNonneg n
      have hfactor : 0 ≤ d n * (1 / h - R * d n) :=
        mul_nonneg hd (sub_nonneg.mpr hrd)
      have hmain : 0 ≤ d n / h - R * d n ^ 2 := by
        calc
          d n / h - R * d n ^ 2 = d n * (1 / h - R * d n) := by ring
          _ ≥ 0 := hfactor
      have hbaseActual :
          d n / h ≤ Real.log
            ((2 * h - twoStepOrbitEnergy lam y (2 * n + 1)) /
              twoStepOrbitEnergy lam y (2 * n)) := by
        simpa [He, Ho] using hbase
      linarith
    have hiNonres :
        lam external ∉ twoStepResonantValues lam aE bE aO bO h := by
      intro hmem
      rw [twoStepResonantValues, Finset.mem_image] at hmem
      obtain ⟨j, hj, hjeq⟩ := hmem
      have hjprod := (Finset.mem_filter.mp hj).2
      rw [hjeq] at hjprod
      linarith
    have hExtZero :=
      (twoStepOrbit_nonresonant_weight_tendsto_zero_by_parity
        hblock hq hH external hiNonres).1
    have hExtZeroSub : Tendsto
        (fun n ↦ spectralWeight (y (2 * φ n)) external) atTop (nhds 0) := by
      exact hExtZero.comp hφ.tendsto_atTop
    have hCoreLimit (j : ι) (hj : j ∈ S) : Tendsto
        (fun n ↦ spectralWeight (y (2 * φ n)) j) atTop
        (nhds (spectralWeight u j)) :=
      (tendsto_pi_nhds.1 hu j).pow 2
    have hCoreLimitPos (j : ι) (hj : j ∈ S) : 0 < spectralWeight u j := by
      apply sq_pos_of_ne_zero
      rw [← mem_activeIndices, huSupport]
      exact hj
    have hbot : Tendsto (fun n ↦ J (φ n)) atTop atBot := by
      simpa [J, evenNeutralCocycle] using
        (weighted_log_cocycle_tendsto_atBot
          (w := fun n j ↦ spectralWeight (y (2 * φ n)) j)
          (S := S) (Lambda := Lambda) (wStar := spectralWeight u)
          (external := external) hExtZeroSub
          (fun n ↦ sq_pos_of_ne_zero (hnever (2 * φ n)))
          hCoreLimit hCoreLimitPos)
    exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
      hJmono hφ hbot
  obtain ⟨K, hK⟩ := hexists
  exact ⟨K, twoStepOrbit_zero_absorbing hblock hK⟩

end

end ProofProject
