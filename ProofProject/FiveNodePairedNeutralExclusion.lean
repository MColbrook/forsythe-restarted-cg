module

public import ProofProject.FiveNodePairedNeutralCocycle
public import ProofProject.ThreeStepCoefficientTail
public import ProofProject.FiveNodeCompletionOmegaBridge
public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# Exclusion of a straddling neutral pair at a positive five-node omega point

This is the orbit paired case of the five-node estimates. It uses the unified
five-node interpolation from `FiveNodePairedNeutralCocycle`, so no separate
distinct-root and confluent-root arguments remain.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000

/-- A neutral external node cannot persist on each side of the sixth
completion root when the five retained weights have a positive omega point. -/
theorem false_of_positive_fiveNodeCompletion_omega_of_straddling_neutral_pair
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {externalMinus externalPlus : ι}
    (hminus : lam externalMinus < alpha)
    (hplus : alpha < lam externalPlus)
    (hneutralMinus :
      threeStepLimitEval data.cEven (lam externalMinus) *
        threeStepLimitEval data.cOdd (lam externalMinus) = -data.energy)
    (hneutralPlus :
      threeStepLimitEval data.cEven (lam externalPlus) *
        threeStepLimitEval data.cOdd (lam externalPlus) = -data.energy)
    {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwpos : ∀ i, 0 < w i) : False := by
  let S := data.completion
  let H := data.energy
  let qMinus := alpha - lam externalMinus
  let qPlus := lam externalPlus - alpha
  let gamma : ι → ℝ := fun i ↦
    fiveNodePairedLagrangeCoeff lam S qMinus qPlus
      (lam externalMinus) (lam externalPlus) i
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let J : ℕ → ℝ := fun n ↦
    fiveNodePairedLogCocycle (W n) externalMinus externalPlus S gamma
      qMinus qPlus
  have hH : 0 < H := data.energy_pos
  have hqMinus : 0 < qMinus := sub_pos.mpr hminus
  have hqPlus : 0 < qPlus := sub_pos.mpr hplus
  have hcoreLimit (i : ι) (hi : i ∈ S) :
      threeStepLimitEval data.cEven (lam i) *
          threeStepLimitEval data.cOdd (lam i) = H := by
    have hi' : i ∈ threeStepCompletionIndices lam data.cEven data.cOdd H := by
      simpa [S, H, data.completion_eq] using hi
    exact (Finset.mem_filter.mp hi').2
  have hminusOutside : externalMinus ∉ S := by
    intro hi
    have hc := hcoreLimit externalMinus hi
    rw [hneutralMinus] at hc
    linarith
  have hplusOutside : externalPlus ∉ S := by
    intro hi
    have hc := hcoreLimit externalPlus hi
    rw [hneutralPlus] at hc
    linarith
  have hfactorMinus :
      (Lagrange.nodal S lam).eval (lam externalMinus) *
          (lam externalMinus - alpha) = -2 * H := by
    have h := congrArg
      (fun p : ℝ[X] ↦ p.eval (lam externalMinus)) hfactor
    simp only [threeStepCompletionPolynomial_eval, eval_mul, eval_sub,
      eval_X, eval_C] at h
    rw [hneutralMinus] at h
    dsimp [S, H]
    nlinarith [h]
  have hfactorPlus :
      (Lagrange.nodal S lam).eval (lam externalPlus) *
          (lam externalPlus - alpha) = -2 * H := by
    have h := congrArg
      (fun p : ℝ[X] ↦ p.eval (lam externalPlus)) hfactor
    simp only [threeStepCompletionPolynomial_eval, eval_mul, eval_sub,
      eval_X, eval_C] at h
    rw [hneutralPlus] at h
    dsimp [S, H]
    nlinarith [h]
  have hnodal :
      qMinus * (Lagrange.nodal S lam).eval (lam externalMinus) +
        qPlus * (Lagrange.nodal S lam).eval (lam externalPlus) = 0 := by
    dsimp [qMinus, qPlus]
    nlinarith
  have hsumGamma : ∑ i ∈ S, gamma i = qMinus + qPlus := by
    simpa [gamma] using sum_fiveNodePairedLagrangeCoeff
      (S := S) hlam.injOn hcard qMinus qPlus
        (lam externalMinus) (lam externalPlus)
  let fixedProduct : ℝ[X] :=
    threeStepLimitPolynomial data.cEven *
      threeStepLimitPolynomial data.cOdd
  let residual : ℕ → ℝ[X] := fun n ↦
    threeStepLimitPolynomial (threeStepCoefficients lam (y (2 * n))) *
        threeStepLimitPolynomial (threeStepCoefficients lam (y (2 * n + 1))) -
      fixedProduct
  let eps : ℕ → ι → ℝ := fun n i ↦
    threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
      threeStepLimitEval data.cEven (lam i) *
        threeStepLimitEval data.cOdd (lam i)
  have hresidualDegree (n : ℕ) :
      (residual n).degree < (6 : WithBot ℕ) := by
    let p := threeStepLimitPolynomial
        (threeStepCoefficients lam (y (2 * n))) *
      threeStepLimitPolynomial (threeStepCoefficients lam (y (2 * n + 1)))
    have hp : p.IsMonicOfDegree 6 := by
      exact (threeStepLimitPolynomial_isMonicOfDegree _).mul
        (threeStepLimitPolynomial_isMonicOfDegree _)
    have hq : fixedProduct.IsMonicOfDegree 6 := by
      exact (threeStepLimitPolynomial_isMonicOfDegree _).mul
        (threeStepLimitPolynomial_isMonicOfDegree _)
    have hnat : (p - fixedProduct).natDegree < 6 :=
      hp.natDegree_sub_lt (by omega) hq
    by_cases hz : residual n = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe 6
    · apply (Polynomial.natDegree_lt_iff_degree_lt hz).mp
      simpa [residual, p] using hnat
  have hepsInterp (n : ℕ) :
      qMinus * eps n externalMinus + qPlus * eps n externalPlus =
        ∑ i ∈ S, gamma i * eps n i := by
    have h := fiveNode_paired_lagrange_eval_degree_lt_six
      (S := S) hlam.injOn hcard hnodal (hresidualDegree n)
    simpa [residual, fixedProduct, eps, gamma, threeStepBlockProduct,
      threeStepEval, threeStepLimitPolynomial_eval, threeStepLimitEval] using h
  obtain ⟨C₀, hC₀, hproductTail⟩ :=
    threeStepOrbit_eventually_even_product_tail_bound_all
      hblock data.energy_tendsto data.even_coefficients data.odd_coefficients
  let defect : ℕ → ℝ := fun n ↦
    H - threeStepOrbitEnergy lam y (2 * n)
  have hmono := threeStepOrbit_energy_mono hblock
  have henergyLe (k : ℕ) : threeStepOrbitEnergy lam y k ≤ H := by
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩
  have hdefectNonneg (n : ℕ) : 0 ≤ defect n :=
    sub_nonneg.mpr (henergyLe (2 * n))
  have hdefectZero : Tendsto defect atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    simpa [defect, H] using
      (show Tendsto (fun _ : ℕ ↦ H) atTop (nhds H) from
        tendsto_const_nhds).sub heven
  let L := ∑ i ∈ S, |gamma i|
  let A := 2 * (C₀ + 1) / H
  let R := 2 * (qMinus + qPlus + L) * A ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by
    have hL : 0 ≤ L := by
      dsimp [L]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [R]
    positivity
  have hsmall : ∀ᶠ n in atTop, A * defect n ≤ 1 / 2 := by
    have ht : Tendsto (fun n ↦ A * defect n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hdefectZero : Tendsto
        (fun n ↦ A * defect n) atTop (nhds (A * 0)))
    exact (ht.eventually (eventually_lt_nhds (by norm_num))).mono
      fun _ h ↦ h.le
  have hdom : ∀ᶠ n in atTop,
      R * defect n ≤ (qMinus + qPlus) / H := by
    have hright : 0 < (qMinus + qPlus) / H :=
      div_pos (add_pos hqMinus hqPlus) hH
    have ht : Tendsto (fun n ↦ R * defect n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hdefectZero : Tendsto
        (fun n ↦ R * defect n) atTop (nhds (R * 0)))
    exact (ht.eventually (eventually_lt_nhds hright)).mono fun _ h ↦ h.le
  have henergyHalf : ∀ᶠ n in atTop,
      H / 2 ≤ threeStepOrbitEnergy lam y (2 * n) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    exact heven.eventually (eventually_ge_nhds (by linarith))
  have hJmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n := by
    filter_upwards [hproductTail, hsmall, hdom, henergyHalf] with n
      hprod hsmallN hdomN hhalf
    let E₀ := threeStepOrbitEnergy lam y (2 * n)
    let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
    let denom := Real.sqrt (E₀ * E₁)
    let x := denom - H
    have hE₀pos : 0 < E₀ := threeStepOrbit_energy_pos hblock (2 * n)
    have hE₁pos : 0 < E₁ := threeStepOrbit_energy_pos hblock (2 * n + 1)
    have hE₀E₁ : E₀ ≤ E₁ := hmono (by omega)
    have hE₀H : E₀ ≤ H := henergyLe _
    have hE₁H : E₁ ≤ H := henergyLe _
    have hdenomSq : denom ^ 2 = E₀ * E₁ := by
      dsimp [denom]
      exact Real.sq_sqrt (mul_nonneg hE₀pos.le hE₁pos.le)
    have hdenomNonneg : 0 ≤ denom := Real.sqrt_nonneg _
    have hE₀denom : E₀ ≤ denom := by
      have hs : E₀ ^ 2 ≤ E₀ * E₁ := by
        nlinarith [mul_nonneg hE₀pos.le (sub_nonneg.mpr hE₀E₁)]
      nlinarith
    have hdenomH : denom ≤ H := by
      have hs : E₀ * E₁ ≤ H ^ 2 := by nlinarith
      nlinarith
    have hdenomLower : H / 2 ≤ denom := by
      have hhalf' : H / 2 ≤ E₀ := by
        simpa [E₀, H, defect] using hhalf
      exact hhalf'.trans hE₀denom
    have hxd : |x| ≤ defect n := by
      rw [abs_of_nonpos (sub_nonpos.mpr hdenomH)]
      dsimp [x, defect]
      linarith [hE₀denom]
    have hradial : defect n / 2 ≤ H - denom := by
      dsimp [defect]
      have hs : E₀ * E₁ ≤ E₀ * H :=
        mul_le_mul_of_nonneg_left hE₁H hE₀pos.le
      have hsq : 4 * denom ^ 2 ≤ 4 * E₀ * H := by nlinarith
      nlinarith [sq_nonneg (H - E₀)]
    have hepsBound (i : ι) : |eps n i| ≤ C₀ * defect n := by
      simpa [eps, H, defect] using hprod i
    have hlogNonneg :
        0 ≤ qMinus * Real.log
            (1 - (eps n externalMinus + x) / denom) +
          qPlus * Real.log (1 - (eps n externalPlus + x) / denom) +
          ∑ i ∈ S, gamma i * Real.log
            (1 + (eps n i - x) / denom) := by
      apply fiveNode_paired_normalized_log_nonneg
        hH hqMinus hqPlus hC₀.le (hdefectNonneg n)
        hdenomLower hdenomH rfl hxd hradial hsumGamma (hepsInterp n)
        (hepsBound _) (hepsBound _) (fun i _ ↦ hepsBound i)
      · simpa [A] using hsmallN
      · simpa [R, L, A] using hdomN
    have hnorm (i : ι) :
        |(eps n i - x) / denom| ≤ A * defect n := by
      have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
      rw [abs_div, abs_of_pos hdenomPos]
      apply (div_le_iff₀ hdenomPos).2
      have hnum : |eps n i - x| ≤ (C₀ + 1) * defect n := by
        calc
          |eps n i - x| ≤ |eps n i| + |x| := by
            simpa using (abs_sub_le (eps n i) 0 x)
          _ ≤ C₀ * defect n + defect n := add_le_add (hepsBound i) hxd
          _ = (C₀ + 1) * defect n := by ring
      have hscale : 1 ≤ (2 / H) * denom := by
        rw [show (2 / H) * denom = (2 * denom) / H by ring]
        exact (le_div_iff₀ hH).2 (by nlinarith)
      calc
        |eps n i - x| ≤ (C₀ + 1) * defect n := hnum
        _ ≤ ((2 / H) * denom) * ((C₀ + 1) * defect n) := by
          exact le_mul_of_one_le_left (mul_nonneg (by positivity)
            (hdefectNonneg n)) hscale
        _ = A * defect n * denom := by dsimp [A]; ring
    have hnormExternal (i : ι) :
        |(eps n i + x) / denom| ≤ A * defect n := by
      have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
      rw [abs_div, abs_of_pos hdenomPos]
      apply (div_le_iff₀ hdenomPos).2
      have hnum : |eps n i + x| ≤ (C₀ + 1) * defect n := by
        calc
          |eps n i + x| ≤ |eps n i| + |x| := abs_add_le _ _
          _ ≤ C₀ * defect n + defect n := add_le_add (hepsBound i) hxd
          _ = (C₀ + 1) * defect n := by ring
      have hscale : 1 ≤ (2 / H) * denom := by
        rw [show (2 / H) * denom = (2 * denom) / H by ring]
        exact (le_div_iff₀ hH).2 (by nlinarith)
      calc
        |eps n i + x| ≤ (C₀ + 1) * defect n := hnum
        _ ≤ ((2 / H) * denom) * ((C₀ + 1) * defect n) := by
          exact le_mul_of_one_le_left (mul_nonneg (by positivity)
            (hdefectNonneg n)) hscale
        _ = A * defect n * denom := by dsimp [A]; ring
    have hsmallCore (i : ι) : |(eps n i - x) / denom| ≤ 1 / 2 :=
      (hnorm i).trans hsmallN
    have hsmallExt (i : ι) : |(eps n i + x) / denom| ≤ 1 / 2 :=
      (hnormExternal i).trans hsmallN
    have hMCore (i : ι) (hi : i ∈ S) :
        |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam i)| = 1 + (eps n i - x) / denom := by
      have hpos : 0 < 1 + (eps n i - x) / denom := by
        have := hsmallCore i
        nlinarith [neg_abs_le ((eps n i - x) / denom)]
      have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
      have hMeq : threeStepTwoBlockMultiplier lam (y (2 * n))
          (y (2 * n + 1)) (lam i) =
          1 + (eps n i - x) / denom := by
        have hc := hcoreLimit i hi
        unfold threeStepTwoBlockMultiplier
        change threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
            (lam i) / denom = 1 + (eps n i - x) / denom
        dsimp only [eps, x]
        rw [hc]
        field_simp [hdenomPos.ne']
        ring
      rw [hMeq, abs_of_pos hpos]
    have hMExternal (i : ι)
        (hi : threeStepLimitEval data.cEven (lam i) *
          threeStepLimitEval data.cOdd (lam i) = -H) :
        |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam i)| = 1 - (eps n i + x) / denom := by
      have hpos : 0 < 1 - (eps n i + x) / denom := by
        have := hsmallExt i
        nlinarith [le_abs_self ((eps n i + x) / denom)]
      have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
      have hMeq : threeStepTwoBlockMultiplier lam (y (2 * n))
          (y (2 * n + 1)) (lam i) =
          -(1 - (eps n i + x) / denom) := by
        unfold threeStepTwoBlockMultiplier
        change threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
            (lam i) / denom = -(1 - (eps n i + x) / denom)
        dsimp only [eps, x]
        rw [hi]
        field_simp [hdenomPos.ne']
        ring
      rw [hMeq, abs_neg, abs_of_pos hpos]
    have hMminusEq := hMExternal externalMinus (by simpa [H] using hneutralMinus)
    have hMplusEq := hMExternal externalPlus (by simpa [H] using hneutralPlus)
    have hMminusNe : threeStepTwoBlockMultiplier lam (y (2 * n))
        (y (2 * n + 1)) (lam externalMinus) ≠ 0 := by
      intro hz
      have hh := hMminusEq
      rw [hz, abs_zero] at hh
      have hp : 0 < 1 - (eps n externalMinus + x) / denom := by
        have := hsmallExt externalMinus
        nlinarith [le_abs_self ((eps n externalMinus + x) / denom)]
      linarith
    have hMplusNe : threeStepTwoBlockMultiplier lam (y (2 * n))
        (y (2 * n + 1)) (lam externalPlus) ≠ 0 := by
      intro hz
      have hh := hMplusEq
      rw [hz, abs_zero] at hh
      have hp : 0 < 1 - (eps n externalPlus + x) / denom := by
        have := hsmallExt externalPlus
        nlinarith [le_abs_self ((eps n externalPlus + x) / denom)]
      linarith
    have hMcoreNe (i : ι) (hi : i ∈ S) :
        threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
          (lam i) ≠ 0 := by
      intro hz
      have hh := hMCore i hi
      rw [hz, abs_zero] at hh
      have hp : 0 < 1 + (eps n i - x) / denom := by
        have := hsmallCore i
        nlinarith [neg_abs_le ((eps n i - x) / denom)]
      linarith
    have hinc := fiveNodePairedLogCocycle_increment
      (S := S) (gamma := gamma) (qMinus := qMinus) (qPlus := qPlus)
      (hblock (2 * n)) (hblock (2 * n + 1))
      (sq_pos_of_ne_zero (hnonzero (2 * n) externalMinus))
      (sq_pos_of_ne_zero (hnonzero (2 * n) externalPlus))
      (fun i _ ↦ sq_pos_of_ne_zero (hnonzero (2 * n) i))
      hMminusNe hMplusNe hMcoreNe
    change 0 ≤ fiveNodePairedLogCocycle (W (n + 1))
        externalMinus externalPlus S gamma qMinus qPlus -
      fiveNodePairedLogCocycle (W n) externalMinus externalPlus
        S gamma qMinus qPlus
    have hinc' :
        fiveNodePairedLogCocycle (W (n + 1)) externalMinus externalPlus
              S gamma qMinus qPlus -
            fiveNodePairedLogCocycle (W n) externalMinus externalPlus
              S gamma qMinus qPlus =
          2 * (qMinus * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam externalMinus)| +
            qPlus * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam externalPlus)| +
            ∑ i ∈ S, gamma i * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
                (lam i)|) := by
      simpa [W, Nat.mul_add, Nat.add_assoc] using hinc
    rw [hinc']
    rw [hMminusEq, hMplusEq]
    have hsumRewrite :
        (∑ i ∈ S, gamma i * Real.log
          |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
            (lam i)|) =
        ∑ i ∈ S, gamma i * Real.log
          (1 + (eps n i - x) / denom) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hMCore i hi]
    rw [hsumRewrite]
    nlinarith
  obtain ⟨phi, hphi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hw
  let wFull := orderedCompletionExtension hlam data hcard w
  have hminusZero : Tendsto (fun n ↦ W (phi n) externalMinus)
      atTop (nhds 0) := by
    have h := tendsto_pi_nhds.1 hwFull externalMinus
    have hout : externalMinus ∉ data.completion := by
      simpa [S] using hminusOutside
    have hz : orderedCompletionExtension hlam data hcard w externalMinus = 0 :=
      orderedCompletionExtension_eq_zero_of_not_mem hlam data hcard w hout
    simpa only [W, hz] using h
  have hplusZero : Tendsto (fun n ↦ W (phi n) externalPlus)
      atTop (nhds 0) := by
    have h := tendsto_pi_nhds.1 hwFull externalPlus
    have hout : externalPlus ∉ data.completion := by
      simpa [S] using hplusOutside
    have hz : orderedCompletionExtension hlam data hcard w externalPlus = 0 :=
      orderedCompletionExtension_eq_zero_of_not_mem hlam data hcard w hout
    simpa only [W, hz] using h
  have hminusLog : Tendsto (fun n ↦ Real.log (W (phi n) externalMinus))
      atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hminusZero,
      Filter.Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) externalMinus)⟩
  have hplusLog : Tendsto (fun n ↦ Real.log (W (phi n) externalPlus))
      atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hplusZero,
      Filter.Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) externalPlus)⟩
  have hcoreLimitSub (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ W (phi n) i) atTop (nhds (wFull i)) := by
    simpa [W, wFull] using tendsto_pi_nhds.1 hwFull i
  have hwFullPos (i : ι) (hi : i ∈ S) : 0 < wFull i := by
    let e := orderedSpectralIndexEquiv lam hlam data.completion hcard
    let j : Fin 5 := e.symm ⟨i, by simpa [S] using hi⟩
    have hj := hwpos j
    simpa [wFull, orderedCompletionExtension, e, j, S, hi] using hj
  have hcoreLog (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ gamma i * Real.log (W (phi n) i)) atTop
        (nhds (gamma i * Real.log (wFull i))) := by
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log (hwFullPos i hi).ne').tendsto.comp
        (hcoreLimitSub i hi))
  have hcoreSum : Tendsto
      (fun n ↦ ∑ i ∈ S, gamma i * Real.log (W (phi n) i)) atTop
      (nhds (∑ i ∈ S, gamma i * Real.log (wFull i))) :=
    tendsto_finsetSum S hcoreLog
  have hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot := by
    have hm := hminusLog.const_mul_atBot hqMinus
    have hp := hplusLog.const_mul_atBot hqPlus
    have h := hm.atBot_add_atBot hp |>.atBot_add hcoreSum
    simpa [J, W, fiveNodePairedLogCocycle] using h
  exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    hJmono hphi hbot

end

end ProofProject
