module

public import ProofProject.FiveNodePairedNeutralCocycle
public import ProofProject.ThreeStepCoefficientTail
public import ProofProject.ThreeStepCompletionExternalModes

@[expose] public section


/-!
# A direct six-node neutral logarithmic cocycle

The six-root cocycle does not need a root-factor Taylor expansion in order
to obtain its eventual monotonicity.  Written in the original squared
weights, its first-order cancellation is exactly ordinary Lagrange
interpolation on the six completion nodes.  The positive radial energy
defect then dominates the quadratic logarithmic remainder.

This is the six-node analogue of the paired five-node calculation, but with
one neutral external coordinate and six ordinary cardinal coefficients.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000

/-- The ordinary Lagrange cardinal coefficient of a completion node,
evaluated at an external spectral value. -/
def sixNodeCompletionLagrangeCoeff
    (lam : ι → ℝ) (S : Finset ι) (external i : ι) : ℝ :=
  (Lagrange.basis S lam i).eval (lam external)

/-- The six cardinal values sum to one. -/
theorem sum_sixNodeCompletionLagrangeCoeff
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.Nonempty) (external : ι) :
    ∑ i ∈ S, sixNodeCompletionLagrangeCoeff lam S external i = 1 := by
  have hpoly := Lagrange.sum_basis hlam.injOn hS
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval (lam external)) hpoly
  simpa [sixNodeCompletionLagrangeCoeff,
    Polynomial.eval_finsetSum] using heval

/-- Degree-less-than-six interpolation on an arbitrary six-element
completion finset. -/
theorem sixNodeCompletion_lagrange_eval
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hcard : S.card = 6)
    {f : ℝ[X]} (hf : f.degree < (6 : WithBot ℕ)) (external : ι) :
    f.eval (lam external) =
      ∑ i ∈ S, sixNodeCompletionLagrangeCoeff lam S external i *
        f.eval (lam i) := by
  have hinterp := Lagrange.eq_interpolate
    (s := S) (v := lam) hlam.injOn (by simpa [hcard] using hf)
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval (lam external)) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  simpa [sixNodeCompletionLagrangeCoeff, mul_comm] using heval

/-- The direct logarithmic cocycle associated with one neutral external
coordinate and the six completion nodes. -/
def sixNodeCompletionNeutralLogCocycle
    (lam : ι → ℝ) (S : Finset ι) (external : ι)
    (w : ι → ℝ) : ℝ :=
  threeStepWeightedLogCocycle w external S
    (sixNodeCompletionLagrangeCoeff lam S external)

/-- A signed-neutral external coordinate makes the direct six-node
Lagrange cocycle eventually nondecreasing.

The statement is entirely in the ambient orbit coordinates, so it is
uniform at root faces and factor collisions and needs no choice of labelled
quadratic roots. -/
theorem sixNodeCompletionNeutralLogCocycle_eventually_nonneg_increment
    {lam : ι → ℝ}
    (hlam : Function.Injective lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external) :
    ∀ᶠ n in atTop,
      0 ≤ sixNodeCompletionNeutralLogCocycle lam data.completion external
            (spectralWeight (y (2 * (n + 1)))) -
          sixNodeCompletionNeutralLogCocycle lam data.completion external
            (spectralWeight (y (2 * n))) := by
  let S := data.completion
  let H := data.energy
  let beta : ι → ℝ := sixNodeCompletionLagrangeCoeff lam S external
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let fixedProduct : ℝ[X] :=
    threeStepLimitPolynomial data.cEven *
      threeStepLimitPolynomial data.cOdd
  let residual : ℕ → ℝ[X] := fun n ↦
    threeStepLimitPolynomial (threeStepCoefficients lam (y (2 * n))) *
        threeStepLimitPolynomial
          (threeStepCoefficients lam (y (2 * n + 1))) -
      fixedProduct
  let eps : ℕ → ι → ℝ := fun n i ↦
    threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
      threeStepLimitEval data.cEven (lam i) *
        threeStepLimitEval data.cOdd (lam i)
  have hH : 0 < H := data.energy_pos
  have hSnonempty : S.Nonempty := by
    apply Finset.card_pos.mp
    simpa [S, hcard]
  have hsumBeta : ∑ i ∈ S, beta i = 1 := by
    simpa [beta] using
      sum_sixNodeCompletionLagrangeCoeff
        (lam := lam) hlam hSnonempty external
  have hcoreLimit (i : ι) (hi : i ∈ S) :
      threeStepLimitEval data.cEven (lam i) *
          threeStepLimitEval data.cOdd (lam i) = H := by
    have hi' : i ∈ threeStepCompletionIndices lam data.cEven data.cOdd H := by
      simpa [S, H, data.completion_eq] using hi
    exact (Finset.mem_filter.mp hi').2
  have hneutralLimit :
      threeStepLimitEval data.cEven (lam external) *
          threeStepLimitEval data.cOdd (lam external) = -H := by
    simpa [ThreeStepCompletionNeutralIndex, H] using hneutral
  have hresidualDegree (n : ℕ) :
      (residual n).degree < (6 : WithBot ℕ) := by
    let p := threeStepLimitPolynomial
        (threeStepCoefficients lam (y (2 * n))) *
      threeStepLimitPolynomial
        (threeStepCoefficients lam (y (2 * n + 1)))
    have hp : p.IsMonicOfDegree 6 :=
      (threeStepLimitPolynomial_isMonicOfDegree _).mul
        (threeStepLimitPolynomial_isMonicOfDegree _)
    have hq : fixedProduct.IsMonicOfDegree 6 :=
      (threeStepLimitPolynomial_isMonicOfDegree _).mul
        (threeStepLimitPolynomial_isMonicOfDegree _)
    have hnat : (p - fixedProduct).natDegree < 6 :=
      hp.natDegree_sub_lt (by omega) hq
    by_cases hz : residual n = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe 6
    · apply (Polynomial.natDegree_lt_iff_degree_lt hz).mp
      simpa [residual, p] using hnat
  have hepsInterp (n : ℕ) :
      eps n external = ∑ i ∈ S, beta i * eps n i := by
    have h := sixNodeCompletion_lagrange_eval
      hlam (by simpa [S] using hcard)
      (hresidualDegree n) external
    simpa [residual, fixedProduct, eps, beta,
      threeStepBlockProduct, threeStepEval,
      threeStepLimitPolynomial_eval, threeStepLimitEval] using h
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
  let L := ∑ i ∈ S, |beta i|
  let A := 2 * (C₀ + 1) / H
  let R := 2 * (1 + L) * A ^ 2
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
  have hdom : ∀ᶠ n in atTop, R * defect n ≤ 1 / H := by
    have hright : 0 < 1 / H := one_div_pos.mpr hH
    have ht : Tendsto (fun n ↦ R * defect n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hdefectZero : Tendsto
        (fun n ↦ R * defect n) atTop (nhds (R * 0)))
    exact (ht.eventually (eventually_lt_nhds hright)).mono fun _ h ↦ h.le
  have henergyHalf : ∀ᶠ n in atTop,
      H / 2 ≤ threeStepOrbitEnergy lam y (2 * n) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    exact heven.eventually (eventually_ge_nhds (by linarith))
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
      0 ≤ (1 / 2 : ℝ) * Real.log
            (1 - (eps n external + x) / denom) +
          (1 / 2 : ℝ) * Real.log
            (1 - (eps n external + x) / denom) +
          ∑ i ∈ S, beta i * Real.log
            (1 + (eps n i - x) / denom) := by
    apply fiveNode_paired_normalized_log_nonneg
      hH (by norm_num) (by norm_num) hC₀.le (hdefectNonneg n)
      hdenomLower hdenomH rfl hxd hradial
    · norm_num at hsumBeta ⊢
      exact hsumBeta
    · have h := hepsInterp n
      nlinarith
    · exact hepsBound _
    · exact hepsBound _
    · exact fun i _ ↦ hepsBound i
    · simpa [A] using hsmallN
    · convert hdomN using 1 <;> norm_num [R, L, A]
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
        exact le_mul_of_one_le_left
          (mul_nonneg (by positivity) (hdefectNonneg n)) hscale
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
        exact le_mul_of_one_le_left
          (mul_nonneg (by positivity) (hdefectNonneg n)) hscale
      _ = A * defect n * denom := by dsimp [A]; ring
  have hsmallCore (i : ι) : |(eps n i - x) / denom| ≤ 1 / 2 :=
    (hnorm i).trans hsmallN
  have hsmallExt : |(eps n external + x) / denom| ≤ 1 / 2 :=
    (hnormExternal external).trans hsmallN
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
  have hMExternal :
      |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
          (lam external)| = 1 - (eps n external + x) / denom := by
    have hpos : 0 < 1 - (eps n external + x) / denom := by
      nlinarith [le_abs_self ((eps n external + x) / denom)]
    have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
    have hMeq : threeStepTwoBlockMultiplier lam (y (2 * n))
        (y (2 * n + 1)) (lam external) =
        -(1 - (eps n external + x) / denom) := by
      unfold threeStepTwoBlockMultiplier
      change threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
          (lam external) / denom =
        -(1 - (eps n external + x) / denom)
      dsimp only [eps, x]
      rw [hneutralLimit]
      field_simp [hdenomPos.ne']
      ring
    rw [hMeq, abs_neg, abs_of_pos hpos]
  have hMExternalNe : threeStepTwoBlockMultiplier lam (y (2 * n))
      (y (2 * n + 1)) (lam external) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hMExternal
    have hpos : 0 < 1 - (eps n external + x) / denom := by
      nlinarith [le_abs_self ((eps n external + x) / denom)]
    linarith
  have hMCoreNe (i : ι) (hi : i ∈ S) :
      threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
        (lam i) ≠ 0 := by
    intro hz
    have hh := hMCore i hi
    rw [hz, abs_zero] at hh
    have hp : 0 < 1 + (eps n i - x) / denom := by
      have := hsmallCore i
      nlinarith [neg_abs_le ((eps n i - x) / denom)]
    linarith
  have hinc := threeStepWeightedLogCocycle_increment
    (S := S) (beta := beta)
    (hblock (2 * n)) (hblock (2 * n + 1))
    (sq_pos_of_ne_zero (hnonzero (2 * n) external))
    (fun i _ ↦ sq_pos_of_ne_zero (hnonzero (2 * n) i))
    hMExternalNe hMCoreNe
  change 0 ≤ threeStepWeightedLogCocycle (W (n + 1)) external S beta -
    threeStepWeightedLogCocycle (W n) external S beta
  have hinc' :
      threeStepWeightedLogCocycle (W (n + 1)) external S beta -
          threeStepWeightedLogCocycle (W n) external S beta =
        2 * (Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n))
              (y (2 * n + 1)) (lam external)| +
          ∑ i ∈ S, beta i * Real.log
            |threeStepTwoBlockMultiplier lam (y (2 * n))
              (y (2 * n + 1)) (lam i)|) := by
    have hraw :
        threeStepWeightedLogCocycle (W (n + 1)) external S beta -
            threeStepWeightedLogCocycle (W n) external S beta =
          2 * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n))
                (y (2 * n + 1)) (lam external)| +
            2 * ∑ i ∈ S, beta i * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n))
                (y (2 * n + 1)) (lam i)| := by
      simpa [W, Nat.mul_add, Nat.add_assoc] using hinc
    calc
      _ = 2 * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n))
                (y (2 * n + 1)) (lam external)| +
            2 * ∑ i ∈ S, beta i * Real.log
              |threeStepTwoBlockMultiplier lam (y (2 * n))
                (y (2 * n + 1)) (lam i)| := hraw
      _ = _ := by ring
  rw [hinc', hMExternal]
  have hsumRewrite :
      (∑ i ∈ S, beta i * Real.log
        |threeStepTwoBlockMultiplier lam (y (2 * n))
          (y (2 * n + 1)) (lam i)|) =
      ∑ i ∈ S, beta i * Real.log
        (1 + (eps n i - x) / denom) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hMCore i hi]
  rw [hsumRewrite]
  dsimp [sixNodeCompletionNeutralLogCocycle, W, beta, S] at *
  nlinarith

end

end ProofProject
