module

public import ProofProject.ThreeStepCoefficientConvergence
public import ProofProject.ThreeStepExternalClassification
public import ProofProject.ThreeStepLimitFactors
public import ProofProject.TwoStepCoefficientTail

@[expose] public section


/-!
# Quantitative tails for restart-three cubic coefficients

The same-parity coefficient increment estimate telescopes against the
monotone energy. Consequently every coefficient's remaining error is
bounded by the remaining energy defect. This is the quantitative part of
needed before the five-node neutral calculation.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 500000

/-- On both parities, all three limiting cubic coefficients are controlled
by one constant times the corresponding remaining energy defect. -/
theorem threeStepOrbit_eventually_coefficient_tail_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (𝓝 H))
    {cEven cOdd : Fin 3 → ℝ}
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (𝓝 cEven))
    (hcOdd : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
      atTop (𝓝 cOdd)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j : Fin 3,
      |threeStepCoefficients lam (y (2 * n)) j - cEven j| ≤
          C * (H - threeStepOrbitEnergy lam y (2 * n)) ∧
      |threeStepCoefficients lam (y (2 * n + 1)) j - cOdd j| ≤
          C * (H - threeStepOrbitEnergy lam y (2 * n + 1)) := by
  obtain ⟨C, hC, hlate⟩ :=
    threeStepOrbit_eventually_coefficient_increment_bound hblock
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlate
  let energy : ℕ → ℝ := threeStepOrbitEnergy lam y
  have hmono : Monotone energy := threeStepOrbit_energy_mono hblock
  have htailEven (j : Fin 3) := parity_tail_bound_of_step_bound
    (a := fun k ↦ threeStepCoefficients lam (y k) j)
    (H := energy) 0 K hC.le hmono
    (fun k hk ↦ hK k hk j) hH (tendsto_pi_nhds.1 hcEven j)
  have htailOdd (j : Fin 3) := parity_tail_bound_of_step_bound
    (a := fun k ↦ threeStepCoefficients lam (y k) j)
    (H := energy) 1 K hC.le hmono
    (fun k hk ↦ hK k hk j) hH (tendsto_pi_nhds.1 hcOdd j)
  refine ⟨C, hC, eventually_atTop.mpr ⟨K, fun n hn j ↦ ?_⟩⟩
  have he : K ≤ 2 * n := hn.trans (by omega)
  have ho : K ≤ 2 * n + 1 := hn.trans (by omega)
  simpa [energy] using ⟨htailEven j n he, htailOdd j n ho⟩

/-- At every fixed evaluation point, the even two-block product approaches
its limiting sextic at the same energy-defect rate. -/
theorem threeStepOrbit_eventually_even_product_tail_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (𝓝 H))
    {cEven cOdd : Fin 3 → ℝ}
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (𝓝 cEven))
    (hcOdd : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
      atTop (𝓝 cOdd))
    (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t -
          threeStepLimitEval cEven t * threeStepLimitEval cOdd t| ≤
        C * (H - threeStepOrbitEnergy lam y (2 * n)) := by
  obtain ⟨C₀, hC₀, htail⟩ :=
    threeStepOrbit_eventually_coefficient_tail_bound
      hblock hH hcEven hcOdd
  let powers : ℝ := ∑ j : Fin 3, |t| ^ (j : ℕ)
  have hpowersPos : 0 < powers := by
    have hzero : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) :=
      Finset.mem_univ _
    have hnonneg (j : Fin 3) : 0 ≤ |t| ^ (j : ℕ) := pow_nonneg (abs_nonneg _) _
    have hone : |t| ^ ((0 : Fin 3) : ℕ) = 1 := by norm_num
    calc
      0 < |t| ^ ((0 : Fin 3) : ℕ) := by rw [hone]; norm_num
      _ ≤ powers := Finset.single_le_sum (fun j _ ↦ hnonneg j) hzero
  let D := C₀ * powers
  have hD : 0 < D := mul_pos hC₀ hpowersPos
  let Pe : ℕ → ℝ := fun n ↦ threeStepEval lam (y (2 * n)) t
  let Po : ℕ → ℝ := fun n ↦ threeStepEval lam (y (2 * n + 1)) t
  let PeStar := threeStepLimitEval cEven t
  let PoStar := threeStepLimitEval cOdd t
  have hPe : Tendsto Pe atTop (𝓝 PeStar) := by
    simpa [Pe, PeStar, threeStepEval] using
      tendsto_threeStepLimitEval_of_coefficients hcEven t
  have hPeBound : ∀ᶠ n in atTop, |Pe n| ≤ |PeStar| + 1 := by
    have hdiff : Tendsto (fun n ↦ |Pe n - PeStar|) atTop (𝓝 0) := by
      simpa using (hPe.sub
        (show Tendsto (fun _ : ℕ ↦ PeStar) atTop (𝓝 PeStar) from
          tendsto_const_nhds)).abs
    have hsmall : ∀ᶠ n in atTop, |Pe n - PeStar| < 1 :=
      hdiff.eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [hsmall] with n hn
    calc
      |Pe n| = |(Pe n - PeStar) + PeStar| := by ring_nf
      _ ≤ |Pe n - PeStar| + |PeStar| := abs_add_le _ _
      _ ≤ |PeStar| + 1 := by linarith
  let B := |PeStar| + 1
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg PeStar]
  let C := D * (B + |PoStar|)
  have hC : 0 < C := mul_pos hD (add_pos_of_pos_of_nonneg hB (abs_nonneg _))
  have hmono := threeStepOrbit_energy_mono hblock
  have hle (k : ℕ) : threeStepOrbitEnergy lam y k ≤ H := by
    apply ge_of_tendsto hH
    exact eventually_atTop.mpr ⟨k, fun n hn ↦ hmono hn⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [htail, hPeBound] with n hn hPeN
  let dEven := H - threeStepOrbitEnergy lam y (2 * n)
  let dOdd := H - threeStepOrbitEnergy lam y (2 * n + 1)
  have hdEven : 0 ≤ dEven := sub_nonneg.mpr (hle (2 * n))
  have hdOdd : 0 ≤ dOdd := sub_nonneg.mpr (hle (2 * n + 1))
  have hdOddEven : dOdd ≤ dEven := by
    dsimp [dOdd, dEven]
    linarith [hmono (show 2 * n ≤ 2 * n + 1 by omega)]
  have hEvalDiff
      {c d : Fin 3 → ℝ} {defect : ℝ}
      (hdefect : 0 ≤ defect)
      (hcoeff : ∀ j, |c j - d j| ≤ C₀ * defect) :
      |generalMonicEval 3 c t - generalMonicEval 3 d t| ≤ D * defect := by
    rw [generalMonicEval_sub]
    unfold lowerPolynomialEval
    calc
      |∑ j : Fin 3, (c - d) j * t ^ (j : ℕ)| ≤
          ∑ j : Fin 3, |(c - d) j * t ^ (j : ℕ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, (C₀ * defect) * |t| ^ (j : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_pow, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (hcoeff j)
          (pow_nonneg (abs_nonneg _) _)
      _ = D * defect := by
        rw [← Finset.mul_sum]
        dsimp [D, powers]
        ring
  have hPeDiff : |Pe n - PeStar| ≤ D * dEven := by
    simpa [Pe, PeStar, threeStepEval, threeStepLimitEval] using
      hEvalDiff hdEven (fun j ↦ by simpa [dEven] using (hn j).1)
  have hPoDiff : |Po n - PoStar| ≤ D * dOdd := by
    simpa [Po, PoStar, threeStepEval, threeStepLimitEval] using
      hEvalDiff hdOdd (fun j ↦ by simpa [dOdd] using (hn j).2)
  have hPoDiff' : |Po n - PoStar| ≤ D * dEven :=
    hPoDiff.trans (mul_le_mul_of_nonneg_left hdOddEven hD.le)
  have hprod : |Pe n * Po n - PeStar * PoStar| ≤
      D * (B + |PoStar|) * dEven := by
    have hid : Pe n * Po n - PeStar * PoStar =
        Pe n * (Po n - PoStar) + PoStar * (Pe n - PeStar) := by ring
    rw [hid]
    calc
      |Pe n * (Po n - PoStar) + PoStar * (Pe n - PeStar)| ≤
          |Pe n| * |Po n - PoStar| +
            |PoStar| * |Pe n - PeStar| := by
        simpa [abs_mul] using
          abs_add_le (Pe n * (Po n - PoStar)) (PoStar * (Pe n - PeStar))
      _ ≤ B * (D * dEven) + |PoStar| * (D * dEven) :=
        add_le_add
          (mul_le_mul hPeN hPoDiff' (abs_nonneg _) hB.le)
          (mul_le_mul_of_nonneg_left hPeDiff (abs_nonneg _))
      _ = D * (B + |PoStar|) * dEven := by ring
  simpa [threeStepBlockProduct, Pe, Po, PeStar, PoStar, C, dEven] using hprod

/-- One constant controls the even product tail at every spectral node. -/
theorem threeStepOrbit_eventually_even_product_tail_bound_all
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    {cEven cOdd : Fin 3 → ℝ}
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (hcOdd : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
      atTop (nhds cOdd)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i : ι,
      |threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) -
          threeStepLimitEval cEven (lam i) *
            threeStepLimitEval cOdd (lam i)| ≤
        C * (H - threeStepOrbitEnergy lam y (2 * n)) := by
  classical
  have hex (i : ι) := threeStepOrbit_eventually_even_product_tail_bound
    hblock hH hcEven hcOdd (lam i)
  choose C hC hlate using hex
  let Csum := 1 + ∑ i, C i
  have hsumNonneg : 0 ≤ ∑ i, C i :=
    Finset.sum_nonneg fun i _ ↦ (hC i).le
  have hCsum : 0 < Csum := by dsimp [Csum]; linarith
  have hCle (i : ι) : C i ≤ Csum := by
    have hi : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (fun j _ ↦ (hC j).le) (Finset.mem_univ i)
    dsimp [Csum]
    linarith
  have hmono := threeStepOrbit_energy_mono hblock
  have henergyLe (n : ℕ) : threeStepOrbitEnergy lam y n ≤ H := by
    apply ge_of_tendsto hH
    exact eventually_atTop.mpr ⟨n, fun k hk ↦ hmono hk⟩
  refine ⟨Csum, hCsum, ?_⟩
  rw [Filter.eventually_all]
  intro i
  filter_upwards [hlate i] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (hCle i)
    (sub_nonneg.mpr (henergyLe (2 * n))))

/-- A persistent neutral signed multiplier approaches `-1` at a rate
controlled by the remaining even energy defect. This is persistent-support argument in the
normalization used by the Lean development. -/
theorem threeStepOrbit_eventually_neutral_multiplier_tail_bound
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hHpos : 0 < H)
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (𝓝 H))
    {cEven cOdd : Fin 3 → ℝ}
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (𝓝 cEven))
    (hcOdd : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
      atTop (𝓝 cOdd))
    (i : ι)
    (hneutral : threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = -H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |threeStepSignedTwoBlockMultiplier lam y i (2 * n) + 1| ≤
        C * (H - threeStepOrbitEnergy lam y (2 * n)) := by
  obtain ⟨C₀, hC₀, hproduct⟩ :=
    threeStepOrbit_eventually_even_product_tail_bound
      hblock hH hcEven hcOdd (lam i)
  let C := (2 / H) * (C₀ + 1)
  have hC : 0 < C := mul_pos (div_pos (by norm_num) hHpos) (by linarith)
  have hmono := threeStepOrbit_energy_mono hblock
  have hle (k : ℕ) : threeStepOrbitEnergy lam y k ≤ H := by
    apply ge_of_tendsto hH
    exact eventually_atTop.mpr ⟨k, fun n hn ↦ hmono hn⟩
  have hhalf : ∀ᶠ n in atTop,
      H / 2 ≤ threeStepOrbitEnergy lam y (2 * n) := by
    have heven := hH.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    exact (heven.eventually (eventually_ge_nhds (by linarith))).mono
      fun _ h ↦ h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hproduct, hhalf] with n hn hEnHalf
  let E₀ := threeStepOrbitEnergy lam y (2 * n)
  let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
  let denom := Real.sqrt (E₀ * E₁)
  let q := threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i)
  have hE₀pos : 0 < E₀ := threeStepOrbit_energy_pos hblock (2 * n)
  have hE₁pos : 0 < E₁ := threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hE₀E₁ : E₀ ≤ E₁ := hmono (by omega)
  have hE₀H : E₀ ≤ H := hle _
  have hE₁H : E₁ ≤ H := hle _
  have hdenomSq : denom ^ 2 = E₀ * E₁ := by
    dsimp [denom]
    exact Real.sq_sqrt (mul_nonneg hE₀pos.le hE₁pos.le)
  have hE₀denom : E₀ ≤ denom := by
    have hprod : E₀ ^ 2 ≤ E₀ * E₁ := by
      nlinarith [mul_nonneg hE₀pos.le (sub_nonneg.mpr hE₀E₁)]
    have hdnonneg : 0 ≤ denom := Real.sqrt_nonneg _
    nlinarith
  have hdenomH : denom ≤ H := by
    have hprod : E₀ * E₁ ≤ H ^ 2 := by nlinarith
    have hdnonneg : 0 ≤ denom := Real.sqrt_nonneg _
    nlinarith
  have hdenomHalf : H / 2 ≤ denom := by
    have hE₀half : H / 2 ≤ E₀ := by simpa [E₀] using hEnHalf
    exact hE₀half.trans hE₀denom
  have hdenomPos : 0 < denom := lt_of_lt_of_le (half_pos hHpos) hdenomHalf
  have hqTail : |q + H| ≤ C₀ * (H - E₀) := by
    have hraw := hn
    rw [hneutral] at hraw
    simpa [q, E₀] using hraw
  have hdenomTail : |denom - H| ≤ H - E₀ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hdenomH)]
    linarith
  have hnum : |q + denom| ≤ (C₀ + 1) * (H - E₀) := by
    have hid : q + denom = (q + H) + (denom - H) := by ring
    rw [hid]
    calc
      |(q + H) + (denom - H)| ≤ |q + H| + |denom - H| := abs_add_le _ _
      _ ≤ C₀ * (H - E₀) + (H - E₀) := add_le_add hqTail hdenomTail
      _ = (C₀ + 1) * (H - E₀) := by ring
  have hdefect : 0 ≤ H - E₀ := sub_nonneg.mpr hE₀H
  have hratio : |(q + denom) / denom| ≤
      (2 / H) * ((C₀ + 1) * (H - E₀)) := by
    rw [abs_div, abs_of_pos hdenomPos]
    apply (div_le_iff₀ hdenomPos).2
    have hscale : 1 ≤ (2 / H) * denom := by
      rw [show (2 / H) * denom = (2 * denom) / H by ring]
      exact (le_div_iff₀ hHpos).2 (by nlinarith [hdenomHalf])
    calc
      |q + denom| ≤ (C₀ + 1) * (H - E₀) := hnum
      _ ≤ ((2 / H) * denom) * ((C₀ + 1) * (H - E₀)) := by
        exact le_mul_of_one_le_left
          (mul_nonneg (by linarith) hdefect) hscale
      _ = (2 / H) * ((C₀ + 1) * (H - E₀)) * denom := by ring
  have hid : threeStepSignedTwoBlockMultiplier lam y i (2 * n) + 1 =
      (q + denom) / denom := by
    have hfrac : q / denom + 1 = (q + denom) / denom := by
      field_simp [hdenomPos.ne']
    simpa [threeStepSignedTwoBlockMultiplier, q, denom, E₀, E₁] using hfrac
  rw [hid]
  simpa [C, E₀, mul_assoc] using hratio

end

end ProofProject
