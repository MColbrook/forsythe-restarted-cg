module

public import ProofProject.FiveNodeCompletionOutsideMassQuadratic

@[expose] public section


/-!
# Quadratic signed chord on a five-node completion tail

The actual signed two-block chord splits into completion and exterior
coordinates.  On the completion the limiting multiplier is `+1`, and the
quantitative cubic-coefficient tail makes its defect `O(X)`.  Outside the
completion the multiplier stays bounded, while the total squared mass is
`O(X^2)` in the persistent-neutral branch.  This endpoint-safe argument uses
no lower bound on an individual retained weight.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the persistent-neutral five-completion branch, the actual signed
same-parity chord is bounded by the square of the remaining even energy
defect. -/
theorem eventually_threeStepSameParityChordSq_le_fiveNodeCompletionEnergyDefect_sq
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      threeStepSameParityChordSq y (2 * n) ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let H := data.energy
  let X : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let M : ℕ → ι → ℝ := fun n i ↦
    threeStepSignedTwoBlockMultiplier lam y i (2 * n)
  let L : ι → ℝ := fun i ↦
    threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i)
  obtain ⟨C0, hC0, hproduct⟩ :=
    threeStepOrbit_eventually_even_product_tail_bound_all
      hblock data.energy_tendsto data.even_coefficients data.odd_coefficients
  obtain ⟨Kout, hKout, hout⟩ :=
    eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
      hblock hnonzero data hneutral
  let Cc := (2 / H) * (C0 + 1)
  have hCc : 0 < Cc := by
    dsimp only [Cc, H]
    exact mul_pos (div_pos (by norm_num) data.energy_pos) (by linarith)
  let A := 1 + ∑ i : ι, |L i|
  have hA : 0 < A := by
    dsimp only [A]
    have hs : 0 ≤ ∑ i : ι, |L i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let B := (2 / H) * (A + C0) + 1
  have hB : 0 < B := by
    dsimp only [B]
    have htwo : 0 < 2 / H := div_pos (by norm_num) data.energy_pos
    have hsum : 0 < A + C0 := add_pos hA hC0
    nlinarith [mul_pos htwo hsum]
  let Cbase := (Fintype.card ι : ℝ) * Cc ^ 2 + B ^ 2 * Kout
  let C := Cbase + 1
  have hCbase : 0 ≤ Cbase := by
    dsimp only [Cbase]
    positivity
  have hC : 0 < C := by dsimp only [C]; linarith
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hle (k : ℕ) : threeStepOrbitEnergy lam y k ≤ H := by
    dsimp only [H]
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect, H]
    exact sub_nonneg.mpr (hle (2 * n))
  have hhalf : ∀ᶠ n in atTop,
      H / 2 ≤ threeStepOrbitEnergy lam y (2 * n) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    exact (heven.eventually
      (eventually_ge_nhds (by dsimp only [H]; linarith [data.energy_pos]))).mono
        fun _ hn ↦ hn
  have hXsmall : ∀ᶠ n in atTop, X n ≤ 1 := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hzero : Tendsto X atTop (nhds 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ H) atTop (nhds H) := tendsto_const_nhds
      change Tendsto
        (fun n : ℕ ↦ data.energy - threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds 0)
      simpa only [Function.comp_apply, id_eq, H, sub_self] using hc.sub heven
    exact (hzero.eventually (eventually_lt_nhds zero_lt_one)).mono
      fun _ hn ↦ hn.le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hproduct, hout, hhalf, hXsmall] with
      n hprodN houtN hhalfN hXsmallN
  let E0 := threeStepOrbitEnergy lam y (2 * n)
  let E1 := threeStepOrbitEnergy lam y (2 * n + 1)
  let denom := Real.sqrt (E0 * E1)
  have hE0pos : 0 < E0 := threeStepOrbit_energy_pos hblock (2 * n)
  have hE1pos : 0 < E1 := threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hE0E1 : E0 ≤ E1 := hmono (by omega)
  have hE0H : E0 ≤ H := hle _
  have hE1H : E1 ≤ H := hle _
  have hdenomSq : denom ^ 2 = E0 * E1 := by
    dsimp only [denom]
    exact Real.sq_sqrt (mul_nonneg hE0pos.le hE1pos.le)
  have hE0denom : E0 ≤ denom := by
    have hp : E0 ^ 2 ≤ E0 * E1 := by
      nlinarith [mul_nonneg hE0pos.le (sub_nonneg.mpr hE0E1)]
    have hd : 0 ≤ denom := Real.sqrt_nonneg _
    nlinarith
  have hdenomH : denom ≤ H := by
    have hp : E0 * E1 ≤ H ^ 2 := by
      nlinarith [data.energy_pos]
    have hd : 0 ≤ denom := Real.sqrt_nonneg _
    nlinarith
  have hdenomHalf : H / 2 ≤ denom := by
    have hE0half : H / 2 ≤ E0 := by simpa [E0] using hhalfN
    exact hE0half.trans hE0denom
  have hdenomPos : 0 < denom :=
    lt_of_lt_of_le (half_pos (by simpa [H] using data.energy_pos)) hdenomHalf
  have hdenomTail : |denom - H| ≤ X n := by
    rw [abs_of_nonpos (sub_nonpos.mpr hdenomH)]
    dsimp only [X, fiveNodeCompletionEnergyDefect, E0]
    linarith
  have hWnonneg (i : ι) : 0 ≤ W n i := by
    dsimp only [W, spectralWeight]
    exact sq_nonneg _
  have hWsum : ∑ i : ι, W n i = 1 := by
    simpa [W, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have hWle (i : ι) : W n i ≤ 1 := by
    calc
      W n i ≤ ∑ j : ι, W n j :=
        Finset.single_le_sum (fun j _ ↦ hWnonneg j) (Finset.mem_univ i)
      _ = 1 := hWsum
  have hLle (i : ι) : |L i| ≤ A := by
    have hi : |L i| ≤ ∑ j : ι, |L j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (L j)) (Finset.mem_univ i)
    dsimp only [A]
    linarith
  have hmultiplierBound (i : ι) : |M n i - 1| ≤ B := by
    let q := threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i)
    have hqTail : |q - L i| ≤ C0 * X n := by
      simpa [q, L, X, fiveNodeCompletionEnergyDefect, E0] using hprodN i
    have hq : |q| ≤ A + C0 := by
      calc
        |q| = |(q - L i) + L i| := by ring_nf
        _ ≤ |q - L i| + |L i| := abs_add_le _ _
        _ ≤ C0 * X n + A := add_le_add hqTail (hLle i)
        _ ≤ C0 + A := by
          have := mul_le_mul_of_nonneg_left hXsmallN hC0.le
          linarith
        _ = A + C0 := by ring
    have hqdiv : |q| / denom ≤ (2 / H) * (A + C0) := by
      apply (div_le_iff₀ hdenomPos).2
      have hscale : 1 ≤ (2 / H) * denom := by
        rw [show (2 / H) * denom = (2 * denom) / H by ring]
        exact (le_div_iff₀ (by simpa [H] using data.energy_pos)).2
          (by nlinarith [hdenomHalf])
      calc
        |q| ≤ A + C0 := hq
        _ ≤ ((2 / H) * denom) * (A + C0) :=
          le_mul_of_one_le_left (by linarith [hA, hC0]) hscale
        _ = (2 / H) * (A + C0) * denom := by ring
    have hid : M n i = q / denom := by
      simp [M, threeStepSignedTwoBlockMultiplier, q, denom, E0, E1,
        threeStepOrbitEnergy]
    rw [hid]
    calc
      |q / denom - 1| ≤ |q / denom| + 1 := by
        simpa using abs_sub (q / denom) 1
      _ = |q| / denom + 1 := by rw [abs_div, abs_of_pos hdenomPos]
      _ ≤ (2 / H) * (A + C0) + 1 := add_le_add hqdiv le_rfl
      _ = B := by rfl
  have hcompletionMultiplier (i : ι) (hi : i ∈ data.completion) :
      |M n i - 1| ≤ Cc * X n := by
    let q := threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i)
    have hLi : L i = H := by
      rw [data.completion_eq] at hi
      exact (Finset.mem_filter.mp hi).2
    have hqTail : |q - H| ≤ C0 * X n := by
      have ht := hprodN i
      have hLi' :
          threeStepLimitEval data.cEven (lam i) *
            threeStepLimitEval data.cOdd (lam i) = H := by
        simpa only [L] using hLi
      rw [hLi'] at ht
      simpa [q, X, fiveNodeCompletionEnergyDefect, E0] using ht
    have hnum : |q - denom| ≤ (C0 + 1) * X n := by
      have hid : q - denom = (q - H) - (denom - H) := by ring
      rw [hid]
      calc
        |(q - H) - (denom - H)| ≤ |q - H| + |denom - H| := abs_sub _ _
        _ ≤ C0 * X n + X n := add_le_add hqTail hdenomTail
        _ = (C0 + 1) * X n := by ring
    have hratio : |(q - denom) / denom| ≤ Cc * X n := by
      rw [abs_div, abs_of_pos hdenomPos]
      apply (div_le_iff₀ hdenomPos).2
      have hscale : 1 ≤ (2 / H) * denom := by
        rw [show (2 / H) * denom = (2 * denom) / H by ring]
        exact (le_div_iff₀ (by simpa [H] using data.energy_pos)).2
          (by nlinarith [hdenomHalf])
      calc
        |q - denom| ≤ (C0 + 1) * X n := hnum
        _ ≤ ((2 / H) * denom) * ((C0 + 1) * X n) :=
          le_mul_of_one_le_left
            (mul_nonneg (by linarith) (hXnonneg n)) hscale
        _ = Cc * X n * denom := by dsimp only [Cc]; ring
    have hid : M n i - 1 = (q - denom) / denom := by
      have hfrac : q / denom - 1 = (q - denom) / denom := by
        field_simp [hdenomPos.ne']
      simpa [M, threeStepSignedTwoBlockMultiplier, q, denom, E0, E1,
        threeStepOrbitEnergy] using hfrac
    rw [hid]
    exact hratio
  have hterm (i : ι) :
      W n i * (M n i - 1) ^ 2 ≤
        Cc ^ 2 * X n ^ 2 +
          B ^ 2 * (if i ∈ data.completion then 0 else W n i) := by
    by_cases hi : i ∈ data.completion
    · rw [if_pos hi, mul_zero, add_zero]
      have hs := pow_le_pow_left₀ (abs_nonneg (M n i - 1))
        (hcompletionMultiplier i hi) 2
      rw [sq_abs] at hs
      calc
        W n i * (M n i - 1) ^ 2 ≤ 1 * (M n i - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (hWle i) (sq_nonneg _)
        _ ≤ (Cc * X n) ^ 2 := by simpa using hs
        _ = Cc ^ 2 * X n ^ 2 := by ring
    · rw [if_neg hi]
      have hs := pow_le_pow_left₀ (abs_nonneg (M n i - 1))
        (hmultiplierBound i) 2
      rw [sq_abs] at hs
      have hWB : W n i * (M n i - 1) ^ 2 ≤ B ^ 2 * W n i := by
        calc
          W n i * (M n i - 1) ^ 2 ≤ W n i * B ^ 2 :=
            mul_le_mul_of_nonneg_left hs (hWnonneg i)
          _ = B ^ 2 * W n i := by ring
      exact hWB.trans (le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg Cc) (sq_nonneg (X n))))
  have houtEq :
      ∑ i : ι, B ^ 2 * (if i ∈ data.completion then 0 else W n i) =
        B ^ 2 * weightOutsideMass data.completion (W n) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold weightOutsideMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ data.completion <;> simp [hi]
  have hchordEq : threeStepSameParityChordSq y (2 * n) =
      ∑ i : ι, W n i * (M n i - 1) ^ 2 := by
    unfold threeStepSameParityChordSq
    apply Finset.sum_congr rfl
    intro i _
    have hreturn := threeStep_two_block_recurrence
      (hblock (2 * n)) (hblock (2 * n + 1)) i
    change (y (2 * n + 2) i - y (2 * n) i) ^ 2 =
      y (2 * n) i ^ 2 *
        (threeStepSignedTwoBlockMultiplier lam y i (2 * n) - 1) ^ 2
    rw [show y (2 * n + 2) i =
        threeStepSignedTwoBlockMultiplier lam y i (2 * n) *
          y (2 * n) i by
      calc
        y (2 * n + 2) i =
            threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) (lam i) *
                y (2 * n) i /
              Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
                threeStepOrbitEnergy lam y (2 * n + 1)) := by
          simpa [Nat.add_assoc, threeStepOrbitEnergy] using hreturn
        _ = threeStepSignedTwoBlockMultiplier lam y i (2 * n) *
              y (2 * n) i := by
          unfold threeStepSignedTwoBlockMultiplier
          ring]
    ring
  rw [hchordEq]
  change ∑ i : ι, W n i * (M n i - 1) ^ 2 ≤ C * X n ^ 2
  calc
    ∑ i : ι, W n i * (M n i - 1) ^ 2 ≤
        ∑ i : ι, (Cc ^ 2 * X n ^ 2 +
          B ^ 2 * (if i ∈ data.completion then 0 else W n i)) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) * (Cc ^ 2 * X n ^ 2) +
        B ^ 2 * weightOutsideMass data.completion (W n) := by
      rw [Finset.sum_add_distrib, houtEq]
      simp
    _ ≤ (Fintype.card ι : ℝ) * (Cc ^ 2 * X n ^ 2) +
        B ^ 2 * (Kout * X n ^ 2) := by
      gcongr
    _ = Cbase * X n ^ 2 := by dsimp only [Cbase]; ring
    _ ≤ C * X n ^ 2 := by
      dsimp only [C]
      nlinarith [sq_nonneg (X n)]

end

end ProofProject
