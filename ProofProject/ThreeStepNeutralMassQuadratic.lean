module

public import ProofProject.ThreeStepCoefficientTail
public import ProofProject.NeutralMassQuadratic
public import ProofProject.FiveNodeNeutralCocycle
public import ProofProject.FourNodeNeutralCocycle
public import ProofProject.ThreeStepExternalMass

@[expose] public section


/-!
# Quadratic decay scale for persistent restart-three neutral modes

This instantiates the scalar first-passage lemma with the exact restart-three
multiplier and parity chord. It is the orbit content of used
to absorb external masses in the five-node cocycle remainder.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem abs_log_one_sub_le_two_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * |x| := by
  have hrem := abs_log_one_sub_add_le_two_sq hx
  calc
    |Real.log (1 - x)| = |(Real.log (1 - x) + x) - x| := by ring_nf
    _ ≤ |Real.log (1 - x) + x| + |x| := by
      simpa using abs_sub (Real.log (1 - x) + x) x
    _ ≤ 2 * x ^ 2 + |x| := by linarith
    _ ≤ 2 * |x| := by
      have hsq : 2 * x ^ 2 ≤ |x| := by
        nlinarith [sq_abs x, abs_nonneg x]
      linarith

/-- A never-deleted neutral external coordinate has squared mass bounded by
the square of the remaining square-root energy defect. -/
theorem threeStepOrbit_neutral_even_weight_le_sqrtEnergyDefect_sq
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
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
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) i ≤
        K * (Real.sqrt H -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n))) ^ 2 := by
  let energy : ℕ → ℝ := threeStepOrbitEnergy lam y
  let X : ℕ → ℝ := fun n ↦ Real.sqrt H - Real.sqrt (energy (2 * n))
  let E : ℕ → ℝ := fun n ↦ spectralWeight (y (2 * n)) i
  let M : ℕ → ℝ := fun n ↦
    threeStepSignedTwoBlockMultiplier lam y i (2 * n)
  have hmono : Monotone energy := threeStepOrbit_energy_mono hblock
  have henergyLe (k : ℕ) : energy k ≤ H := by
    apply ge_of_tendsto hH
    exact eventually_atTop.mpr ⟨k, fun n hn ↦ hmono hn⟩
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp [X]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (henergyLe (2 * n)))
  have hXanti : Antitone X := by
    intro n m hnm
    dsimp [X]
    have hidx : 2 * n ≤ 2 * m := Nat.mul_le_mul_left 2 hnm
    have hsqrt := Real.sqrt_le_sqrt (hmono hidx)
    linarith
  have hEpos (n : ℕ) : 0 < E n := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have hnotCompletion :
      threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) ≠ H := by
    rw [hneutral]
    linarith
  have hEsummable : Summable E := by
    simpa [E] using threeStepOrbit_external_even_weight_summable
      hblock (fun t ↦ by
        exact (tendsto_threeStepLimitEval_of_coefficients hcEven t).mul
          (tendsto_threeStepLimitEval_of_coefficients hcOdd t))
      hH i hnotCompletion
  have hEzero : Tendsto E atTop (𝓝 0) := hEsummable.tendsto_atTop_zero
  have hMlimit : Tendsto M atTop (𝓝 (-1)) := by
    have hraw := threeStepOrbit_even_signedMultiplier_tendsto i hHpos
      ((tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)).mul
        (tendsto_threeStepLimitEval_of_coefficients hcOdd (lam i))) hH
    rw [hneutral] at hraw
    simpa [M, hHpos.ne'] using hraw
  obtain ⟨C₀, hC₀, hMtail⟩ :=
    threeStepOrbit_eventually_neutral_multiplier_tail_bound
      hblock hHpos hH hcEven hcOdd i hneutral
  have hMsmall : ∀ᶠ n in atTop, |M n + 1| ≤ 1 / 2 := by
    have ht : Tendsto (fun n ↦ |M n + 1|) atTop (𝓝 0) := by
      have hsum := hMlimit.add
        (show Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) from
          tendsto_const_nhds)
      simpa using hsum.abs
    exact (ht.eventually (eventually_lt_nhds (by norm_num))).mono
      fun _ h ↦ h.le
  have hMneg : ∀ᶠ n in atTop, M n < 0 :=
    hMlimit.eventually (eventually_lt_nhds (by norm_num))
  have hTau : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
  have hdefectBound (n : ℕ) :
      H - energy (2 * n) ≤ 2 * Real.sqrt H * X n := by
    have hEnonneg : 0 ≤ energy (2 * n) :=
      (threeStepOrbit_energy_pos hblock (2 * n)).le
    have hsqrtE : Real.sqrt (energy (2 * n)) ≤ Real.sqrt H :=
      Real.sqrt_le_sqrt (henergyLe (2 * n))
    have hHsq : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hHpos.le
    have hEsq : (Real.sqrt (energy (2 * n))) ^ 2 = energy (2 * n) :=
      Real.sq_sqrt hEnonneg
    dsimp [X]
    nlinarith
  let Clog := 8 * C₀ * Real.sqrt H
  have hClog : 0 < Clog := mul_pos (mul_pos (by norm_num) hC₀) hTau
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    (hMtail.and (hMsmall.and hMneg))
  have hlog (n : ℕ) (hn : Nlog ≤ n) :
      |Real.log (E (n + 1)) - Real.log (E n)| ≤ Clog * X n := by
    obtain ⟨hMt, hMs, hMn⟩ := hNlog n hn
    have hMne : threeStepTwoBlockMultiplier
        lam (y (2 * n)) (y (2 * n + 1)) (lam i) ≠ 0 := by
      change M n ≠ 0
      exact ne_of_lt hMn
    have hinc := log_spectralWeight_threeStep_twoBlock_increment
      (hblock (2 * n)) (hblock (2 * n + 1)) i (hEpos n) hMne
    have hinc' : Real.log (E (n + 1)) - Real.log (E n) =
        2 * Real.log |M n| := by
      simpa [E, M, threeStepTwoBlockMultiplier,
        threeStepSignedTwoBlockMultiplier, energy, threeStepOrbitEnergy,
        Nat.mul_add, Nat.add_assoc] using hinc
    have habsM : |M n| = 1 - (M n + 1) := by
      rw [abs_of_neg hMn]
      ring
    have hlogM : |Real.log (|M n|)| ≤ 2 * |M n + 1| := by
      rw [habsM]
      exact abs_log_one_sub_le_two_abs hMs
    rw [hinc', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |Real.log (|M n|)| ≤ 4 * |M n + 1| := by linarith
      _ ≤ 4 * (C₀ * (H - energy (2 * n))) :=
        mul_le_mul_of_nonneg_left (by simpa [M, energy] using hMt) (by norm_num)
      _ ≤ 4 * (C₀ * (2 * Real.sqrt H * X n)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdefectBound n) hC₀.le) (by norm_num)
      _ = Clog * X n := by dsimp [Clog]; ring
  have hMminus : ∀ᶠ n in atTop, 1 ≤ |M n - 1| := by
    filter_upwards [hMneg] with n hn
    rw [abs_of_neg (by linarith : M n - 1 < 0)]
    linarith
  let c := Real.sqrt (energy 0) / 2
  have hc : 0 < c := div_pos
    (Real.sqrt_pos.2 (threeStepOrbit_energy_pos hblock 0)) (by norm_num)
  obtain ⟨Ndiss, hNdiss⟩ := eventually_atTop.mp hMminus
  have hdiss (n : ℕ) (hn : Ndiss ≤ n) :
      c * E n ≤ X n - X (n + 1) := by
    have hcoord : y (2 * n + 2) i = M n * y (2 * n) i := by
      have hrec := threeStep_two_block_recurrence
        (hblock (2 * n)) (hblock (2 * n + 1)) i
      rw [show 2 * n + 2 = 2 * n + 1 + 1 by omega]
      rw [hrec]
      dsimp [M, threeStepSignedTwoBlockMultiplier, threeStepOrbitEnergy]
      ring
    have hsingle :
        (y (2 * n + 2) i - y (2 * n) i) ^ 2 ≤
          ∑ j, (y (2 * n + 2) j - y (2 * n) j) ^ 2 := by
      simpa using (Finset.single_le_sum (s := Finset.univ)
        (fun j _ ↦ sq_nonneg (y (2 * n + 2) j - y (2 * n) j))
        (Finset.mem_univ i))
    have hfactor : E n ≤ (y (2 * n + 2) i - y (2 * n) i) ^ 2 := by
      rw [hcoord]
      dsimp [E, spectralWeight]
      have hm := hNdiss n hn
      have hsq : 1 ≤ |M n - 1| ^ 2 := by nlinarith [abs_nonneg (M n - 1)]
      rw [show M n * y (2 * n) i - y (2 * n) i =
          (M n - 1) * y (2 * n) i by ring, mul_pow]
      rw [← sq_abs (M n - 1)]
      nlinarith [sq_nonneg (y (2 * n) i)]
    have hchord := threeStep_same_parity_chord
      (hblock (2 * n)) (hblock (2 * n + 1))
    have hsqrtLower : Real.sqrt (energy 0) ≤
        Real.sqrt (energy (2 * n + 1)) :=
      Real.sqrt_le_sqrt (hmono (Nat.zero_le _))
    have hfirst : c * E n ≤
        Real.sqrt (energy (2 * n + 1)) / 2 *
          ∑ j, (y (2 * n + 2) j - y (2 * n) j) ^ 2 := by
      have hsumNonneg : 0 ≤ ∑ j,
          (y (2 * n + 2) j - y (2 * n) j) ^ 2 := by positivity
      have hleft := mul_le_mul_of_nonneg_left
        (hfactor.trans hsingle) hc.le
      have hcoeff : c ≤ Real.sqrt (energy (2 * n + 1)) / 2 := by
        dsimp [c]
        linarith
      exact hleft.trans (mul_le_mul_of_nonneg_right hcoeff hsumNonneg)
    have henergyStep :
        Real.sqrt (energy (2 * n + 1)) - Real.sqrt (energy (2 * n)) =
          Real.sqrt (energy (2 * n + 1)) / 2 *
            ∑ j, (y (2 * n + 2) j - y (2 * n) j) ^ 2 := by
      simpa [energy, threeStepOrbitEnergy, Nat.add_assoc] using hchord
    rw [← henergyStep] at hfirst
    dsimp [X]
    have hsqrtMono := Real.sqrt_le_sqrt
      (hmono (show 2 * n + 1 ≤ 2 * (n + 1) by omega))
    nlinarith
  let N := max Nlog Ndiss
  have hquad := neutral_mass_le_defect_sq hClog hc hXnonneg hXanti
    hEpos hEzero
    (N := N)
    (fun n hn ↦ hlog n ((le_max_left Nlog Ndiss).trans hn))
    (fun n hn ↦ hdiss n ((le_max_right Nlog Ndiss).trans hn))
  refine ⟨Real.exp 1 * Clog / c,
    div_pos (mul_pos (Real.exp_pos 1) hClog) hc, ?_⟩
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simpa [E, X] using hquad n hn⟩

end

end ProofProject
