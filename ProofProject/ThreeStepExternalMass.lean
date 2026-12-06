module

public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Summable mass away from the limiting restart-three completion

The exact variance identity already contains the needed external estimate.
If the limiting two-block multiplier numerator at a node differs from the
limiting energy, its squared defect is eventually bounded below.  The weight
at that node is consequently bounded by a constant times one energy
increment, so it is summable.  This avoids a separate completion-polynomial
variation argument.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- Indices whose spectral values do not satisfy the limiting completion
equation.  Keeping indices rather than values makes repeated spectral values
harmless; the final spectral compression later removes those repetitions. -/
def threeStepExternalIndices (lam : ι → ℝ)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦
    threeStepLimitEval cEven (lam i) * threeStepLimitEval cOdd (lam i) ≠ H

/-- Total squared mass outside the limiting completion. -/
def threeStepExternalMass (lam : ι → ℝ)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ threeStepExternalIndices lam cEven cOdd H, spectralWeight z i

/-- A parity-generic external-mass estimate.  The index map `φ` selects the
blocks on one parity; the caller only has to provide convergence of the
corresponding block products and energies. -/
theorem threeStepOrbit_weight_summable_of_limiting_defect
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (i : ι) {φ : ℕ → ℕ} {L H : ℝ}
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (φ n)) (y (φ n + 1)) (lam i))
      atTop (nhds L))
    (henergy : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (φ n + 1)) atTop (nhds H))
    (hne : L ≠ H)
    (hinc : Summable (fun n ↦
      threeStepOrbitEnergy lam y (φ n + 1) -
        threeStepOrbitEnergy lam y (φ n))) :
    Summable (fun n ↦ spectralWeight (y (φ n)) i) := by
  let B : ℝ := ∑ j, |lam j| ^ 6
  let d : ℝ := L - H
  have hdne : d ≠ 0 := sub_ne_zero.mpr hne
  have hdsq : 0 < d ^ 2 := sq_pos_of_ne_zero hdne
  have hdefect : Tendsto
      (fun n ↦
        threeStepBlockProduct lam (y (φ n)) (y (φ n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (φ n + 1))
      atTop (nhds d) := by
    simpa [d] using hq.sub henergy
  have hdefectSq : Tendsto
      (fun n ↦
        (threeStepBlockProduct lam (y (φ n)) (y (φ n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (φ n + 1)) ^ 2)
      atTop (nhds (d ^ 2)) := hdefect.pow 2
  have hhalf : d ^ 2 / 2 < d ^ 2 := by linarith
  have hnear : ∀ᶠ x : ℝ in nhds (d ^ 2), d ^ 2 / 2 < x :=
    eventually_gt_nhds hhalf
  have hdefectLower : ∀ᶠ n in atTop,
      d ^ 2 / 2 ≤
        (threeStepBlockProduct lam (y (φ n)) (y (φ n + 1)) (lam i) -
          threeStepOrbitEnergy lam y (φ n + 1)) ^ 2 := by
    exact (hdefectSq.eventually hnear).mono fun _ hn ↦ hn.le
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hCnonneg : 0 ≤ 2 * B / d ^ 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdefectLower
  have hshift : Summable (fun n ↦
      (2 * B / d ^ 2) *
        (threeStepOrbitEnergy lam y (φ (n + N) + 1) -
          threeStepOrbitEnergy lam y (φ (n + N)))) := by
    have hshiftInc : Summable (fun n ↦
        threeStepOrbitEnergy lam y (φ (n + N) + 1) -
          threeStepOrbitEnergy lam y (φ (n + N))) := by
      have hinj : Function.Injective (fun n : ℕ ↦ n + N) := by
        intro a b hab
        exact Nat.add_right_cancel hab
      simpa [Function.comp_def] using hinc.comp_injective hinj
    exact hshiftInc.mul_left _
  apply (summable_nat_add_iff N).1
  refine Summable.of_nonneg_of_le
    (fun n ↦ sq_nonneg (y (φ (n + N)) i)) (fun n ↦ ?_) hshift
  let w := spectralWeight (y (φ (n + N))) i
  let q := threeStepBlockProduct lam
    (y (φ (n + N))) (y (φ (n + N) + 1)) (lam i)
  let E₀ := threeStepOrbitEnergy lam y (φ (n + N))
  let E₁ := threeStepOrbitEnergy lam y (φ (n + N) + 1)
  have hw : 0 ≤ w := by dsimp [w, spectralWeight]; positivity
  have hdelta : 0 ≤ E₁ - E₀ := sub_nonneg.mpr
    (threeStepOrbit_energy_mono hblock (Nat.le_succ _))
  have hEupper : E₁ ≤ B := by
    exact threeStepEnergy_uniform_upper (hblock (φ (n + N) + 1))
  have hterm : w * (q - E₁) ^ 2 ≤ E₁ * (E₁ - E₀) := by
    have hsingle :
        spectralWeight (y (φ (n + N))) i *
            (threeStepBlockProduct lam (y (φ (n + N)))
                (y (φ (n + N) + 1)) (lam i) -
              threeStepEnergy lam (y (φ (n + N) + 1))) ^ 2 ≤
          ∑ j, spectralWeight (y (φ (n + N))) j *
            (threeStepBlockProduct lam (y (φ (n + N)))
                (y (φ (n + N) + 1)) (lam j) -
              threeStepEnergy lam (y (φ (n + N) + 1))) ^ 2 := by
      refine Finset.single_le_sum
        (s := Finset.univ)
        (f := fun j ↦ spectralWeight (y (φ (n + N))) j *
          (threeStepBlockProduct lam (y (φ (n + N)))
              (y (φ (n + N) + 1)) (lam j) -
            threeStepEnergy lam (y (φ (n + N) + 1))) ^ 2)
        (fun j _ ↦ ?_) (Finset.mem_univ i)
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [threeStep_energy_variance_sum
      (hblock (φ (n + N))) (hblock (φ (n + N) + 1))] at hsingle
    simpa [w, q, E₀, E₁, threeStepOrbitEnergy] using hsingle
  have hlower : d ^ 2 / 2 ≤ (q - E₁) ^ 2 := by
    simpa [q, E₁, threeStepOrbitEnergy] using hN (n + N) (by omega)
  have hweighted : w * (d ^ 2 / 2) ≤ E₁ * (E₁ - E₀) :=
    (mul_le_mul_of_nonneg_left hlower hw).trans hterm
  have henergyBound : E₁ * (E₁ - E₀) ≤ B * (E₁ - E₀) :=
    mul_le_mul_of_nonneg_right hEupper hdelta
  change w ≤ (2 * B / d ^ 2) * (E₁ - E₀)
  calc
    w = (2 / d ^ 2) * (w * (d ^ 2 / 2)) := by
      field_simp [hdne]
      <;> ring
    _ ≤ (2 / d ^ 2) * (E₁ * (E₁ - E₀)) := by
      exact mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ ≤ (2 / d ^ 2) * (B * (E₁ - E₀)) := by
      exact mul_le_mul_of_nonneg_left henergyBound (by positivity)
    _ = (2 * B / d ^ 2) * (E₁ - E₀) := by ring

/-- Every even-parity coordinate outside the limiting completion has summable
mass. -/
theorem threeStepOrbit_external_even_weight_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (i : ι)
    (hi : threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) ≠ H) :
    Summable (fun n ↦ spectralWeight (y (2 * n)) i) := by
  apply threeStepOrbit_weight_summable_of_limiting_defect hblock i
    (φ := fun n ↦ 2 * n)
    (L := threeStepLimitEval cEven (lam i) *
      threeStepLimitEval cOdd (lam i)) (H := H)
  · exact hqEven (lam i)
  · simpa [Function.comp_def] using
      hH.comp
        ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  · exact hi
  · have hinc := (threeStepOrbit_energy_increment_hasSum hblock hH).summable
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) :=
      (strictMono_id.const_mul (by omega : 0 < 2)).injective
    simpa [Function.comp_def] using hinc.comp_injective hinj

/-- Every odd-parity coordinate outside the limiting completion has summable
mass. -/
theorem threeStepOrbit_external_odd_weight_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqOdd : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (i : ι)
    (hi : threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) ≠ H) :
    Summable (fun n ↦ spectralWeight (y (2 * n + 1)) i) := by
  apply threeStepOrbit_weight_summable_of_limiting_defect hblock i
    (φ := fun n ↦ 2 * n + 1)
    (L := threeStepLimitEval cEven (lam i) *
      threeStepLimitEval cOdd (lam i)) (H := H)
  · exact hqOdd (lam i)
  · simpa [Function.comp_def, Nat.add_assoc] using
      hH.comp
        ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 2).tendsto_atTop
  · exact hi
  · have hinc := (threeStepOrbit_energy_increment_hasSum hblock hH).summable
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).injective
    simpa [Function.comp_def] using hinc.comp_injective hinj

end

end ProofProject
