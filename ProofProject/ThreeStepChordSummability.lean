module

public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Summable same-parity chords for restart three

The exact chord identity turns the squared displacement over two blocks into
an increment of the square root of the energy.  A fixed positive lower energy
bound makes these squared chords summable along the full orbit.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def threeStepSameParityChordSq (y : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, (y (k + 2) i - y k i) ^ 2

theorem threeStepOrbit_sqrt_energy_increment_hasSum
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {H : ℝ} (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    HasSum (fun k ↦
      Real.sqrt (threeStepOrbitEnergy lam y (k + 1)) -
        Real.sqrt (threeStepOrbitEnergy lam y k))
      (Real.sqrt H - Real.sqrt (threeStepOrbitEnergy lam y 0)) := by
  have hnonneg : ∀ k,
      0 ≤ Real.sqrt (threeStepOrbitEnergy lam y (k + 1)) -
        Real.sqrt (threeStepOrbitEnergy lam y k) := by
    intro k
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt
      (threeStepOrbit_energy_mono hblock (Nat.le_succ k)))
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
  have hsqrt : Tendsto
      (fun n ↦ Real.sqrt (threeStepOrbitEnergy lam y n)) atTop
      (nhds (Real.sqrt H)) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto H).comp hH
  have hdiff : Tendsto
      (fun n ↦ Real.sqrt (threeStepOrbitEnergy lam y n) -
        Real.sqrt (threeStepOrbitEnergy lam y 0)) atTop
      (nhds (Real.sqrt H - Real.sqrt (threeStepOrbitEnergy lam y 0))) :=
    hsqrt.sub tendsto_const_nhds
  convert hdiff using 1
  funext n
  simpa using Finset.sum_range_sub
    (fun k ↦ Real.sqrt (threeStepOrbitEnergy lam y k)) n

/-- The sum of squared same-parity displacements is finite. -/
theorem threeStepOrbit_sameParity_chordSq_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    Summable (threeStepSameParityChordSq y) := by
  obtain ⟨H, -, hH⟩ := threeStepOrbit_exists_energy_limit hblock
  let E₀ := threeStepOrbitEnergy lam y 0
  let a := Real.sqrt E₀
  let C := 2 / a
  have hE₀ : 0 < E₀ := threeStepOrbit_energy_pos hblock 0
  have ha : 0 < a := Real.sqrt_pos.2 hE₀
  have hinc : Summable (fun k ↦
      Real.sqrt (threeStepOrbitEnergy lam y (k + 1)) -
        Real.sqrt (threeStepOrbitEnergy lam y k)) :=
    (threeStepOrbit_sqrt_energy_increment_hasSum hblock hH).summable
  have hbound : ∀ k, threeStepSameParityChordSq y k ≤
      C * (Real.sqrt (threeStepOrbitEnergy lam y (k + 1)) -
        Real.sqrt (threeStepOrbitEnergy lam y k)) := by
    intro k
    let S := threeStepSameParityChordSq y k
    let b := Real.sqrt (threeStepOrbitEnergy lam y (k + 1))
    let d := b - Real.sqrt (threeStepOrbitEnergy lam y k)
    have hS : 0 ≤ S := by
      dsimp [S, threeStepSameParityChordSq]
      positivity
    have hab : a ≤ b := by
      exact Real.sqrt_le_sqrt
        (threeStepOrbit_energy_mono hblock (Nat.zero_le (k + 1)))
    have hchord : d = b / 2 * S := by
      simpa [d, b, S, threeStepSameParityChordSq,
        threeStepOrbitEnergy, Nat.add_assoc] using
        threeStep_same_parity_chord (hblock k) (hblock (k + 1))
    have haS : a * S ≤ 2 * d := by
      calc
        a * S ≤ b * S := mul_le_mul_of_nonneg_right hab hS
        _ = 2 * d := by rw [hchord]; ring
    change S ≤ C * d
    calc
      S = a⁻¹ * (a * S) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * (2 * d) :=
        mul_le_mul_of_nonneg_left haS (inv_nonneg.mpr ha.le)
      _ = C * d := by dsimp [C]; ring
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) hbound (hinc.mul_left C)
  dsimp [threeStepSameParityChordSq]
  positivity

end

end ProofProject
