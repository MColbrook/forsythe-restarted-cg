module

public import ProofProject.OrderedSpectralReindex
public import ProofProject.ThreeStepCompletionData
public import ProofProject.ThreeStepFiveNodeReindex

@[expose] public section


/-!
# Ordered coordinates on a restart-three completion face

The local five- and six-node geometry uses increasing `Fin n` labels.  This
file transports the canonical completion retraction to those labels and,
conversely, transports convergence there back to the original spectral
orbit.  No dynamics are lost in this bookkeeping step.
-/

namespace ProofProject

noncomputable section

open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The completion spectrum, enumerated in strictly increasing order. -/
def orderedCompletionSpectrum
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hlam : Function.Injective lam)
    (data : ThreeStepCompletionData lam y) {m : ℕ}
    (hcard : data.completion.card = m) : Fin m → ℝ :=
  fun j ↦ lam
    (orderedSpectralIndexEquiv lam
      hlam data.completion hcard j)

/-- The normalized even completion weights in increasing spectral order. -/
def orderedCompletionRetraction
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hlam : Function.Injective lam)
    (data : ThreeStepCompletionData lam y) {m : ℕ}
    (hcard : data.completion.card = m) : ℕ → Fin m → ℝ :=
  fun n j ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j)

/-- The ordered completion spectrum is strictly increasing. -/
theorem orderedCompletionSpectrum_strictMono
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hlam : Function.Injective lam)
    (data : ThreeStepCompletionData lam y) {m : ℕ}
    (hcard : data.completion.card = m) :
    StrictMono (fun j : Fin m ↦ lam
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j)) :=
  orderedSpectralIndexEquiv_strictMono lam hlam data.completion hcard

/-- Convergence of the ordered completion retraction is exactly the local
input needed by the global signed-orbit recovery theorem. -/
theorem threeStepOrbit_even_odd_tendsto_of_orderedCompletionRetraction_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) {m : ℕ}
    (hcard : data.completion.card = m)
    {wStar : Fin m → ℝ}
    (hordered : Tendsto
      (orderedCompletionRetraction hlam data hcard)
      atTop (nhds wStar)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let r : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
  let wSubtype : {i // i ∈ data.completion} → ℝ :=
    fun i ↦ wStar (e.symm i)
  have hsubtype : Tendsto
      (fun n (i : {i // i ∈ data.completion}) ↦ r n i)
      atTop (nhds wSubtype) := by
    have h := tendsto_pi_equiv_symm e hordered
    simpa [orderedCompletionRetraction, e, r, wSubtype] using h
  let wFull : ι → ℝ := fun i ↦
    if hi : i ∈ data.completion then wSubtype ⟨i, hi⟩ else 0
  have hfull : Tendsto r atTop (nhds wFull) := by
    apply tendsto_pi_nhds.2
    intro i
    by_cases hi : i ∈ data.completion
    · have hiT := tendsto_pi_nhds.1 hsubtype ⟨i, hi⟩
      simpa only [wFull, dif_pos hi] using hiT
    · have hzero : (fun n ↦ r n i) = fun _ ↦ 0 := by
        funext n
        exact faceRetraction_supported data.completion
          (spectralWeight (y (2 * n))) i hi
      rw [hzero]
      simpa only [wFull, dif_neg hi] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
          atTop (nhds 0))
  apply threeStepOrbit_even_odd_tendsto_of_completionRetraction_tendsto
    hblock data
  simpa [r] using hfull

end

end ProofProject
