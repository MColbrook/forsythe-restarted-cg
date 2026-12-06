module

public import RestartedCG.CanonicalLimitPhasesStatement
public import RestartedCG.SupportedWeightReturn
public import RestartedCG.CanonicalParityTransfer

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalLimitPhases.{u} : CanonicalLimitPhases.{u} := by
  intro ι _ s lam w Pe Po h T H P hs hlam hlamPos hw hwSum hOrb hSupport hHlim hPe hPo p φ hφ hp
  let ψ₀ (n : ℕ) := 2 * φ n
  let ψ₁ (n : ℕ) := 2 * φ n + 1
  have hψ₀ : StrictMono ψ₀ := fun a b hab ↦ Nat.mul_lt_mul_of_pos_left (hφ hab) (by decide)
  have hψ₁ : StrictMono ψ₁ := fun a b hab ↦ Nat.succ_lt_succ (hψ₀ hab)
  obtain ⟨e, he⟩ := hSupport p ψ₀ hψ₀ hp
  have hpW (i : ι) : 0 ≤ p i :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_pi_nhds.mp hp i) (fun n ↦ hw (ψ₀ n) i)
  have hphase := canonicalSupportedSinglePhase s lam p hs hlam hlamPos hpW e he
  have hT : AnalyticAt ℝ T p :=
    analyticAt_generalMonicSquaredWeightMap s lam hphase.det_pos.ne' hphase.monic_energy_pos.ne'
  have hpOdd : Tendsto (fun n ↦ w (2 * φ n + 1)) atTop (𝓝 (T p)) := by
    have h := hT.continuousAt.tendsto.comp hp
    have heq (n : ℕ) : T (w (2 * φ n)) = w (2 * φ n + 1) := (hOrb _).symm
    simpa only [Function.comp_def, heq] using h
  obtain ⟨e', he'⟩ := hSupport (T p) ψ₁ hψ₁ hpOdd
  have hTpW : ∀ i, 0 ≤ T p i := by
    intro i
    change 0 ≤ p i * (P p).eval (lam i) ^ 2 / H p
    exact div_nonneg (mul_nonneg (hpW i) (sq_nonneg _)) hphase.monic_energy_pos.le
  have hphase' := canonicalSupportedSinglePhase s lam (T p) hs hlam hlamPos hTpW e' he'
  refine ⟨hphase, hphase', hpOdd, ?_, ?_, ?_, ?_⟩
  · ext j
    have h := (canonicalCoeffContinuousAt s lam p hphase.det_pos.ne' j).tendsto.comp hp
    exact tendsto_nhds_unique h ((hPe j).comp hφ.tendsto_atTop)
  · ext j
    have h := (canonicalCoeffContinuousAt s lam (T p) hphase'.det_pos.ne' j).tendsto.comp hpOdd
    exact tendsto_nhds_unique h ((hPo j).comp hφ.tendsto_atTop)
  · have h := hphase.monic_energy_analytic.continuousAt.tendsto.comp hp
    exact tendsto_nhds_unique h (hHlim.comp hψ₀.tendsto_atTop)
  · have h := hphase'.monic_energy_analytic.continuousAt.tendsto.comp hpOdd
    exact tendsto_nhds_unique h (hHlim.comp hψ₁.tendsto_atTop)

end RestartedCG
