module

public import RestartedCG.FiveNodeRatioLimitStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem fiveNodeRatioLimit : FiveNodeRatioLimit := by
  intro q H K Knext Q h hh hq hH hsub
  have hratio : Tendsto (fun n ↦ K n / Knext n) atTop (𝓝 1) := by
    by_contra hn
    rw [Metric.tendsto_atTop] at hn
    push Not at hn
    obtain ⟨ε, hε, hfar⟩ := hn
    have hfreq : ∃ᶠ n in atTop, ε ≤ dist (K n / Knext n) 1 :=
      frequently_atTop.mpr hfar
    obtain ⟨φ, hφ, hφfar⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, L, hψ, hL, hKL, hKnextL⟩ := hsub φ hφ
    have hlim : Tendsto (fun n ↦ K (φ (ψ n)) / Knext (φ (ψ n))) atTop (𝓝 1) := by
      have hdiv := hKL.div hKnextL hL
      change Tendsto (fun n ↦ K (φ (ψ n)) / Knext (φ (ψ n))) atTop (𝓝 (L / L)) at hdiv
      rwa [div_self hL] at hdiv
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact (not_lt_of_ge (hφfar (ψ N))) (hN N le_rfl)
  have hlim := (hq.div hH hh).mul hratio
  convert hlim using 1
  · funext n
    change q n * K n / (H n * Knext n) = (q n / H n) * (K n / Knext n)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [mul_one]

end ForsytheCG