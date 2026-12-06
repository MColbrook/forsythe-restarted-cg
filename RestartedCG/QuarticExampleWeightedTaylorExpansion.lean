module

public import RestartedCG.QuarticExampleWeightedTaylorExpansionStatement
public import RestartedCG.QuarticExampleTimeTaylor

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 700000 in
theorem prescribedWeightedTaylorExpansion : PrescribedWeightedTaylorExpansion := by
  intro α c v qStar omega d hd q hq t z ha hz ht htz C h0 h1 hE
  let F := (prescribedConjugatedReturn d (q, prescribedWeightScale t z)).2
  let R (m : ℕ) := (prescribedTimeTaylorRemainder d m t (q, z)).2
  have h (n : ℕ) (hn : n ≤ 3) (i : Fin 7) :
      F i = (∑ k ∈ Finset.range (n + 1), t ^ k * C k i) + t ^ (n + 1) * R n i := by
    have he := (prescribedTimeTaylorRemainderBound α c v qStar omega hd q hq t z ha hz ht n hn).1
    let L := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ))
    have hh := congrArg L he
    rw [map_add, map_sum, map_smul] at hh
    change F i = (∑ k ∈ Finset.range (n + 1), L (t ^ k • prescribedTimeTaylorCoefficient d k (q,z))) +
      t ^ (n + 1) * R n i at hh
    have hs : (∑ k ∈ Finset.range (n + 1), L (t ^ k • prescribedTimeTaylorCoefficient d k (q,z))) =
        ∑ k ∈ Finset.range (n + 1), t ^ k * C k i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
      rfl
    rw [hs] at hh
    exact hh
  have hA : F 0 = z 0 + t * C 1 0 + t ^ 2 * R 1 0 := by
    have hh := h 1 (by decide) 0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
      zero_add, pow_one, h0, prescribedRawSheet, Matrix.cons_val_zero] at hh
    exact hh
  have hN (i : Fin 7) (hlo : 1 ≤ i.val) (hhi : i.val ≤ 4) :
      F i = t * z i + t ^ 2 * C 2 i + t ^ 3 * R 2 i := by
    have hc : C 0 i = 0 := by rw [h0]; fin_cases i <;> simp_all [prescribedRawSheet]
    have hh := h 2 (by decide) i
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
      zero_add, pow_one, hc, h1 i hlo hhi] at hh
    exact hh
  have hL (i : Fin 7) (hi : 5 ≤ i.val) :
      F i = t ^ 2 * z i + t ^ 3 * C 3 i + t ^ 4 * R 3 i := by
    have hc : C 0 i = 0 := by rw [h0]; fin_cases i <;> simp_all [prescribedRawSheet]
    have hh := h 3 (by decide) i
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
      zero_add, pow_one, hc, (hE i hi).1, (hE i hi).2, mul_zero] at hh
    exact hh
  funext i
  fin_cases i
  · change F 0 = z 0 + t * (C 1 0 + 0 + 0) +
      t ^ 2 * (R 1 0 + 0 + (1 + t) * 0 + 0 + (2 + t) * 0 + (1 + t)^2 * 0)
    simpa only [add_zero, mul_zero] using hA
  · change (1 + t) * F 1 / t =
        z 1 + t * (0 + (z 1 + C 2 1) + 0) +
        t ^ 2 * (0 + C 2 1 + (1 + t) * R 2 1 + 0 + (2 + t) * 0 + (1 + t)^2 * 0)
    rw [hN 1 (by decide) (by decide)]
    field_simp [htz] <;> ring
  · change (1 + t) * F 2 / t =
        z 2 + t * (0 + (z 2 + C 2 2) + 0) +
        t ^ 2 * (0 + C 2 2 + (1 + t) * R 2 2 + 0 + (2 + t) * 0 + (1 + t)^2 * 0)
    rw [hN 2 (by decide) (by decide)]
    field_simp [htz] <;> ring
  · change (1 + t) * F 3 / t =
        z 3 + t * (0 + (z 3 + C 2 3) + 0) +
        t ^ 2 * (0 + C 2 3 + (1 + t) * R 2 3 + 0 + (2 + t) * 0 + (1 + t)^2 * 0)
    rw [hN 3 (by decide) (by decide)]
    field_simp [htz] <;> ring
  · change (1 + t) * F 4 / t =
        z 4 + t * (0 + (z 4 + C 2 4) + 0) +
        t ^ 2 * (0 + C 2 4 + (1 + t) * R 2 4 + 0 + (2 + t) * 0 + (1 + t)^2 * 0)
    rw [hN 4 (by decide) (by decide)]
    field_simp [htz] <;> ring
  · change (1 + t)^2 * F 5 / t^2 =
        z 5 + t * (0 + 0 + (2 * z 5 + C 3 5)) +
        t^2 * (0 + 0 + (1 + t) * 0 + z 5 + (2 + t) * C 3 5 + (1 + t)^2 * R 3 5)
    rw [hL 5 (by decide)]
    field_simp [htz] <;> ring
  · change (1 + t)^2 * F 6 / t^2 =
        z 6 + t * (0 + 0 + (2 * z 6 + C 3 6)) +
        t^2 * (0 + 0 + (1 + t) * 0 + z 6 + (2 + t) * C 3 6 + (1 + t)^2 * R 3 6)
    rw [hL 6 (by decide)]
    field_simp [htz] <;> ring

end ForsytheCG