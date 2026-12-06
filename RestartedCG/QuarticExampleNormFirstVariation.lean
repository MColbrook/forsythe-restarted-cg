module

public import RestartedCG.QuarticExampleNormFirstVariationStatement

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

theorem prescribedNextCoreNormGap (w A B : Fin 6 → ℝ) (h : ℝ)
    (hne : h ≠ 0) (hw : ∑ j, w j = 1) (hcross : ∑ j, w j * (A j * B j) = h) :
    prescribedNextCoreNorm w A B h - h =
      (∑ j, w j * (A j * B j - h) ^ 2) / h := by
  unfold prescribedNextCoreNorm
  have hsum : (∑ j, w j * (A j * B j - h) ^ 2) =
      (∑ j, w j * (A j * B j) ^ 2) - (2 * h) * h + h ^ 2 := by
    calc
      _ = ∑ j, (w j * (A j * B j) ^ 2 - (2 * h) * (w j * (A j * B j)) + h ^ 2 * w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
          ← Finset.mul_sum, hw, mul_one]
  rw [hsum]
  field_simp [hne]
  <;> ring

theorem prescribedNextCoreNormFirstVariation : PrescribedNextCoreNormFirstVariation := by
  intro w A B h dh hn hh hw hA hB hfix hmoment
  let H (t : ℝ) (j : Fin 6) := w t j * (A t j * B t j - h t) ^ 2
  have hV (j : Fin 6) : H 0 j = 0 := by simp [H, hfix j]
  have hD (j : Fin 6) : HasDerivAt (fun t ↦ H t j) 0 0 := by
    have h := (hw j).hasDerivAt.mul
      ((((hA j).hasDerivAt.mul (hB j).hasDerivAt).sub hh).pow 2)
    apply h.congr_deriv
    simp [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hfix j]
  have hSum (s : Finset (Fin 6)) : HasDerivAt (fun t ↦ ∑ j ∈ s, H t j) 0 0 := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change HasDerivAt ((fun t ↦ H t i) + (fun t ↦ ∑ j ∈ s, H t j)) 0 0
      simpa only [zero_add] using (hD i).add ih
  have hSq : HasDerivAt (fun t ↦ (∑ j, H t j) / h t) 0 0 := by
    apply ((hSum Finset.univ).div hh hn).congr_deriv
    have hv : (∑ j, H 0 j) = 0 := by simp [hV]
    simp [hv]
  have he : ∀ᶠ t in 𝓝 (0 : ℝ),
      prescribedNextCoreNorm (w t) (A t) (B t) (h t) = h t + (∑ j, H t j) / h t := by
    filter_upwards [hmoment, hh.continuousAt.eventually_ne hn] with t ht hne
    have hg := prescribedNextCoreNormGap (w t) (A t) (B t) (h t) hne ht.1 ht.2
    change _ - h t = _ at hg
    linarith
  have hD := (hh.add hSq).congr_of_eventuallyEq he
  simpa only [add_zero] using hD

end ForsytheCG
