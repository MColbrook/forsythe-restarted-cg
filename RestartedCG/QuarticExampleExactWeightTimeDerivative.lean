module

public import RestartedCG.QuarticExampleExactWeightTimeDerivativeStatement
public import RestartedCG.QuarticExampleExactWeightedExpansion
public import RestartedCG.QuarticExampleLeadingFieldJet
public import RestartedCG.QuarticExampleWeightedTimeDifferential

@[expose] public section


open Filter Set
open scoped ContDiff Topology

namespace ForsytheCG

open ProofProject

theorem prescribedExactWeightTimeDerivative : PrescribedExactWeightTimeDerivative := by
  intro α c v qStar omega d hd q hq z ha hz
  let G := fun w : Fin 7 → ℝ ↦ prescribedLeadingWeightField d (q,w)
  let R := fun p : ℝ × (Fin 7 → ℝ) ↦ prescribedWeightedRemainder d p.1 (q,p.2)
  let b := ((0 : ℝ),z)
  have hB : 0 ≤ supplementDyadic 3000000 := (zpow_pos (by norm_num) _).le
  have hg : ContinuousAt G z := by
    have hField := (prescribedLeadingWeightFieldDerivativeBounds α c v qStar omega hd
      q hq z ha.le hz.le).1.continuousAt
    have hc : ContinuousAt (fun w : Fin 7 → ℝ ↦ (q,w)) z := by fun_prop
    exact hField.comp (x := z) hc
  apply prescribedWeightedTimeDifferential _ R G z (supplementDyadic 3000000) hB hg
  let a := fun p : ℝ × (Fin 7 → ℝ) ↦ |p.2 0 - α q|
  let u := fun p : ℝ × (Fin 7 → ℝ) ↦ ‖p.2‖
  let τ := fun p : ℝ × (Fin 7 → ℝ) ↦ |p.1|
  have hA : ContinuousAt a b := by unfold a; fun_prop
  have hU : ContinuousAt u b := continuousAt_snd.norm
  have hT : ContinuousAt τ b := continuousAt_fst.abs
  have hT₀ : τ b < supplementDyadic (-2000000) := by
    show |(0 : ℝ)| < _
    rw [abs_zero]
    exact zpow_pos (by norm_num) _
  filter_upwards [hA.eventually (Iio_mem_nhds ha),hU.eventually (Iio_mem_nhds hz),
    hT.eventually (Iio_mem_nhds hT₀)] with w h₁ h₂ h₃
  have hGiven := prescribedExactWeightedExpansion α c v qStar omega hd q hq w.1 w.2
    h₁.le h₂.le h₃.le
  refine ⟨?_, hGiven.2.2.1.le⟩
  unfold prescribedWeightReturnExtended
  split
  · rename_i hzero
    simp [hzero]
  · rename_i hne
    exact hGiven.1 hne

end ForsytheCG
