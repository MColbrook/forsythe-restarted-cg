module

public import RestartedCG.QuarticExampleExactWeightedExpansionStatement
public import RestartedCG.QuarticExampleWeightedRemainder
public import RestartedCG.QuarticExampleWeightedTaylorExpansion
public import RestartedCG.QuarticExampleFirstTimeJets
public import RestartedCG.QuarticExampleExteriorTimeJets

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1000000 in
theorem prescribedExactWeightedExpansion : PrescribedExactWeightedExpansion := by
  intro α c v qStar omega d hd q hq t z ha hz ht R
  let x : ℝ × (Fin 7 → ℝ) := (q,z)
  obtain ⟨h0,h1,h2,hN⟩ := prescribedFirstTimeJets α c v qStar omega hd q hq z ha hz
  have hE (g : Fin 2) := prescribedExteriorTimeJets α c v qStar omega hd q hq z ha hz g
  have hCore (i : Fin 7) (hlo : 1 ≤ i.val) (hhi : i.val ≤ 4) :
      (prescribedTimeTaylorCoefficient d 1 x).2 i = z i := by
    fin_cases i
    · norm_num at hlo
    · exact hN 0
    · exact hN 1
    · exact hN 2
    · exact hN 3
    · norm_num at hhi
    · norm_num at hhi
  have hExt (i : Fin 7) (hi : 5 ≤ i.val) :
      (prescribedTimeTaylorCoefficient d 1 x).2 i = 0 ∧
      (prescribedTimeTaylorCoefficient d 2 x).2 i = z i := by
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · norm_num at hi
    · exact ⟨(hE 0).1, (hE 0).2.1⟩
    · exact ⟨(hE 1).1, (hE 1).2.1⟩
  let b := prescribedChartBase x
  let V := prescribedWeightOneDirections x
  let E := prescribedWeightTwoDirections x
  let A := fderiv ℝ (prescribedConjugatedReturn d) b
  let B := fderiv ℝ (fderiv ℝ (prescribedConjugatedReturn d)) b
  have hHalf (i : Fin 7) : ((2 : ℝ)⁻¹ • B V V).2 i = (2 : ℝ)⁻¹ * (B V V).2 i := rfl
  have hField : prescribedWeightedTimeField d x = prescribedLeadingWeightField d x := by
    funext i
    fin_cases i
    · change (prescribedTimeTaylorCoefficient d 1 x).2 0 + 0 + 0 = (A V).2 0
      rw [show prescribedTimeTaylorCoefficient d 1 x = A V from h1]
      simp
    · change 0 + (z 1 + (prescribedTimeTaylorCoefficient d 2 x).2 1) + 0 =
        z 1 + (B V V).2 1 / 2 + (A E).2 1
      rw [show prescribedTimeTaylorCoefficient d 2 x = (2 : ℝ)⁻¹ • B V V + A E from h2]
      simp only [zero_add,add_zero,Prod.snd_add,Pi.add_apply]
      rw [hHalf]
      ring
    · change 0 + (z 2 + (prescribedTimeTaylorCoefficient d 2 x).2 2) + 0 =
        z 2 + (B V V).2 2 / 2 + (A E).2 2
      rw [show prescribedTimeTaylorCoefficient d 2 x = (2 : ℝ)⁻¹ • B V V + A E from h2]
      simp only [zero_add,add_zero,Prod.snd_add,Pi.add_apply]
      rw [hHalf]
      ring
    · change 0 + (z 3 + (prescribedTimeTaylorCoefficient d 2 x).2 3) + 0 =
        z 3 + (B V V).2 3 / 2 + (A E).2 3
      rw [show prescribedTimeTaylorCoefficient d 2 x = (2 : ℝ)⁻¹ • B V V + A E from h2]
      simp only [zero_add,add_zero,Prod.snd_add,Pi.add_apply]
      rw [hHalf]
      ring
    · change 0 + (z 4 + (prescribedTimeTaylorCoefficient d 2 x).2 4) + 0 =
        z 4 + (B V V).2 4 / 2 + (A E).2 4
      rw [show prescribedTimeTaylorCoefficient d 2 x = (2 : ℝ)⁻¹ • B V V + A E from h2]
      simp only [zero_add,add_zero,Prod.snd_add,Pi.add_apply]
      rw [hHalf]
      ring
    · change 0 + 0 + (2 * z 5 + (prescribedTimeTaylorCoefficient d 3 x).2 5) =
        z 5 * (2 + (B V (prescribedExteriorUnit 0)).2 5)
      rw [show (prescribedTimeTaylorCoefficient d 3 x).2 5 =
        z 5 * (B V (prescribedExteriorUnit 0)).2 5 from (hE 0).2.2]
      ring
    · change 0 + 0 + (2 * z 6 + (prescribedTimeTaylorCoefficient d 3 x).2 6) =
        z 6 * (2 + (B V (prescribedExteriorUnit 1)).2 6)
      rw [show (prescribedTimeTaylorCoefficient d 3 x).2 6 =
        z 6 * (B V (prescribedExteriorUnit 1)).2 6 from (hE 1).2.2]
      ring

  refine ⟨fun hn ↦ ?_, prescribedWeightedRemainderBounds α c v qStar omega hd q hq t z ha hz ht⟩
  have hn' := prescribedWeightedTaylorExpansion α c v qStar omega hd q hq t z ha hz ht hn
    (congrArg Prod.snd h0) hCore hExt
  rw [← hField]
  exact hn'

end ForsytheCG
