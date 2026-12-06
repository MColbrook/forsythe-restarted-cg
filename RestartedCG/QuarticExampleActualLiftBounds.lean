module

public import RestartedCG.QuarticExampleActualLiftBoundsStatement
public import RestartedCG.QuarticExampleLiftCoefficientBounds
public import RestartedCG.QuarticExampleLiftRootBounds
public import RestartedCG.QuarticExampleCoreLiftBoxes

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedActualIncomingLiftBound : PrescribedActualIncomingLiftBound := by
  intro d hd q hq a ha p qvar u h₀ h₁ c e B hp hB hu hh₀ hh₁ hc
  dsimp only
  intro hPhase j
  obtain ⟨_, hRoots⟩ := prescribedLiftRootBounds d hd q hq a ha p qvar u h₀ h₁ c e B
    hB hu hh₀ hh₁ hc hPhase
  have h := prescribedLiftCoefficientBounds p ((2 : ℝ) ^ 30 * B) hp (by positivity)
    (fun i ↦ (hRoots i).2) j
  simpa only [← mul_assoc, ← pow_add] using h

theorem prescribedNodalIncomingLiftBound : PrescribedNodalIncomingLiftBound := by
  intro α c₀ v qStar omega
  dsimp only
  intro q hq a ha p u h₀ h₁ c B hDegree hB hu hh₀ hh₁ hc hRootFormula j
  let d := restartFourDataOf α c₀ v qStar omega
  let Δ := restartFourDelta d q
  obtain ⟨hΔa, _, hΔr⟩ := prescribedCoreLiftBoxes α c₀ v qStar omega q hq a ha
  have hValues (i : Fin 4) : |p.eval (restartFourPRoot i)| ≤ (2 : ℝ) ^ 15 * B := by
    let r := restartFourPRoot i
    let Qr := (restartFourQ q).eval r
    obtain ⟨hr, hdiff, hQ⟩ := prescribedLiftRootSeparation q hq a ha i
    change 1 / 2 < |r - a| at hdiff
    change 1 < |Qr| at hQ
    change |p.eval r| ≤ _
    rw [hRootFormula i]
    change |(Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u) / Qr| ≤ _
    rw [abs_div]
    apply (div_le_iff₀ (zero_lt_one.trans hQ)).2
    have hH : |h₀ + h₁ * r| ≤ 5 * B := by
      calc
        _ ≤ |h₀| + |h₁| * |r| := by simpa only [abs_mul] using abs_add_le h₀ (h₁ * r)
        _ ≤ B + B * 4 := add_le_add hh₀ (mul_le_mul hh₁ hr (abs_nonneg _) hB)
        _ = _ := by ring
    have hD : |(Δ.eval r - Δ.eval a) / (r - a)| ≤ 2 * ((2 : ℝ) ^ 12 + 2 ^ 8) := by
      rw [abs_div]
      apply (div_le_iff₀ (by linarith only [hdiff])).2
      exact (abs_sub _ _).trans ((add_le_add (hΔr i) hΔa).trans (by linarith only [hdiff]))
    have hNumerator :
        |Δ.eval r * (h₀ + h₁ * r) + c + ((Δ.eval r - Δ.eval a) / (r - a)) * u| ≤
          (2 : ℝ) ^ 12 * (5 * B) + B + (2 * (2 ^ 12 + 2 ^ 8)) * B := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · apply (abs_add_le _ _).trans (add_le_add ?_ hc)
        rw [abs_mul]
        exact mul_le_mul (hΔr i) hH (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul hD hu (abs_nonneg _) (by positivity)
    exact hNumerator.trans (by nlinarith only [hQ, hB, mul_nonneg hB (sub_nonneg.mpr hQ.le)])
  have h := prescribedLiftCoefficientBoundsTight p ((2 : ℝ) ^ 15 * B) hDegree (by positivity) hValues j
  convert h using 1
  ring

theorem prescribedActualIncomingLiftBoundTight : PrescribedActualIncomingLiftBoundTight := by
  intro α c₀ v qStar omega
  dsimp only
  intro hd q hq a ha p qvar u h₀ h₁ c e B hDegree hB hu hh₀ hh₁ hc hPhase j
  let d := restartFourDataOf α c₀ v qStar omega
  obtain ⟨_, hRootFormula⟩ := prescribedLiftRootBounds d hd q hq a ha p qvar u h₀ h₁ c e B
    hB hu hh₀ hh₁ hc hPhase
  exact prescribedNodalIncomingLiftBound α c₀ v qStar omega q hq a ha p u h₀ h₁ c B
    hDegree hB hu hh₀ hh₁ hc (fun i ↦ (hRootFormula i).1) j

end ForsytheCG

#print axioms ForsytheCG.prescribedActualIncomingLiftBound
#print axioms ForsytheCG.prescribedActualIncomingLiftBoundTight
#print axioms ForsytheCG.prescribedNodalIncomingLiftBound
