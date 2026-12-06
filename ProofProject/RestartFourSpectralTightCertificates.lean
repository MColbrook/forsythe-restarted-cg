module

public import ProofProject.RestartFourSpectralExternalBridge

@[expose] public section


/-!
# Tight restart-four spectral cells

The raw kernel enclosures and the shared diagonal bracket are imported from
`RestartFourSpectralCertificates`, where they are certified once and reused
by both the coarse and tight interfaces.  The remaining tangent brackets
below use those tighter input cells for the smaller Hopf discriminant margin.
-/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket00_tight_fromCells_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ kp ∈ Icc (4239860 / 1000 : ℝ) (4239881 / 1000 : ℝ),
    ∀ kq ∈ Icc (1997480 / 1000000 : ℝ) (1997483 / 1000000 : ℝ),
    restartFourTangentBracketDiagonalFromCellsArithmetic
        q a h0 h1 x0 kp kq ∈
      Icc (3178867 / 100 : ℝ) (158944 / 5 : ℝ) := by
  restart_four_bracket_from_cells_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket01_tight_fromCells_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ kp ∈ Icc (4604696 / 1000000 : ℝ) (4604699 / 1000000 : ℝ),
    ∀ kq ∈ Icc (6054329 / 1000000 : ℝ) (6054332 / 1000000 : ℝ),
    restartFourTangentBracketOffDiagonalFromCellsArithmetic
        q a h0 h1 x1 x0 kp kq ∈
      Icc (-237143 / 50000 : ℝ) (-237142 / 50000 : ℝ) := by
  restart_four_bracket_from_cells_certificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem restartFourTangentBracket10_tight_fromCells_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ kp ∈ Icc (4604696 / 1000000 : ℝ) (4604699 / 1000000 : ℝ),
    ∀ kq ∈ Icc (6054329 / 1000000 : ℝ) (6054332 / 1000000 : ℝ),
    restartFourTangentBracketOffDiagonalFromCellsArithmetic
        q a h0 h1 x0 x1 kp kq ∈
      Icc (-3846792 / 100 : ℝ) (-3846787 / 100 : ℝ) := by
  restart_four_bracket_from_cells_certificate

theorem restartFourTangentBracket00_tight_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 0) ∈
      Icc (3178867 / 100 : ℝ) (158944 / 5 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hkp := restartFourPDiagonalKernel0_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0
  have hkq := restartFourQDiagonalKernel0_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0
  have hcell := restartFourTangentBracket00_tight_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 _ hkp _ hkq
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketDiagonalSynthetic_eq_reduced hq ha 0] at hcell
  simpa [a, h0, h1, x0] using hcell

theorem restartFourTangentBracket11_tight_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 1) ∈
      Icc (339 / 100 : ℝ) (341 / 100 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkp := restartFourPDiagonalKernel1_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1
  have hkq := restartFourQDiagonalKernel1_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1
  have hcell := restartFourTangentBracket11_tight_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketDiagonalSynthetic_eq_reduced hq ha 1] at hcell
  simpa [a, h0, h1, x1] using hcell

theorem restartFourTangentBracket01_tight_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 0) ∈
      Icc (-237143 / 50000 : ℝ) (-237142 / 50000 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkpRaw := restartFourPOffDiagonalKernel01_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkqRaw := restartFourQOffDiagonalKernel01_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hxne : x1 ≠ x0 := by
    simpa [x0, x1] using restartFourExternalScalar_ne_of_ne hq
      (by decide : (1 : Fin 2) ≠ 0)
  have hkp : restartFourPReducedKernelOffDiagonalSyntheticArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (4604696 / 1000000 : ℝ) (4604699 / 1000000 : ℝ) := by
    rw [restartFourPReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkpRaw
  have hkq : restartFourQReducedKernelOffDiagonalSyntheticArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (6054329 / 1000000 : ℝ) (6054332 / 1000000 : ℝ) := by
    rw [restartFourQReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkqRaw
  have hcell := restartFourTangentBracket01_tight_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketOffDiagonalSynthetic_eq_reduced hq ha
    (by decide : (1 : Fin 2) ≠ 0)] at hcell
  simpa [a, h0, h1, x0, x1] using hcell

theorem restartFourTangentBracket10_tight_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) ∈
      Icc (-3846792 / 100 : ℝ) (-3846787 / 100 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hkp := restartFourPOffDiagonalKernel01_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq := restartFourQOffDiagonalKernel01_tight_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hcell := restartFourTangentBracket10_tight_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketOffDiagonalSynthetic_eq_reduced hq ha
    (by decide : (0 : Fin 2) ≠ 1)] at hcell
  simpa [a, h0, h1, x0, x1] using hcell

end

end ProofProject
