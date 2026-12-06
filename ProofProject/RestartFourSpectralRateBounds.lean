module

public import ProofProject.RestartFourSpectralTightCertificates

@[expose] public section


/-!
# Actual restart-four tangent-rate bounds from the spectral brackets

The spectral certificates bound a bracket which differs from the actual
tangent rate by the fixed negative scale `-2 / restartFourC`.  This file
transports the four certified bracket intervals across that exact identity.
-/

namespace ProofProject

noncomputable section

open Set

theorem restartFourDirectTangentRate_eq_scaledTangentBracket
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2) :
    restartFourDirectTangentRate q a h g =
      (-2 / restartFourC) *
        restartFourTangentBracketReducedArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h) := by
  rw [restartFourDirectTangentRate_eq_plusArithmetic hq ha,
    restartFourTangentRatePlus_eq_bracketReducedArithmetic]

lemma restartFourDirectTangentRate_mem_of_tangentBracket_mem
    {q a lo hi : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2)
    (hbracket :
      restartFourTangentBracketReducedArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h) ∈ Icc lo hi) :
    restartFourDirectTangentRate q a h g ∈
      Icc ((-2 / restartFourC) * hi) ((-2 / restartFourC) * lo) := by
  rw [restartFourDirectTangentRate_eq_scaledTangentBracket hq ha]
  have hscale : (-2 / restartFourC : ℝ) ≤ 0 := by
    norm_num [restartFourC]
  exact ⟨mul_le_mul_of_nonpos_left hbracket.2 hscale,
    mul_le_mul_of_nonpos_left hbracket.1 hscale⟩

theorem restartFourDirectTangentRate00_exactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0 ∈
      Icc ((-2 / restartFourC) * (31790 : ℝ))
        ((-2 / restartFourC) * (31788 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket00_certified hb hq

theorem restartFourDirectTangentRate01_exactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1 ∈
      Icc ((-2 / restartFourC) * (-4 : ℝ))
        ((-2 / restartFourC) * (-5 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket01_certified hb hq

theorem restartFourDirectTangentRate10_exactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0 ∈
      Icc ((-2 / restartFourC) * (-38465 : ℝ))
        ((-2 / restartFourC) * (-38470 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket10_certified hb hq

theorem restartFourDirectTangentRate11_exactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1 ∈
      Icc ((-2 / restartFourC) * (4 : ℝ))
        ((-2 / restartFourC) * (3 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket11_certified hb hq

/-! Exact images of the four tight bracket certificates.  The endpoint order
reverses because `-2 / restartFourC` is negative. -/

theorem restartFourDirectTangentRate00_tightExactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0 ∈
      Icc ((-2 / restartFourC) * (158944 / 5 : ℝ))
        ((-2 / restartFourC) * (3178867 / 100 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket00_tight_certified hb hq

theorem restartFourDirectTangentRate01_tightExactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1 ∈
      Icc ((-2 / restartFourC) * (-237142 / 50000 : ℝ))
        ((-2 / restartFourC) * (-237143 / 50000 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket01_tight_certified hb hq

theorem restartFourDirectTangentRate10_tightExactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0 ∈
      Icc ((-2 / restartFourC) * (-3846787 / 100 : ℝ))
        ((-2 / restartFourC) * (-3846792 / 100 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket10_tight_certified hb hq

theorem restartFourDirectTangentRate11_tightExactBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1 ∈
      Icc ((-2 / restartFourC) * (341 / 100 : ℝ))
        ((-2 / restartFourC) * (339 / 100 : ℝ)) := by
  apply restartFourDirectTangentRate_mem_of_tangentBracket_mem hq
    (restartFourCriticalAlpha_spec hb hq).1
  exact restartFourTangentBracket11_tight_certified hb hq

/-! Simple outward-rounded millionth-scale endpoints for arithmetic. -/

theorem restartFourDirectTangentRate00_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0 ∈
      Icc (-202764660495 / 1000000 : ℝ)
        (-202763831289 / 1000000 : ℝ) := by
  have h := restartFourDirectTangentRate00_tightExactBounds hb hq
  constructor
  · calc
      (-202764660495 / 1000000 : ℝ) ≤
          (-2 / restartFourC) * (158944 / 5) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 ≤
          (-2 / restartFourC) * (3178867 / 100) := h.2
      _ ≤ (-202763831289 / 1000000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate01_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1 ∈
      Icc (30252175 / 1000000 : ℝ) (30252303 / 1000000 : ℝ) := by
  have h := restartFourDirectTangentRate01_tightExactBounds hb hq
  constructor
  · calc
      (30252175 / 1000000 : ℝ) ≤
          (-2 / restartFourC) * (-237142 / 50000) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 ≤
          (-2 / restartFourC) * (-237143 / 50000) := h.2
      _ ≤ (30252303 / 1000000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate10_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0 ∈
      Icc (245367066403 / 1000000 : ℝ)
        (245367385328 / 1000000 : ℝ) := by
  have h := restartFourDirectTangentRate10_tightExactBounds hb hq
  constructor
  · calc
      (245367066403 / 1000000 : ℝ) ≤
          (-2 / restartFourC) * (-3846787 / 100) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 ≤
          (-2 / restartFourC) * (-3846792 / 100) := h.2
      _ ≤ (245367385328 / 1000000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate11_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1 ∈
      Icc (-21750664 / 1000000 : ℝ) (-21623093 / 1000000 : ℝ) := by
  have h := restartFourDirectTangentRate11_tightExactBounds hb hq
  constructor
  · calc
      (-21750664 / 1000000 : ℝ) ≤
          (-2 / restartFourC) * (341 / 100) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 ≤
          (-2 / restartFourC) * (339 / 100) := h.2
      _ ≤ (-21623093 / 1000000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate00_integerBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0 ∈
      Icc (-202773 : ℝ) (-202759 : ℝ) := by
  have h := restartFourDirectTangentRate00_exactBounds hb hq
  constructor
  · calc
      (-202773 : ℝ) ≤ (-2 / restartFourC) * 31790 := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 ≤
          (-2 / restartFourC) * 31788 := h.2
      _ ≤ (-202759 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate01_integerBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1 ∈
      Icc (25 : ℝ) (32 : ℝ) := by
  have h := restartFourDirectTangentRate01_exactBounds hb hq
  constructor
  · calc
      (25 : ℝ) ≤ (-2 / restartFourC) * (-4) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 ≤
          (-2 / restartFourC) * (-5) := h.2
      _ ≤ (32 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate10_integerBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0 ∈
      Icc (245348 : ℝ) (245381 : ℝ) := by
  have h := restartFourDirectTangentRate10_exactBounds hb hq
  constructor
  · calc
      (245348 : ℝ) ≤ (-2 / restartFourC) * (-38465) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 ≤
          (-2 / restartFourC) * (-38470) := h.2
      _ ≤ (245381 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate11_integerBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1 ∈
      Icc (-26 : ℝ) (-19 : ℝ) := by
  have h := restartFourDirectTangentRate11_exactBounds hb hq
  constructor
  · calc
      (-26 : ℝ) ≤ (-2 / restartFourC) * 4 := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 ≤
          (-2 / restartFourC) * 3 := h.2
      _ ≤ (-19 : ℝ) := by
        norm_num [restartFourC]

/-! The following milliscale rational enclosures retain essentially all of
the information in the four bracket intervals while being convenient for
ordinary ordered-ring arguments. -/

theorem restartFourDirectTangentRate00_milliBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 0 ∈
      Icc (-202772315 / 1000 : ℝ) (-202759557 / 1000 : ℝ) := by
  have h := restartFourDirectTangentRate00_exactBounds hb hq
  constructor
  · calc
      (-202772315 / 1000 : ℝ) ≤
          (-2 / restartFourC) * 31790 := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 0 ≤
          (-2 / restartFourC) * 31788 := h.2
      _ ≤ (-202759557 / 1000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate01_milliBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 0 1 ∈
      Icc (25513 / 1000 : ℝ) (31893 / 1000 : ℝ) := by
  have h := restartFourDirectTangentRate01_exactBounds hb hq
  constructor
  · calc
      (25513 / 1000 : ℝ) ≤ (-2 / restartFourC) * (-4) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 0 1 ≤
          (-2 / restartFourC) * (-5) := h.2
      _ ≤ (31893 / 1000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate10_milliBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 0 ∈
      Icc (245348760 / 1000 : ℝ) (245380653 / 1000 : ℝ) := by
  have h := restartFourDirectTangentRate10_exactBounds hb hq
  constructor
  · calc
      (245348760 / 1000 : ℝ) ≤
          (-2 / restartFourC) * (-38465) := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 0 ≤
          (-2 / restartFourC) * (-38470) := h.2
      _ ≤ (245380653 / 1000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectTangentRate11_milliBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectTangentRate q (restartFourCriticalAlpha hb q) 1 1 ∈
      Icc (-25514 / 1000 : ℝ) (-19135 / 1000 : ℝ) := by
  have h := restartFourDirectTangentRate11_exactBounds hb hq
  constructor
  · calc
      (-25514 / 1000 : ℝ) ≤ (-2 / restartFourC) * 4 := by
        norm_num [restartFourC]
      _ ≤ restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 := h.1
  · calc
      restartFourDirectTangentRate q
          (restartFourCriticalAlpha hb q) 1 1 ≤
          (-2 / restartFourC) * 3 := h.2
      _ ≤ (-19135 / 1000 : ℝ) := by
        norm_num [restartFourC]

theorem restartFourDirectNormal0_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectNormal q (restartFourCriticalAlpha hb q) 0 ∈
      Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ) := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  rw [restartFourDirectNormal_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : restartFourCriticalAlpha hb q ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  exact restartFourCritical_alphaDeriv_normal0_raw q hq'
    (restartFourCriticalAlpha hb q) ha' _
      (restartFourCritical_externalZero_mem hq)

theorem restartFourDirectNormal1_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDirectNormal q (restartFourCriticalAlpha hb q) 1 ∈
      Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ) := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  rw [restartFourDirectNormal_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : restartFourCriticalAlpha hb q ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  exact restartFourCritical_alphaDeriv_normal1_raw q hq'
    (restartFourCriticalAlpha hb q) ha' _
      (restartFourCritical_externalOne_mem hq)

private lemma mul_mem_Icc_of_nonneg_of_nonneg
    {a b c d x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : x * y ∈ Icc (a * c) (b * d) := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hy0 : 0 ≤ y := hc.trans hy.1
  exact ⟨mul_le_mul hx.1 hy.1 hc hx0,
    mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)⟩

private lemma mul_mem_Icc_of_nonneg_of_nonpos
    {a b c d x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ha : 0 ≤ a) (hd : d ≤ 0) : x * y ∈ Icc (b * c) (a * d) := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  constructor
  · exact (mul_le_mul_of_nonpos_right hx.2 ((hy.1.trans hy.2).trans hd)).trans
      (mul_le_mul_of_nonneg_left hy.1 hx0)
  · exact (mul_le_mul_of_nonneg_left hy.2 hx0).trans
      (mul_le_mul_of_nonpos_right hx.1 hd)

theorem restartFourCriticalDirectionalRate0_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 0 ∈
      Icc (1141 : ℝ) (5586 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let n0 := restartFourDirectNormal q a 0
  let n1 := restartFourDirectNormal q a 1
  let r00 := restartFourDirectTangentRate q a 0 0
  let r01 := restartFourDirectTangentRate q a 0 1
  have hn0 : n0 ∈ Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ) := by
    simpa [a, n0] using restartFourDirectNormal0_spectralBounds hb hq
  have hn1 : n1 ∈ Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ) := by
    simpa [a, n1] using restartFourDirectNormal1_spectralBounds hb hq
  have hr00 : r00 ∈
      Icc (-202772315 / 1000 : ℝ) (-202759557 / 1000 : ℝ) := by
    simpa [a, r00] using restartFourDirectTangentRate00_milliBounds hb hq
  have hr01 : r01 ∈ Icc (25513 / 1000 : ℝ) (31893 / 1000 : ℝ) := by
    simpa [a, r01] using restartFourDirectTangentRate01_milliBounds hb hq
  have hm0 : -n0 ∈ Icc (664656 / 1000 : ℝ) (664658 / 1000 : ℝ) := by
    constructor <;> linarith [hn0.1, hn0.2]
  have hfirst := mul_mem_Icc_of_nonneg_of_nonpos hn1 hr00
    (by norm_num) (by norm_num)
  have hsecond := mul_mem_Icc_of_nonneg_of_nonneg hm0 hr01
    (by norm_num) (by norm_num)
  have hsum : n1 * r00 + (-n0) * r01 ∈
      Icc
        ((78 / 1000 : ℝ) * (-202772315 / 1000) +
          (664656 / 1000) * (25513 / 1000))
        ((77 / 1000 : ℝ) * (-202759557 / 1000) +
          (664658 / 1000) * (31893 / 1000)) :=
    ⟨add_le_add hfirst.1 hsecond.1, add_le_add hfirst.2 hsecond.2⟩
  have hrate :
      restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 0 =
        n1 * r00 + (-n0) * r01 := by
    simp [restartFourCriticalDirectionalRate, restartFourCriticalDirection,
      Fin.sum_univ_two, a, n0, n1, r00, r01]
  rw [hrate]
  exact ⟨(by norm_num at hsum ⊢; linarith),
    (by norm_num at hsum ⊢; linarith)⟩

theorem restartFourCriticalDirectionalRate1_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 1 ∈
      Icc (1933 : ℝ) (6422 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let n0 := restartFourDirectNormal q a 0
  let n1 := restartFourDirectNormal q a 1
  let r10 := restartFourDirectTangentRate q a 1 0
  let r11 := restartFourDirectTangentRate q a 1 1
  have hn0 : n0 ∈ Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ) := by
    simpa [a, n0] using restartFourDirectNormal0_spectralBounds hb hq
  have hn1 : n1 ∈ Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ) := by
    simpa [a, n1] using restartFourDirectNormal1_spectralBounds hb hq
  have hr10 : r10 ∈
      Icc (245348760 / 1000 : ℝ) (245380653 / 1000 : ℝ) := by
    simpa [a, r10] using restartFourDirectTangentRate10_milliBounds hb hq
  have hr11 : r11 ∈ Icc (-25514 / 1000 : ℝ) (-19135 / 1000 : ℝ) := by
    simpa [a, r11] using restartFourDirectTangentRate11_milliBounds hb hq
  have hm0 : -n0 ∈ Icc (664656 / 1000 : ℝ) (664658 / 1000 : ℝ) := by
    constructor <;> linarith [hn0.1, hn0.2]
  have hfirst := mul_mem_Icc_of_nonneg_of_nonneg hn1 hr10
    (by norm_num) (by norm_num)
  have hsecond := mul_mem_Icc_of_nonneg_of_nonpos hm0 hr11
    (by norm_num) (by norm_num)
  have hsum : n1 * r10 + (-n0) * r11 ∈
      Icc
        ((77 / 1000 : ℝ) * (245348760 / 1000) +
          (664658 / 1000) * (-25514 / 1000))
        ((78 / 1000 : ℝ) * (245380653 / 1000) +
          (664656 / 1000) * (-19135 / 1000)) :=
    ⟨add_le_add hfirst.1 hsecond.1, add_le_add hfirst.2 hsecond.2⟩
  have hrate :
      restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 1 =
        n1 * r10 + (-n0) * r11 := by
    simp [restartFourCriticalDirectionalRate, restartFourCriticalDirection,
      Fin.sum_univ_two, a, n0, n1, r10, r11]
  rw [hrate]
  exact ⟨(by norm_num at hsum ⊢; linarith),
    (by norm_num at hsum ⊢; linarith)⟩

theorem restartFourCriticalDirectionalRate_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 0 ∈
      Icc (1933 : ℝ) (5586 : ℝ) := by
  have hzero := restartFourCriticalDirectionalRate0_spectralBounds hb hq
  have hone := restartFourCriticalDirectionalRate1_spectralBounds hb hq
  have hresidual := (restartFourCriticalAlpha_spec hb hq).2
  unfold restartFourCriticalResidual at hresidual
  constructor
  · linarith [hone.1]
  · exact hzero.2

theorem restartFourCriticalAmplitude_zero_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAmplitudeBranch hb q 0 ∈
      Icc (1 / 40000 : ℝ) (1 / 12000 : ℝ) := by
  have hn := restartFourDirectNormal1_spectralBounds hb hq
  have hr := restartFourCriticalDirectionalRate_spectralBounds hb hq
  have hrpos : 0 <
      restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 0 := by
    linarith [hr.1]
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp only [restartFourCriticalDirection]
  constructor
  · apply (le_div_iff₀ hrpos).2
    norm_num at hn hr ⊢
    nlinarith [hn.1, hr.2]
  · apply (div_le_iff₀ hrpos).2
    norm_num at hn hr ⊢
    nlinarith [hn.2, hr.1]

theorem restartFourCriticalAmplitude_one_spectralBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAmplitudeBranch hb q 1 ∈
      Icc (1 / 5 : ℝ) (7 / 10 : ℝ) := by
  have hn := restartFourDirectNormal0_spectralBounds hb hq
  have hr := restartFourCriticalDirectionalRate_spectralBounds hb hq
  have hrpos : 0 <
      restartFourCriticalDirectionalRate q (restartFourCriticalAlpha hb q) 0 := by
    linarith [hr.1]
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp only [restartFourCriticalDirection]
  constructor
  · apply (le_div_iff₀ hrpos).2
    norm_num at hn hr ⊢
    nlinarith [hn.2, hr.2]
  · apply (div_le_iff₀ hrpos).2
    norm_num at hn hr ⊢
    nlinarith [hn.1, hr.1]

end

end ProofProject
