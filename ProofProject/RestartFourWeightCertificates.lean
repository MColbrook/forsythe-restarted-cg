module

public import ProofProject.RestartFourWeightBridge

@[expose] public section


/-!
# Reduced restart-four weight certificates

At a core root `x`, differentiating `Fminus = H * Delta` gives
`Delta'(x) = Fminus'(x) / H(x)`.  Thus each weight depends on only the
parameter, alpha, the two removed roots, and that single core root.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

macro "restart_four_weight_certificate" : tactic =>
  `(tactic|
    simp only [restartFourWeightPReducedArithmetic,
      restartFourWeightQReducedArithmetic,
      restartFourFminusPrimeDenominatorArithmetic,
      restartFourQbarArithmetic,
      restartFourRArithmetic, restartFourRDerivativeArithmetic,
      restartFourPArithmeticValue, restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_bound))

def RestartFourWeightPBoundOn (lo hi : ℝ) : Prop :=
  ∀ a ∈ Icc (2952193 / 10000000 : ℝ) (29521955 / 100000000 : ℝ),
  ∀ h0 ∈ Icc
    (-1989573272101353 / 1073741824000000 : ℝ)
    (-3979146544195697 / 2147483648000000 : ℝ),
  ∀ h1 ∈ Icc
    (1618150555071521 / 1073741824000000 : ℝ)
    (404537638767881 / 268435456000000 : ℝ),
  ∀ x ∈ Icc lo hi,
    (27 / 10000000 : ℝ) ≤ restartFourWeightPReducedArithmetic a h0 h1 x

def RestartFourWeightQBoundOn (lo hi : ℝ) : Prop :=
  ∀ a ∈ Icc (2952193 / 10000000 : ℝ) (29521955 / 100000000 : ℝ),
  ∀ h0 ∈ Icc
    (-1989573272101353 / 1073741824000000 : ℝ)
    (-3979146544195697 / 2147483648000000 : ℝ),
  ∀ h1 ∈ Icc
    (1618150555071521 / 1073741824000000 : ℝ)
    (404537638767881 / 268435456000000 : ℝ),
  ∀ x ∈ Icc lo hi,
    (27 / 10000000 : ℝ) ≤ restartFourWeightQReducedArithmetic a h0 h1 x

private theorem restartFourWeightP_zero_raw : RestartFourWeightPBoundOn
    (-4093343349462829 / 1073741824000000)
    (-1023335837365707 / 268435456000000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightP_one_raw : RestartFourWeightPBoundOn
    (-312697324200309 / 134217728000000)
    (-1250789296801233 / 536870912000000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightP_two_raw : RestartFourWeightPBoundOn
    (-182245351494021 / 536870912000000)
    (-1457962811952159 / 4294967296000000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightP_three_raw : RestartFourWeightPBoundOn
    (45058325692297 / 67108864000000)
    (72093321107677 / 107374182400000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightP_four_raw : RestartFourWeightPBoundOn
    (2351815971925777 / 1073741824000000)
    (940726388770311 / 429496729600000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightP_five_raw : RestartFourWeightPBoundOn
    (297105496968041927 / 68719476736000000)
    (37138187121005241 / 8589934592000000) := by
  unfold RestartFourWeightPBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_zero_raw : RestartFourWeightQBoundOn
    (-4093343349462829 / 1073741824000000)
    (-1023335837365707 / 268435456000000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_one_raw : RestartFourWeightQBoundOn
    (-312697324200309 / 134217728000000)
    (-1250789296801233 / 536870912000000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_two_raw : RestartFourWeightQBoundOn
    (-182245351494021 / 536870912000000)
    (-1457962811952159 / 4294967296000000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_three_raw : RestartFourWeightQBoundOn
    (45058325692297 / 67108864000000)
    (72093321107677 / 107374182400000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_four_raw : RestartFourWeightQBoundOn
    (2351815971925777 / 1073741824000000)
    (940726388770311 / 429496729600000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

private theorem restartFourWeightQ_five_raw : RestartFourWeightQBoundOn
    (297105496968041927 / 68719476736000000)
    (37138187121005241 / 8589934592000000) := by
  unfold RestartFourWeightQBoundOn
  restart_four_weight_certificate

theorem restartFourWeightP_reduced_certified :
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ i : Fin 6,
    ∀ x ∈ Icc
      (restartFourMinusRootLower (restartFourCoreIndex i))
      (restartFourMinusRootUpper (restartFourCoreIndex i)),
    (27 / 10000000 : ℝ) ≤
      restartFourWeightPReducedArithmetic a h0 h1 x := by
  intro a ha h0 hh0 h1 hh1 i x hx
  fin_cases i
  · exact restartFourWeightP_zero_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightP_one_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightP_two_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightP_three_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightP_four_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightP_five_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)

theorem restartFourWeightQ_reduced_certified :
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ i : Fin 6,
    ∀ x ∈ Icc
      (restartFourMinusRootLower (restartFourCoreIndex i))
      (restartFourMinusRootUpper (restartFourCoreIndex i)),
    (27 / 10000000 : ℝ) ≤
      restartFourWeightQReducedArithmetic a h0 h1 x := by
  intro a ha h0 hh0 h1 hh1 i x hx
  fin_cases i
  · exact restartFourWeightQ_zero_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightQ_one_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightQ_two_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightQ_three_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightQ_four_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)
  · exact restartFourWeightQ_five_raw a ha h0 hh0 h1 hh1 x (by simpa
      [restartFourCoreIndex, restartFourMinusRootLower,
        restartFourMinusRootUpper] using hx)

theorem restartFourWeightP_certified
    (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    1 / (2 : ℝ) ^ 19 < restartFourWeightP
      (restartFourBranchBaseData hb) q (restartFourCriticalAlpha hb q) i := by
  have ha : restartFourCriticalAlpha hb q ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using
      (restartFourCriticalAlpha_spec hb hq).1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx := restartFourCoreRoot_mem hq i
  have hred := restartFourWeightP_reduced_certified
    (restartFourCriticalAlpha hb q) ha
    (restartFourMinusRootBranch q 2) hh0
    (restartFourMinusRootBranch q 5) hh1 i
    (restartFourMinusRootBranch q (restartFourCoreIndex i)) hx
  have hden : restartFourFminusPrimeDenominatorArithmetic
      (restartFourMinusRootBranch q (restartFourCoreIndex i)) ≠ 0 := by
    intro hd
    simp [restartFourWeightPReducedArithmetic, hd] at hred
    norm_num at hred
  rw [restartFourWeightP_eq_reducedArithmetic hb hq i hden]
  norm_num at hred ⊢
  linarith

theorem restartFourWeightQ_certified
    (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    1 / (2 : ℝ) ^ 19 < restartFourWeightQ
      (restartFourBranchBaseData hb) q (restartFourCriticalAlpha hb q) i := by
  have ha : restartFourCriticalAlpha hb q ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using
      (restartFourCriticalAlpha_spec hb hq).1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx := restartFourCoreRoot_mem hq i
  have hred := restartFourWeightQ_reduced_certified
    (restartFourCriticalAlpha hb q) ha
    (restartFourMinusRootBranch q 2) hh0
    (restartFourMinusRootBranch q 5) hh1 i
    (restartFourMinusRootBranch q (restartFourCoreIndex i)) hx
  have hden : restartFourFminusPrimeDenominatorArithmetic
      (restartFourMinusRootBranch q (restartFourCoreIndex i)) ≠ 0 := by
    intro hd
    simp [restartFourWeightQReducedArithmetic, hd] at hred
    norm_num at hred
  rw [restartFourWeightQ_eq_reducedArithmetic hb hq i hden]
  norm_num at hred ⊢
  linarith

end

end ProofProject
