module

public import ProofProject.RestartFourCriticalAlphaQPartialSplitCertificate
public import ProofProject.RestartFourCriticalAlphaPartialBounds

@[expose] public section


/-!
# Certified derivative of the implicit restart-four critical alpha branch
-/

namespace ProofProject

noncomputable section

open Filter Set

private lemma restartFourCritical_analyticAt_hasDerivAt_comp_graph
    {f : ℝ × ℝ → ℝ} {alpha : ℝ → ℝ} {q alpha' : ℝ}
    (hf : AnalyticAt ℝ f (q, alpha q))
    (halpha : HasDerivAt alpha alpha' q) :
    HasDerivAt (fun t ↦ f (t, alpha t))
      (deriv (fun t ↦ f (t, alpha q)) q +
        deriv (fun a ↦ f (q, a)) (alpha q) * alpha') q := by
  let L := fderiv ℝ f (q, alpha q)
  have hpair := (hasDerivAt_id q).prodMk halpha
  have hcomp0 := hf.hasStrictFDerivAt.hasFDerivAt.comp q hpair.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (t, alpha t))
      (L (1, alpha')) q := by
    simpa [Function.comp_def, L] using hcomp0.hasDerivAt
  have hqPair : HasFDerivAt (fun t : ℝ ↦ (t, alpha q))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) q :=
    hasFDerivAt_prodMk_left q (alpha q)
  have hqComp := hf.hasStrictFDerivAt.hasFDerivAt.comp q hqPair
  have hqSlope : L (1, 0) = deriv (fun t ↦ f (t, alpha q)) q := by
    have hderiv := hqComp.hasDerivAt.deriv
    simpa [Function.comp_def, L] using hderiv.symm
  have haSlope : L (0, 1) = deriv (fun a ↦ f (q, a)) (alpha q) := by
    simpa [L] using
      (AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf)
  refine hcomp.congr_deriv ?_
  calc
    L (1, alpha') = L ((1, 0) + alpha' • (0, 1)) := by
      congr 1
      ext <;> simp
    _ = L (1, 0) + alpha' • L (0, 1) := by
      rw [map_add, map_smul]
    _ = deriv (fun t ↦ f (t, alpha q)) q +
        deriv (fun a ↦ f (q, a)) (alpha q) * alpha' := by
      rw [hqSlope, haSlope]
      simp only [smul_eq_mul]
      ring

theorem restartFourCriticalAlpha_deriv_eq_implicit
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourCriticalAlpha hb) q =
      -deriv
          (fun t ↦ restartFourCriticalResidual t
            (restartFourCriticalAlpha hb q)) q /
        deriv (fun a ↦ restartFourCriticalResidual q a)
          (restartFourCriticalAlpha hb q) := by
  let alpha := restartFourCriticalAlpha hb
  let a := alpha q
  let F := fun qa : ℝ × ℝ ↦ restartFourCriticalResidual qa.1 qa.2
  let Fq := deriv (fun t ↦ restartFourCriticalResidual t a) q
  let Fa := deriv (fun x ↦ restartFourCriticalResidual q x) a
  let alpha' := deriv alpha q
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a, alpha] using (restartFourCriticalAlpha_spec hb hq).1
  have hf : AnalyticAt ℝ F (q, a) := by
    exact restartFourCriticalResidual_analyticOnNhd (q, a) ⟨hq, ha⟩
  have halpha : HasDerivAt alpha alpha' q := by
    exact (restartFourCriticalAlpha_analyticOnNhd hb q hq)
      |>.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt
      (fun t ↦ restartFourCriticalResidual t (alpha t))
      (Fq + Fa * alpha') q := by
    simpa [F, Fq, Fa, a] using
      restartFourCritical_analyticAt_hasDerivAt_comp_graph hf halpha
  have hzeroWithin : HasDerivWithinAt
      (fun t ↦ restartFourCriticalResidual t (alpha t)) 0
      restartFourQInterval q := by
    refine (hasDerivWithinAt_const q restartFourQInterval (0 : ℝ)).congr_of_mem
      ?_ hq
    intro t ht
    simpa [alpha] using (restartFourCriticalAlpha_spec hb ht).2
  have hud : UniqueDiffOn ℝ restartFourQInterval := by
    change UniqueDiffOn ℝ
      (Icc (-1851888497035 / 1000000000000 : ℝ)
        (-1851888497033 / 1000000000000 : ℝ))
    exact uniqueDiffOn_Icc (by norm_num)
  have hzero : Fq + Fa * alpha' = 0 := by
    rw [← hcomp.deriv]
    exact hzeroWithin.deriv_eq_zero (hud q hq)
  have hFa : Fa ≠ 0 := by
    exact (hb.alphaDeriv q hq a ha).ne
  change alpha' = -Fq / Fa
  rw [eq_div_iff hFa]
  linarith

theorem restartFourCriticalAlpha_hasDerivAt_implicit
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivAt (restartFourCriticalAlpha hb)
      (-deriv
          (fun t ↦ restartFourCriticalResidual t
            (restartFourCriticalAlpha hb q)) q /
        deriv (fun a ↦ restartFourCriticalResidual q a)
          (restartFourCriticalAlpha hb q)) q := by
  exact ((restartFourCriticalAlpha_analyticOnNhd hb q hq)
    |>.differentiableAt.hasDerivAt).congr_deriv
      (restartFourCriticalAlpha_deriv_eq_implicit hb hq)

private theorem restartFourCriticalAlpha_implicitRatio_coarse_raw :
    ∀ fq ∈ Icc (-90000 : ℝ) (-48000 : ℝ),
    ∀ fa ∈ Icc (-161557 : ℝ) (-161479 : ℝ),
    -fq / fa ∈ Icc (-3 / 5 : ℝ) (-1 / 4 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlpha_deriv_coarseBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourCriticalAlpha hb) q ∈
      Icc (-3 / 5 : ℝ) (-1 / 4 : ℝ) := by
  rw [restartFourCriticalAlpha_deriv_eq_implicit hb hq]
  exact restartFourCriticalAlpha_implicitRatio_coarse_raw
    _ (restartFourCriticalResidual_fixedAlphaQ_coarseBounds hb hq)
    _ (restartFourCriticalResidual_alphaDeriv_tightBounds hb hq)

end

end ProofProject
