module

public import ProofProject.RestartFourSpectralBranchDerivedJetCells
public import ProofProject.RestartFourEndpointTransport
public import ProofProject.RestartFourCriticalNumericalPackage

@[expose] public section


/-!
# Certified restart-four algebraic Hopf certificate

This module assembles the tight primitive and tangent cell bounds through the
small certified spectral first-jet DAG, then applies the existing endpoint
transport and exact certificate assembly.
-/

namespace ProofProject

noncomputable section

open Set
open RestartFourScalarJet

private theorem restartFourCriticalSpectralDerivedJetBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let c := restartFourCriticalSpectralCellJets hb q
    c.trace.slope ∈ Icc (-165.5170 : ℝ) (-165.5044 : ℝ) ∧
      c.discriminant.slope ∈ Icc (-773.49 : ℝ) (-771.35 : ℝ) ∧
      c.hopf.slope ∈ Icc (110.07 : ℝ) (110.63 : ℝ) := by
  let c := restartFourCriticalSpectralCellJets hb q
  rcases restartFourCriticalSpectralCellValueBounds hb hq with
    ⟨hn0v, hn1v, hdn0v, hdn1v, ht00v, ht01v, ht10v, ht11v,
      hta00v, hta01v, hta10v, hta11v, hkv, he0v, he1v⟩
  rcases restartFourCriticalSpectralPrimitiveSlopeBounds hb hq with
    ⟨hn0s, hn1s, hdn0s, hdn1s, hks, he0s, he1s⟩
  rcases restartFourCriticalSpectralTangentSlopeBounds hb hq with
    ⟨ht00s, ht01s, ht10s, ht11s⟩
  rcases restartFourCriticalSpectralTangentAlphaSlopeBounds hb hq with
    ⟨hta00s, hta01s, hta10s, hta11s⟩

  let d := sub (mul c.n1 c.t00) (mul c.n0 c.t01)
  let c0 := div (mul (const 2) c.n1) d
  let c1 := div (mul (const 2) (neg c.n0)) d
  let p := add (mul c0 c.dn0) (mul c1 c.dn1)
  let r := mul c0 c.n0
  let g0 := add (mul c0 c.ta00) (mul c1 c.ta01)
  let g1 := add (mul c0 c.ta10) (mul c1 c.ta11)
  let dg := sub g0 g1
  let de := sub c.ell0 c.ell1
  let dt := sub (const 2) (add (mul c1 c.t01) (mul c0 c.t10))
  let tr := add (add (mul c.kappa p) (mul r de)) dt
  let co := mul c.kappa (sub (mul dt p) (mul r dg))
  let di := sub (mul tr tr) (mul (const 4) co)
  let ho := sub (div tr (const 2)) (div di (const 4))

  have hd : d.value ∈ Icc (4487.937883009 : ℝ) (4487.937883327 : ℝ) ∧
      d.slope ∈ Icc (-29630.4169 : ℝ) (-29628.9235 : ℝ) := by
    simpa only [d] using restartFourBranchSpectralDenominatorJet_raw
      c.n0 c.n1 c.t00 c.t01 hn0v hn0s hn1v hn1s
      ht00v ht00s ht01v ht01s
  have hc0 : c0.value ∈
        Icc (0.0000343286879554 : ℝ) (0.0000343286879580 : ℝ) ∧
      c0.slope ∈ Icc (0.00020536916 : ℝ) (0.00020538194 : ℝ) := by
    simpa only [c0] using restartFourBranchSpectralAmplitudeZeroJet_raw
      c.n1 d hn1v hn1s hd.1 hd.2
  have hc1 : c1.value ∈ Icc (0.296197149857 : ℝ) (0.296197149880 : ℝ) ∧
      c1.slope ∈ Icc (2.0606142 : ℝ) (2.0607182 : ℝ) := by
    simpa only [c1] using restartFourBranchSpectralAmplitudeOneJet_raw
      c.n0 d hn0v hn0s hd.1 hd.2
  have hp : p.value ∈ Icc (0.077929899257 : ℝ) (0.077929899266 : ℝ) ∧
      p.slope ∈ Icc (0.4498957 : ℝ) (0.4499279 : ℝ) := by
    simpa only [p] using restartFourBranchSpectralPJet_raw
      c0 c1 c.dn0 c.dn1 hc0.1 hc0.2 hc1.1 hc1.2
      hdn0v hdn0s hdn1v hdn1s
  have hr : r.value ∈ Icc (-0.022816809786 : ℝ) (-0.022816809783 : ℝ) ∧
      r.slope ∈ Icc (-0.1446090 : ℝ) (-0.1446000 : ℝ) := by
    simpa only [r] using restartFourBranchSpectralRJet_raw
      c0 c.n0 hc0.1 hc0.2 hn0v hn0s
  have hg0 : g0.value ∈ Icc (-8.136089129 : ℝ) (-8.136089127 : ℝ) ∧
      g0.slope ∈ Icc (-47.8844 : ℝ) (-47.8534 : ℝ) := by
    simpa only [g0] using restartFourBranchSpectralG0Jet_raw
      c0 c1 c.ta00 c.ta01 hc0.1 hc0.2 hc1.1 hc1.2
      hta00v hta00s hta01v hta01s
  have hg1 : g1.value ∈ Icc (11.299451381 : ℝ) (11.299451384 : ℝ) ∧
      g1.slope ∈ Icc (61.9305 : ℝ) (61.9657 : ℝ) := by
    simpa only [g1] using restartFourBranchSpectralG1Jet_raw
      c0 c1 c.ta10 c.ta11 hc0.1 hc0.2 hc1.1 hc1.2
      hta10v hta10s hta11v hta11s
  have hdg : dg.value ∈ Icc (-19.435540513 : ℝ) (-19.435540508 : ℝ) ∧
      dg.slope ∈ Icc (-109.8501 : ℝ) (-109.7839 : ℝ) := by
    simpa only [dg] using restartFourBranchSpectralDGJet_raw
      g0 g1 hg0.1 hg0.2 hg1.1 hg1.2
  have hde : de.value ∈ Icc (112.249114149 : ℝ) (112.249114151 : ℝ) ∧
      de.slope ∈ Icc (53.459 : ℝ) (53.466 : ℝ) := by
    simpa only [de] using restartFourBranchSpectralDEJet_raw
      c.ell0 c.ell1 he0v he0s he1v he1s
  have hdt : dt.value ∈ Icc (-15.383758757 : ℝ) (-15.383758753 : ℝ) ∧
      dt.slope ∈ Icc (-86.6104 : ℝ) (-86.6036 : ℝ) := by
    simpa only [dt] using restartFourBranchSpectralDTJet_raw
      c0 c1 c.t01 c.t10 hc0.1 hc0.2 hc1.1 hc1.2
      ht01v ht01s ht10v ht10s
  have htr : tr.value ∈ Icc (-27.713676607 : ℝ) (-27.713676600 : ℝ) ∧
      tr.slope ∈ Icc (-165.5170 : ℝ) (-165.5044 : ℝ) := by
    simpa only [tr] using restartFourBranchSpectralTraceJet_raw
      c.kappa p r de dt hkv hks hp.1 hp.2 hr.1 hr.2
      hde.1 hde.2 hdt.1 hdt.2
  have hco : co.value ∈ Icc (205.86880598 : ℝ) (205.86880606 : ℝ) ∧
      co.slope ∈ Icc (2486.38 : ℝ) (2486.74 : ℝ) := by
    simpa only [co] using restartFourBranchSpectralConstantJet_raw
      c.kappa dt p r dg hkv hks hdt.1 hdt.2 hp.1 hp.2
      hr.1 hr.2 hdg.1 hdg.2
  have hdi : di.value ∈ Icc (-55.42735356 : ℝ) (-55.42735284 : ℝ) ∧
      di.slope ∈ Icc (-773.49 : ℝ) (-771.35 : ℝ) := by
    simpa only [di] using restartFourBranchSpectralDiscriminantJet_raw
      tr co htr.1 htr.2 hco.1 hco.2
  have hho : ho.slope ∈ Icc (110.07 : ℝ) (110.63 : ℝ) := by
    simpa only [ho] using restartFourBranchSpectralHopfSlope_raw
      tr di htr.2 hdi.2

  have htrEq : tr = c.trace := by
    rfl
  have hcoEq : co = c.constant := by
    rfl
  have hdiEq : di = c.discriminant := by
    dsimp only [di]
    rw [htrEq, hcoEq]
    rfl
  have hhoEq : ho = c.hopf := by
    dsimp only [ho]
    rw [htrEq, hdiEq]
    rfl
  rw [htrEq] at htr
  rw [hdiEq] at hdi
  rw [hhoEq] at hho
  exact ⟨htr.2, hdi.2, hho⟩

/-- The six configured derivative inequalities, now discharged by the tight
critical-branch scalar-jet certificates. -/
theorem restartFourBranchSpectralArithmeticDerivativeBounds_certified
    (hb : RestartFourCriticalAlphaBounds) :
    RestartFourBranchSpectralArithmeticDerivativeBounds hb where
  traceLower q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (-1000000 : ℝ) <
      (restartFourCriticalSpectralCellJets hb q).trace.slope
    exact (by norm_num : (-1000000 : ℝ) < -165.5170).trans_le h.1.1
  traceUpper q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (restartFourCriticalSpectralCellJets hb q).trace.slope <
      (1000000 : ℝ)
    exact h.1.2.trans_lt (by norm_num)
  discriminantLower q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (-1000000 : ℝ) <
      (restartFourCriticalSpectralCellJets hb q).discriminant.slope
    exact (by norm_num : (-1000000 : ℝ) < -773.49).trans_le h.2.1.1
  discriminantUpper q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (restartFourCriticalSpectralCellJets hb q).discriminant.slope <
      (1000000 : ℝ)
    exact h.2.1.2.trans_lt (by norm_num)
  hopfLower q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (10989 / 100 : ℝ) <
      (restartFourCriticalSpectralCellJets hb q).hopf.slope
    exact (by norm_num : (10989 / 100 : ℝ) < 110.07).trans_le h.2.2.1
  hopfUpper q hq := by
    have h := restartFourCriticalSpectralDerivedJetBounds hb hq
    dsimp only at h
    change (restartFourCriticalSpectralCellJets hb q).hopf.slope <
      (5541 / 50 : ℝ)
    exact h.2.2.2.trans_lt (by norm_num)

/-- Fully checked witness for the specified restart-four algebraic
Hopf certificate. -/
theorem restartFourAlgebraicHopfCertificate_certified :
    RestartFourAlgebraicHopfCertificate := by
  let hb := restartFourCriticalAlphaBounds_certified
  let ha := restartFourBranchSpectralArithmeticDerivativeBounds_certified hb
  let hd := restartFourBranchSpectralDerivativeBounds_of_arithmetic hb ha
  let hn := restartFourRemainingNumericalBounds_of_derivativeBounds hb hd
  exact restartFourAlgebraicHopfCertificate_of_reducedBounds hb
    restartFourCriticalPositivityBounds_certified hn

/-- The concrete certified witness also places its recovery root strictly
inside the alpha chart. This strengthening is needed when the
closed certificate interval is used as a two-sided local coordinate
domain. -/
theorem exists_restartFourAlgebraicHopfCertificate_with_alphaInterior_certified :
    ∃ d : RestartFourAlgebraicData,
      IsRestartFourAlgebraicHopfCertificate d ∧
      d.alpha d.qStar ∈
        Set.Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint := by
  let hb := restartFourCriticalAlphaBounds_certified
  let ha := restartFourBranchSpectralArithmeticDerivativeBounds_certified hb
  let hderiv := restartFourBranchSpectralDerivativeBounds_of_arithmetic hb ha
  let hn := restartFourRemainingNumericalBounds_of_derivativeBounds hb hderiv
  let d := restartFourBranchSelectedData hb
  have hd : IsRestartFourAlgebraicHopfCertificate d :=
    restartFourBranchSelectedData_isCertificate hb
      restartFourCriticalPositivityBounds_certified hn
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hi := restartFourCriticalAlpha_mem_interior hb hq
  refine ⟨d, hd, ?_⟩
  simpa [d, restartFourBranchSelectedData] using hi

end


end ProofProject
