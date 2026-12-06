module

public import ProofProject.RestartFourSpectralDirectionalDerivatives
public import ProofProject.RestartFourSpectralValueCells

@[expose] public section


/-!
# One exact first jet for all restart-four spectral cells

The reduced trace, constant, discriminant, and Hopf functional factor through
fifteen scalar cells. This module lifts that factorization to first jets. It
is independent of the critical branch: numerical
certificates only have to supply the fifteen cell slopes.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

/-- The fifteen scalar first jets used by the reduced spectral formulas. -/
structure RestartFourSpectralCellJets where
  n0 : RestartFourScalarJet
  n1 : RestartFourScalarJet
  dn0 : RestartFourScalarJet
  dn1 : RestartFourScalarJet
  t00 : RestartFourScalarJet
  t01 : RestartFourScalarJet
  t10 : RestartFourScalarJet
  t11 : RestartFourScalarJet
  ta00 : RestartFourScalarJet
  ta01 : RestartFourScalarJet
  ta10 : RestartFourScalarJet
  ta11 : RestartFourScalarJet
  kappa : RestartFourScalarJet
  ell0 : RestartFourScalarJet
  ell1 : RestartFourScalarJet

namespace RestartFourSpectralCellJets

def denominator (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  sub (mul c.n1 c.t00) (mul c.n0 c.t01)

def amplitudeZero (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  div (mul (const 2) c.n1) c.denominator

def amplitudeOne (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  div (mul (const 2) (neg c.n0)) c.denominator

def trace (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  let c0 := c.amplitudeZero
  let c1 := c.amplitudeOne
  let p := add (mul c0 c.dn0) (mul c1 c.dn1)
  let r := mul c0 c.n0
  let de := sub c.ell0 c.ell1
  let dt := sub (const 2) (add (mul c1 c.t01) (mul c0 c.t10))
  add (add (mul c.kappa p) (mul r de)) dt

def constant (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  let c0 := c.amplitudeZero
  let c1 := c.amplitudeOne
  let p := add (mul c0 c.dn0) (mul c1 c.dn1)
  let r := mul c0 c.n0
  let g0 := add (mul c0 c.ta00) (mul c1 c.ta01)
  let g1 := add (mul c0 c.ta10) (mul c1 c.ta11)
  let dg := sub g0 g1
  let dt := sub (const 2) (add (mul c1 c.t01) (mul c0 c.t10))
  mul c.kappa (sub (mul dt p) (mul r dg))

def discriminant (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  sub (mul c.trace c.trace) (mul (const 4) c.constant)

def hopf (c : RestartFourSpectralCellJets) : RestartFourScalarJet :=
  sub (div c.trace (const 2)) (div c.discriminant (const 4))

@[simp] theorem amplitudeZero_value (c : RestartFourSpectralCellJets) :
    c.amplitudeZero.value =
      restartFourAmplitudeZeroFromSpectralCellsArithmetic
        c.n0.value c.n1.value c.t00.value c.t01.value := by
  rfl

@[simp] theorem amplitudeOne_value (c : RestartFourSpectralCellJets) :
    c.amplitudeOne.value =
      restartFourAmplitudeOneFromSpectralCellsArithmetic
        c.n0.value c.n1.value c.t00.value c.t01.value := by
  rfl

@[simp] theorem trace_value (c : RestartFourSpectralCellJets) :
    c.trace.value = restartFourTraceFromSpectralCellsArithmetic
      c.n0.value c.n1.value c.dn0.value c.dn1.value
      c.t00.value c.t01.value c.t10.value c.t11.value
      c.ta00.value c.ta01.value c.ta10.value c.ta11.value
      c.kappa.value c.ell0.value c.ell1.value := by
  rfl

@[simp] theorem constant_value (c : RestartFourSpectralCellJets) :
    c.constant.value = restartFourConstantFromSpectralCellsArithmetic
      c.n0.value c.n1.value c.dn0.value c.dn1.value
      c.t00.value c.t01.value c.t10.value c.t11.value
      c.ta00.value c.ta01.value c.ta10.value c.ta11.value
      c.kappa.value c.ell0.value c.ell1.value := by
  rfl

@[simp] theorem discriminant_value (c : RestartFourSpectralCellJets) :
    c.discriminant.value = restartFourDiscriminantFromSpectralCellsArithmetic
      c.n0.value c.n1.value c.dn0.value c.dn1.value
      c.t00.value c.t01.value c.t10.value c.t11.value
      c.ta00.value c.ta01.value c.ta10.value c.ta11.value
      c.kappa.value c.ell0.value c.ell1.value := by
  rw [discriminant, restartFourDiscriminantFromSpectralCellsArithmetic]
  simp only [RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.const, trace_value, constant_value]
  ring

@[simp] theorem hopf_value (c : RestartFourSpectralCellJets) :
    c.hopf.value = restartFourHopfFromSpectralCellsArithmetic
      c.n0.value c.n1.value c.dn0.value c.dn1.value
      c.t00.value c.t01.value c.t10.value c.t11.value
      c.ta00.value c.ta01.value c.ta10.value c.ta11.value
      c.kappa.value c.ell0.value c.ell1.value := by
  rw [hopf, restartFourHopfFromSpectralCellsArithmetic]
  simp only [RestartFourScalarJet.sub, RestartFourScalarJet.div,
    RestartFourScalarJet.const, trace_value, discriminant_value]

/-- Pointwise realization of all fifteen scalar cells. -/
structure RealizesAt (c : RestartFourSpectralCellJets)
    (C : ℝ → RestartFourSpectralCellJets) (q : ℝ) : Prop where
  n0 : c.n0.RealizesAt (fun t ↦ (C t).n0.value) q
  n1 : c.n1.RealizesAt (fun t ↦ (C t).n1.value) q
  dn0 : c.dn0.RealizesAt (fun t ↦ (C t).dn0.value) q
  dn1 : c.dn1.RealizesAt (fun t ↦ (C t).dn1.value) q
  t00 : c.t00.RealizesAt (fun t ↦ (C t).t00.value) q
  t01 : c.t01.RealizesAt (fun t ↦ (C t).t01.value) q
  t10 : c.t10.RealizesAt (fun t ↦ (C t).t10.value) q
  t11 : c.t11.RealizesAt (fun t ↦ (C t).t11.value) q
  ta00 : c.ta00.RealizesAt (fun t ↦ (C t).ta00.value) q
  ta01 : c.ta01.RealizesAt (fun t ↦ (C t).ta01.value) q
  ta10 : c.ta10.RealizesAt (fun t ↦ (C t).ta10.value) q
  ta11 : c.ta11.RealizesAt (fun t ↦ (C t).ta11.value) q
  kappa : c.kappa.RealizesAt (fun t ↦ (C t).kappa.value) q
  ell0 : c.ell0.RealizesAt (fun t ↦ (C t).ell0.value) q
  ell1 : c.ell1.RealizesAt (fun t ↦ (C t).ell1.value) q

theorem RealizesAt.amplitudeZero
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.amplitudeZero.RealizesAt
      (fun t ↦ restartFourAmplitudeZeroFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).t00.value (C t).t01.value) q := by
  have htwo := realizesAt_const (2 : ℝ) q
  have hd := (h.n1.mul h.t00).sub (h.n0.mul h.t01)
  exact ((htwo.mul h.n1).div hd hden).congr_fun (by funext t; rfl)

theorem RealizesAt.amplitudeOne
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.amplitudeOne.RealizesAt
      (fun t ↦ restartFourAmplitudeOneFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).t00.value (C t).t01.value) q := by
  have htwo := realizesAt_const (2 : ℝ) q
  have hd := (h.n1.mul h.t00).sub (h.n0.mul h.t01)
  exact ((htwo.mul h.n0.neg).div hd hden).congr_fun (by funext t; rfl)

theorem RealizesAt.trace
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.trace.RealizesAt
      (fun t ↦ restartFourTraceFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).dn0.value (C t).dn1.value
        (C t).t00.value (C t).t01.value (C t).t10.value (C t).t11.value
        (C t).ta00.value (C t).ta01.value (C t).ta10.value (C t).ta11.value
        (C t).kappa.value (C t).ell0.value (C t).ell1.value) q := by
  have hc0 := h.amplitudeZero hden
  have hc1 := h.amplitudeOne hden
  have hp := (hc0.mul h.dn0).add (hc1.mul h.dn1)
  have hr := hc0.mul h.n0
  have hde := h.ell0.sub h.ell1
  have hdt := (realizesAt_const (2 : ℝ) q).sub
    ((hc1.mul h.t01).add (hc0.mul h.t10))
  exact (((h.kappa.mul hp).add (hr.mul hde)).add hdt).congr_fun
    (by funext t; rfl)

theorem RealizesAt.constant
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.constant.RealizesAt
      (fun t ↦ restartFourConstantFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).dn0.value (C t).dn1.value
        (C t).t00.value (C t).t01.value (C t).t10.value (C t).t11.value
        (C t).ta00.value (C t).ta01.value (C t).ta10.value (C t).ta11.value
        (C t).kappa.value (C t).ell0.value (C t).ell1.value) q := by
  have hc0 := h.amplitudeZero hden
  have hc1 := h.amplitudeOne hden
  have hp := (hc0.mul h.dn0).add (hc1.mul h.dn1)
  have hr := hc0.mul h.n0
  have hg0 := (hc0.mul h.ta00).add (hc1.mul h.ta01)
  have hg1 := (hc0.mul h.ta10).add (hc1.mul h.ta11)
  have hdg := hg0.sub hg1
  have hdt := (realizesAt_const (2 : ℝ) q).sub
    ((hc1.mul h.t01).add (hc0.mul h.t10))
  exact (h.kappa.mul ((hdt.mul hp).sub (hr.mul hdg))).congr_fun
    (by funext t; rfl)

theorem RealizesAt.discriminant
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.discriminant.RealizesAt
      (fun t ↦ restartFourDiscriminantFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).dn0.value (C t).dn1.value
        (C t).t00.value (C t).t01.value (C t).t10.value (C t).t11.value
        (C t).ta00.value (C t).ta01.value (C t).ta10.value (C t).ta11.value
        (C t).kappa.value (C t).ell0.value (C t).ell1.value) q := by
  have ht := h.trace hden
  have hk := h.constant hden
  exact ((ht.mul ht).sub ((realizesAt_const (4 : ℝ) q).mul hk)).congr_fun
    (by funext t; simp only [restartFourDiscriminantFromSpectralCellsArithmetic,
      pow_two]; rfl)

theorem RealizesAt.hopf
    {c : RestartFourSpectralCellJets}
    {C : ℝ → RestartFourSpectralCellJets} {q : ℝ}
    (h : c.RealizesAt C q) (hden : c.denominator.value ≠ 0) :
    c.hopf.RealizesAt
      (fun t ↦ restartFourHopfFromSpectralCellsArithmetic
        (C t).n0.value (C t).n1.value (C t).dn0.value (C t).dn1.value
        (C t).t00.value (C t).t01.value (C t).t10.value (C t).t11.value
        (C t).ta00.value (C t).ta01.value (C t).ta10.value (C t).ta11.value
        (C t).kappa.value (C t).ell0.value (C t).ell1.value) q := by
  have ht := h.trace hden
  have hd := h.discriminant hden
  have htwo := realizesAt_const (2 : ℝ) q
  have hfour := realizesAt_const (4 : ℝ) q
  have htwoNe : (const (2 : ℝ)).value ≠ 0 := by norm_num [const]
  have hfourNe : (const (4 : ℝ)).value ≠ 0 := by norm_num [const]
  exact ((ht.div htwo htwoNe).sub (hd.div hfour hfourNe)).congr_fun
    (by funext t; rfl)

end RestartFourSpectralCellJets

end

end ProofProject
