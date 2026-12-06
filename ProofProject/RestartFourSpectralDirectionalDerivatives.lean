module

public import ProofProject.RestartFourCriticalAlphaDerivative
public import ProofProject.RestartFourSpectralArithmetic

@[expose] public section


/-!
# Exact first jets for the restart-four spectral expressions

This module provides a small scalar first-jet evaluator and proves that
its algebraic operations agree with `HasDerivAt`. The evaluator is then applied
to the scalar-cell forms of the reduced residual, trace, and constant. The
resulting declarations isolate the remaining analytic work: it is enough to
certify the value and directional derivative of each scalar cell.
-/

open Real

namespace ProofProject

noncomputable section

structure RestartFourScalarJet where
  value : ℝ
  slope : ℝ

namespace RestartFourScalarJet

def const (value : ℝ) : RestartFourScalarJet :=
  ⟨value, 0⟩

def add (u v : RestartFourScalarJet) : RestartFourScalarJet :=
  ⟨u.value + v.value, u.slope + v.slope⟩

def neg (u : RestartFourScalarJet) : RestartFourScalarJet :=
  ⟨-u.value, -u.slope⟩

def sub (u v : RestartFourScalarJet) : RestartFourScalarJet :=
  ⟨u.value - v.value, u.slope - v.slope⟩

def mul (u v : RestartFourScalarJet) : RestartFourScalarJet :=
  ⟨u.value * v.value, u.slope * v.value + u.value * v.slope⟩

def div (u v : RestartFourScalarJet) : RestartFourScalarJet :=
  ⟨u.value / v.value,
    (u.slope * v.value - u.value * v.slope) / v.value ^ 2⟩

def RealizesAt (u : RestartFourScalarJet) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  HasDerivAt f u.slope x ∧ f x = u.value

theorem realizesAt_mk {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    RealizesAt (mk (f x) f') f x := by
  exact ⟨hf, rfl⟩

theorem realizesAt_const (c x : ℝ) :
    RealizesAt (const c) (fun _ : ℝ => c) x := by
  exact ⟨hasDerivAt_const (x := x) (c := c), rfl⟩

theorem RealizesAt.congr_fun {u : RestartFourScalarJet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) (hfg : f = g) :
    u.RealizesAt g x := by
  subst g
  exact hf

theorem RealizesAt.add {u v : RestartFourScalarJet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) (hg : v.RealizesAt g x) :
    (add u v).RealizesAt (f + g) x := by
  constructor
  · simpa only [RestartFourScalarJet.add] using hf.1.add hg.1
  · simp only [RestartFourScalarJet.add, Pi.add_apply]
    rw [hf.2, hg.2]

theorem RealizesAt.neg {u : RestartFourScalarJet} {f : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) :
    (neg u).RealizesAt (-f) x := by
  constructor
  · simpa only [RestartFourScalarJet.neg] using hf.1.neg
  · simp only [RestartFourScalarJet.neg, Pi.neg_apply]
    rw [hf.2]

theorem RealizesAt.sub {u v : RestartFourScalarJet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) (hg : v.RealizesAt g x) :
    (sub u v).RealizesAt (f - g) x := by
  constructor
  · simpa only [RestartFourScalarJet.sub] using hf.1.sub hg.1
  · simp only [RestartFourScalarJet.sub, Pi.sub_apply]
    rw [hf.2, hg.2]

theorem RealizesAt.mul {u v : RestartFourScalarJet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) (hg : v.RealizesAt g x) :
    (mul u v).RealizesAt (f * g) x := by
  constructor
  · simpa only [RestartFourScalarJet.mul, hf.2, hg.2] using
      hf.1.mul hg.1
  · simp only [RestartFourScalarJet.mul, Pi.mul_apply]
    rw [hf.2, hg.2]

theorem RealizesAt.div {u v : RestartFourScalarJet} {f g : ℝ → ℝ} {x : ℝ}
    (hf : u.RealizesAt f x) (hg : v.RealizesAt g x)
    (hv : v.value ≠ 0) :
    (div u v).RealizesAt (f / g) x := by
  have hgx : g x ≠ 0 := by
    rw [hg.2]
    exact hv
  constructor
  · simpa only [RestartFourScalarJet.div, hf.2, hg.2] using
      hf.1.div hg.1 hgx
  · simp only [RestartFourScalarJet.div, Pi.div_apply]
    rw [hf.2, hg.2]

end RestartFourScalarJet

open RestartFourScalarJet

def restartFourEndpointLinearJet
    (v0 v1 y : RestartFourScalarJet) : RestartFourScalarJet :=
  add (mul (sub v1 v0) y) v0

theorem restartFourEndpointLinearJet_realizesAt
    {v0 v1 y : RestartFourScalarJet}
    {V0 V1 Y : ℝ → ℝ} {x : ℝ}
    (hv0 : v0.RealizesAt V0 x)
    (hv1 : v1.RealizesAt V1 x)
    (hy : y.RealizesAt Y x) :
    (restartFourEndpointLinearJet v0 v1 y).RealizesAt
      (fun t => restartFourEndpointLinearArithmetic (V0 t) (V1 t) (Y t)) x := by
  apply ((hv1.sub hv0).mul hy |>.add hv0).congr_fun
  funext t
  rfl

def restartFourResidualScalarCellsArithmetic
    (x0 x1 d0 d1 dx0 dx1 normal0 normal1
      n00 n01 n10 n11 : ℝ) : ℝ :=
  let v00 := n00 / d0
  let v01 := n01 / d1
  let v10 := n10 / d0
  let v11 := n11 / d1
  (-2 / restartFourC) *
    (normal1 *
        (dx0 * restartFourEndpointLinearArithmetic v00 v01 x0 -
          dx1 * restartFourEndpointLinearArithmetic v00 v01 x1) -
      normal0 *
        (dx0 * restartFourEndpointLinearArithmetic v10 v11 x0 -
          dx1 * restartFourEndpointLinearArithmetic v10 v11 x1))

def restartFourResidualScalarCellsJet
    (x0 x1 d0 d1 dx0 dx1 normal0 normal1
      n00 n01 n10 n11 : RestartFourScalarJet) : RestartFourScalarJet :=
  let v00 := div n00 d0
  let v01 := div n01 d1
  let v10 := div n10 d0
  let v11 := div n11 d1
  mul (const (-2 / restartFourC))
    (sub
      (mul normal1
        (sub
          (mul dx0 (restartFourEndpointLinearJet v00 v01 x0))
          (mul dx1 (restartFourEndpointLinearJet v00 v01 x1))))
      (mul normal0
        (sub
          (mul dx0 (restartFourEndpointLinearJet v10 v11 x0))
          (mul dx1 (restartFourEndpointLinearJet v10 v11 x1)))))

theorem restartFourResidualScalarCellsJet_value
    (x0 x1 d0 d1 dx0 dx1 normal0 normal1
      n00 n01 n10 n11 : RestartFourScalarJet) :
    (restartFourResidualScalarCellsJet
      x0 x1 d0 d1 dx0 dx1 normal0 normal1 n00 n01 n10 n11).value =
      restartFourResidualScalarCellsArithmetic
        x0.value x1.value d0.value d1.value dx0.value dx1.value
        normal0.value normal1.value n00.value n01.value n10.value n11.value := by
  rfl

def restartFourResidualReducedDirectionalArithmetic
    (q a h0 h1 x0 x1
      x0' x1' d0' d1' dx0' dx1' normal0' normal1'
      n00' n01' n10' n11' : ℝ) : ℝ :=
  (restartFourResidualScalarCellsJet
    ⟨x0, x0'⟩ ⟨x1, x1'⟩
    ⟨restartFourDeltaQuotientArithmetic q h0 h1 0, d0'⟩
    ⟨restartFourDeltaQuotientArithmetic q h0 h1 1, d1'⟩
    ⟨restartFourDeltaPlusArithmetic h0 h1 x0, dx0'⟩
    ⟨restartFourDeltaPlusArithmetic h0 h1 x1, dx1'⟩
    ⟨restartFourDirectNormalPlusArithmetic q a x0, normal0'⟩
    ⟨restartFourDirectNormalPlusArithmetic q a x1, normal1'⟩
    ⟨restartFourNumeratorPlusArithmetic q a h0 h1 x0 0, n00'⟩
    ⟨restartFourNumeratorPlusArithmetic q a h0 h1 x0 1, n01'⟩
    ⟨restartFourNumeratorPlusArithmetic q a h0 h1 x1 0, n10'⟩
    ⟨restartFourNumeratorPlusArithmetic q a h0 h1 x1 1, n11'⟩).slope

theorem restartFourResidualScalarCellsJet_realizesAt
    {x0 x1 d0 d1 dx0 dx1 normal0 normal1
      n00 n01 n10 n11 : RestartFourScalarJet}
    {X0 X1 D0 D1 DX0 DX1 Normal0 Normal1
      N00 N01 N10 N11 : ℝ → ℝ} {t : ℝ}
    (hx0 : x0.RealizesAt X0 t)
    (hx1 : x1.RealizesAt X1 t)
    (hd0 : d0.RealizesAt D0 t)
    (hd1 : d1.RealizesAt D1 t)
    (hdx0 : dx0.RealizesAt DX0 t)
    (hdx1 : dx1.RealizesAt DX1 t)
    (hnormal0 : normal0.RealizesAt Normal0 t)
    (hnormal1 : normal1.RealizesAt Normal1 t)
    (hn00 : n00.RealizesAt N00 t)
    (hn01 : n01.RealizesAt N01 t)
    (hn10 : n10.RealizesAt N10 t)
    (hn11 : n11.RealizesAt N11 t)
    (hd0ne : d0.value ≠ 0)
    (hd1ne : d1.value ≠ 0) :
    (restartFourResidualScalarCellsJet
      x0 x1 d0 d1 dx0 dx1 normal0 normal1 n00 n01 n10 n11).RealizesAt
      (fun s => restartFourResidualScalarCellsArithmetic
        (X0 s) (X1 s) (D0 s) (D1 s) (DX0 s) (DX1 s)
        (Normal0 s) (Normal1 s) (N00 s) (N01 s) (N10 s) (N11 s)) t := by
  have hv00 := hn00.div hd0 hd0ne
  have hv01 := hn01.div hd1 hd1ne
  have hv10 := hn10.div hd0 hd0ne
  have hv11 := hn11.div hd1 hd1ne
  have hL000 := restartFourEndpointLinearJet_realizesAt hv00 hv01 hx0
  have hL001 := restartFourEndpointLinearJet_realizesAt hv00 hv01 hx1
  have hL010 := restartFourEndpointLinearJet_realizesAt hv10 hv11 hx0
  have hL011 := restartFourEndpointLinearJet_realizesAt hv10 hv11 hx1
  have he0 := (hdx0.mul hL000).sub (hdx1.mul hL001)
  have he1 := (hdx0.mul hL010).sub (hdx1.mul hL011)
  have hc := RestartFourScalarJet.realizesAt_const (-2 / restartFourC) t
  apply (hc.mul ((hnormal1.mul he0).sub (hnormal0.mul he1))).congr_fun
  funext s
  rfl

theorem restartFourResidualScalarCellsArithmetic_hasDerivAt
    {X0 X1 D0 D1 DX0 DX1 Normal0 Normal1
      N00 N01 N10 N11 : ℝ → ℝ}
    {x0' x1' d0' d1' dx0' dx1' normal0' normal1'
      n00' n01' n10' n11' t : ℝ}
    (hx0 : HasDerivAt X0 x0' t)
    (hx1 : HasDerivAt X1 x1' t)
    (hd0 : HasDerivAt D0 d0' t)
    (hd1 : HasDerivAt D1 d1' t)
    (hdx0 : HasDerivAt DX0 dx0' t)
    (hdx1 : HasDerivAt DX1 dx1' t)
    (hnormal0 : HasDerivAt Normal0 normal0' t)
    (hnormal1 : HasDerivAt Normal1 normal1' t)
    (hn00 : HasDerivAt N00 n00' t)
    (hn01 : HasDerivAt N01 n01' t)
    (hn10 : HasDerivAt N10 n10' t)
    (hn11 : HasDerivAt N11 n11' t)
    (hd0ne : D0 t ≠ 0)
    (hd1ne : D1 t ≠ 0) :
    HasDerivAt
      (fun s => restartFourResidualScalarCellsArithmetic
        (X0 s) (X1 s) (D0 s) (D1 s) (DX0 s) (DX1 s)
        (Normal0 s) (Normal1 s) (N00 s) (N01 s) (N10 s) (N11 s))
      (restartFourResidualScalarCellsJet
        (mk (X0 t) x0') (mk (X1 t) x1')
        (mk (D0 t) d0') (mk (D1 t) d1')
        (mk (DX0 t) dx0') (mk (DX1 t) dx1')
        (mk (Normal0 t) normal0') (mk (Normal1 t) normal1')
        (mk (N00 t) n00') (mk (N01 t) n01')
        (mk (N10 t) n10') (mk (N11 t) n11')).slope t := by
  exact (restartFourResidualScalarCellsJet_realizesAt
    (realizesAt_mk hx0) (realizesAt_mk hx1)
    (realizesAt_mk hd0) (realizesAt_mk hd1)
    (realizesAt_mk hdx0) (realizesAt_mk hdx1)
    (realizesAt_mk hnormal0) (realizesAt_mk hnormal1)
    (realizesAt_mk hn00) (realizesAt_mk hn01)
    (realizesAt_mk hn10) (realizesAt_mk hn11)
    hd0ne hd1ne).1

theorem restartFourResidualReducedArithmetic_eq_scalarCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourResidualReducedArithmetic q a h0 h1 x0 x1 =
      restartFourResidualScalarCellsArithmetic x0 x1
        (restartFourDeltaQuotientArithmetic q h0 h1 0)
        (restartFourDeltaQuotientArithmetic q h0 h1 1)
        (restartFourDeltaPlusArithmetic h0 h1 x0)
        (restartFourDeltaPlusArithmetic h0 h1 x1)
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1) := by
  rfl

theorem restartFourResidualReducedArithmetic_comp_hasDerivAt_of_cells
    {Q A H0 H1 X0 X1 : ℝ → ℝ}
    {x0' x1' d0' d1' dx0' dx1' normal0' normal1'
      n00' n01' n10' n11' t : ℝ}
    (hx0 : HasDerivAt X0 x0' t)
    (hx1 : HasDerivAt X1 x1' t)
    (hd0 : HasDerivAt
      (fun s => restartFourDeltaQuotientArithmetic (Q s) (H0 s) (H1 s) 0)
      d0' t)
    (hd1 : HasDerivAt
      (fun s => restartFourDeltaQuotientArithmetic (Q s) (H0 s) (H1 s) 1)
      d1' t)
    (hdx0 : HasDerivAt
      (fun s => restartFourDeltaPlusArithmetic (H0 s) (H1 s) (X0 s))
      dx0' t)
    (hdx1 : HasDerivAt
      (fun s => restartFourDeltaPlusArithmetic (H0 s) (H1 s) (X1 s))
      dx1' t)
    (hnormal0 : HasDerivAt
      (fun s => restartFourDirectNormalPlusArithmetic (Q s) (A s) (X0 s))
      normal0' t)
    (hnormal1 : HasDerivAt
      (fun s => restartFourDirectNormalPlusArithmetic (Q s) (A s) (X1 s))
      normal1' t)
    (hn00 : HasDerivAt
      (fun s => restartFourNumeratorPlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) 0) n00' t)
    (hn01 : HasDerivAt
      (fun s => restartFourNumeratorPlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) 1) n01' t)
    (hn10 : HasDerivAt
      (fun s => restartFourNumeratorPlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X1 s) 0) n10' t)
    (hn11 : HasDerivAt
      (fun s => restartFourNumeratorPlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X1 s) 1) n11' t)
    (hd0ne : restartFourDeltaQuotientArithmetic
      (Q t) (H0 t) (H1 t) 0 ≠ 0)
    (hd1ne : restartFourDeltaQuotientArithmetic
      (Q t) (H0 t) (H1 t) 1 ≠ 0) :
    HasDerivAt
      (fun s => restartFourResidualReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s))
      (restartFourResidualReducedDirectionalArithmetic
        (Q t) (A t) (H0 t) (H1 t) (X0 t) (X1 t)
        x0' x1' d0' d1' dx0' dx1' normal0' normal1'
        n00' n01' n10' n11') t := by
  have hcells := restartFourResidualScalarCellsArithmetic_hasDerivAt
    hx0 hx1 hd0 hd1 hdx0 hdx1 hnormal0 hnormal1
    hn00 hn01 hn10 hn11 hd0ne hd1ne
  refine (hcells.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    exact (restartFourResidualReducedArithmetic_eq_scalarCells
      (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm
  · rfl

def restartFourTraceScalarCellsArithmetic
    (kappa p r de dt : ℝ) : ℝ :=
  kappa * p + r * de + dt

def restartFourTraceScalarCellsJet
    (kappa p r de dt : RestartFourScalarJet) : RestartFourScalarJet :=
  add (add (mul kappa p) (mul r de)) dt

theorem restartFourTraceScalarCellsJet_value
    (kappa p r de dt : RestartFourScalarJet) :
    (restartFourTraceScalarCellsJet kappa p r de dt).value =
      restartFourTraceScalarCellsArithmetic
        kappa.value p.value r.value de.value dt.value := by
  rfl

def restartFourTraceReducedDirectionalArithmetic
    (q a h0 h1 x0 x1 kappa' p' r' de' dt' : ℝ) : ℝ :=
  (restartFourTraceScalarCellsJet
    ⟨restartFourKappaReducedArithmetic q a h0 h1, kappa'⟩
    ⟨restartFourPLinearReducedArithmetic q a h0 h1 x0 x1, p'⟩
    ⟨restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
      restartFourDirectNormalPlusArithmetic q a x0, r'⟩
    ⟨restartFourEllReducedArithmetic q a h0 h1 x0 -
      restartFourEllReducedArithmetic q a h0 h1 x1, de'⟩
    ⟨2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1, dt'⟩).slope

theorem restartFourTraceScalarCellsJet_realizesAt
    {kappa p r de dt : RestartFourScalarJet}
    {Kappa P R DE DT : ℝ → ℝ} {x : ℝ}
    (hkappa : kappa.RealizesAt Kappa x)
    (hp : p.RealizesAt P x)
    (hr : r.RealizesAt R x)
    (hde : de.RealizesAt DE x)
    (hdt : dt.RealizesAt DT x) :
    (restartFourTraceScalarCellsJet kappa p r de dt).RealizesAt
      (fun y => restartFourTraceScalarCellsArithmetic
        (Kappa y) (P y) (R y) (DE y) (DT y)) x := by
  apply (((hkappa.mul hp).add (hr.mul hde)).add hdt).congr_fun
  funext y
  rfl

theorem restartFourTraceScalarCellsArithmetic_hasDerivAt
    {Kappa P R DE DT : ℝ → ℝ}
    {kappa' p' r' de' dt' x : ℝ}
    (hkappa : HasDerivAt Kappa kappa' x)
    (hp : HasDerivAt P p' x)
    (hr : HasDerivAt R r' x)
    (hde : HasDerivAt DE de' x)
    (hdt : HasDerivAt DT dt' x) :
    HasDerivAt
      (fun y => restartFourTraceScalarCellsArithmetic
        (Kappa y) (P y) (R y) (DE y) (DT y))
      (restartFourTraceScalarCellsJet
        (mk (Kappa x) kappa') (mk (P x) p') (mk (R x) r')
        (mk (DE x) de') (mk (DT x) dt')).slope x := by
  exact (restartFourTraceScalarCellsJet_realizesAt
    (realizesAt_mk hkappa) (realizesAt_mk hp) (realizesAt_mk hr)
    (realizesAt_mk hde) (realizesAt_mk hdt)).1

def restartFourConstantScalarCellsArithmetic
    (kappa dt p r dg : ℝ) : ℝ :=
  kappa * (dt * p - r * dg)

def restartFourConstantScalarCellsJet
    (kappa dt p r dg : RestartFourScalarJet) : RestartFourScalarJet :=
  mul kappa (sub (mul dt p) (mul r dg))

theorem restartFourConstantScalarCellsJet_value
    (kappa dt p r dg : RestartFourScalarJet) :
    (restartFourConstantScalarCellsJet kappa dt p r dg).value =
      restartFourConstantScalarCellsArithmetic
        kappa.value dt.value p.value r.value dg.value := by
  rfl

def restartFourConstantReducedDirectionalArithmetic
    (q a h0 h1 x0 x1 kappa' dt' p' r' dg' : ℝ) : ℝ :=
  (restartFourConstantScalarCellsJet
    ⟨restartFourKappaReducedArithmetic q a h0 h1, kappa'⟩
    ⟨2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1, dt'⟩
    ⟨restartFourPLinearReducedArithmetic q a h0 h1 x0 x1, p'⟩
    ⟨restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
      restartFourDirectNormalPlusArithmetic q a x0, r'⟩
    ⟨restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 0 -
      restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 1, dg'⟩).slope

theorem restartFourConstantScalarCellsJet_realizesAt
    {kappa dt p r dg : RestartFourScalarJet}
    {Kappa DT P R DG : ℝ → ℝ} {x : ℝ}
    (hkappa : kappa.RealizesAt Kappa x)
    (hdt : dt.RealizesAt DT x)
    (hp : p.RealizesAt P x)
    (hr : r.RealizesAt R x)
    (hdg : dg.RealizesAt DG x) :
    (restartFourConstantScalarCellsJet kappa dt p r dg).RealizesAt
      (fun y => restartFourConstantScalarCellsArithmetic
        (Kappa y) (DT y) (P y) (R y) (DG y)) x := by
  apply (hkappa.mul ((hdt.mul hp).sub (hr.mul hdg))).congr_fun
  funext y
  rfl

theorem restartFourConstantScalarCellsArithmetic_hasDerivAt
    {Kappa DT P R DG : ℝ → ℝ}
    {kappa' dt' p' r' dg' x : ℝ}
    (hkappa : HasDerivAt Kappa kappa' x)
    (hdt : HasDerivAt DT dt' x)
    (hp : HasDerivAt P p' x)
    (hr : HasDerivAt R r' x)
    (hdg : HasDerivAt DG dg' x) :
    HasDerivAt
      (fun y => restartFourConstantScalarCellsArithmetic
        (Kappa y) (DT y) (P y) (R y) (DG y))
      (restartFourConstantScalarCellsJet
        (mk (Kappa x) kappa') (mk (DT x) dt') (mk (P x) p')
        (mk (R x) r') (mk (DG x) dg')).slope x := by
  exact (restartFourConstantScalarCellsJet_realizesAt
    (realizesAt_mk hkappa) (realizesAt_mk hdt) (realizesAt_mk hp)
    (realizesAt_mk hr) (realizesAt_mk hdg)).1

theorem restartFourTraceReducedArithmetic_eq_scalarCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourTraceReducedArithmetic q a h0 h1 x0 x1 =
      restartFourTraceScalarCellsArithmetic
        (restartFourKappaReducedArithmetic q a h0 h1)
        (restartFourPLinearReducedArithmetic q a h0 h1 x0 x1)
        (restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
          restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourEllReducedArithmetic q a h0 h1 x0 -
          restartFourEllReducedArithmetic q a h0 h1 x1)
        (2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1) := by
  rfl

theorem restartFourConstantReducedArithmetic_eq_scalarCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourConstantReducedArithmetic q a h0 h1 x0 x1 =
      restartFourConstantScalarCellsArithmetic
        (restartFourKappaReducedArithmetic q a h0 h1)
        (2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1)
        (restartFourPLinearReducedArithmetic q a h0 h1 x0 x1)
        (restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
          restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 0 -
          restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 1) := by
  rfl

theorem restartFourTraceReducedArithmetic_comp_hasDerivAt_of_cells
    {Q A H0 H1 X0 X1 : ℝ → ℝ}
    {kappa' p' r' de' dt' t : ℝ}
    (hkappa : HasDerivAt
      (fun s => restartFourKappaReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s)) kappa' t)
    (hp : HasDerivAt
      (fun s => restartFourPLinearReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) p' t)
    (hr : HasDerivAt
      (fun s => restartFourAmplitudeZeroReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s) *
        restartFourDirectNormalPlusArithmetic (Q s) (A s) (X0 s)) r' t)
    (hde : HasDerivAt
      (fun s => restartFourEllReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X0 s) -
        restartFourEllReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X1 s)) de' t)
    (hdt : HasDerivAt
      (fun s => 2 - restartFourSigmaReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) dt' t) :
    HasDerivAt
      (fun s => restartFourTraceReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s))
      (restartFourTraceReducedDirectionalArithmetic
        (Q t) (A t) (H0 t) (H1 t) (X0 t) (X1 t)
        kappa' p' r' de' dt') t := by
  have hcells := restartFourTraceScalarCellsArithmetic_hasDerivAt
    hkappa hp hr hde hdt
  refine (hcells.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    exact (restartFourTraceReducedArithmetic_eq_scalarCells
      (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm
  · rfl

theorem restartFourConstantReducedArithmetic_comp_hasDerivAt_of_cells
    {Q A H0 H1 X0 X1 : ℝ → ℝ}
    {kappa' dt' p' r' dg' t : ℝ}
    (hkappa : HasDerivAt
      (fun s => restartFourKappaReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s)) kappa' t)
    (hdt : HasDerivAt
      (fun s => 2 - restartFourSigmaReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) dt' t)
    (hp : HasDerivAt
      (fun s => restartFourPLinearReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) p' t)
    (hr : HasDerivAt
      (fun s => restartFourAmplitudeZeroReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s) *
        restartFourDirectNormalPlusArithmetic (Q s) (A s) (X0 s)) r' t)
    (hdg : HasDerivAt
      (fun s => restartFourGLinearReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s) 0 -
        restartFourGLinearReducedArithmetic
          (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s) 1) dg' t) :
    HasDerivAt
      (fun s => restartFourConstantReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s))
      (restartFourConstantReducedDirectionalArithmetic
        (Q t) (A t) (H0 t) (H1 t) (X0 t) (X1 t)
        kappa' dt' p' r' dg') t := by
  have hcells := restartFourConstantScalarCellsArithmetic_hasDerivAt
    hkappa hdt hp hr hdg
  refine (hcells.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    exact (restartFourConstantReducedArithmetic_eq_scalarCells
      (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm
  · rfl

def restartFourDiscriminantScalarCellsArithmetic
    (trace constant : ℝ) : ℝ :=
  trace ^ 2 - 4 * constant

def restartFourDiscriminantScalarCellsJet
    (trace constant : RestartFourScalarJet) : RestartFourScalarJet :=
  sub (mul trace trace) (mul (const 4) constant)

theorem restartFourDiscriminantScalarCellsJet_value
    (trace constant : RestartFourScalarJet) :
    (restartFourDiscriminantScalarCellsJet trace constant).value =
      restartFourDiscriminantScalarCellsArithmetic
        trace.value constant.value := by
  simp only [restartFourDiscriminantScalarCellsJet,
    restartFourDiscriminantScalarCellsArithmetic,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.const]
  ring

theorem restartFourDiscriminantScalarCellsJet_realizesAt
    {trace constant : RestartFourScalarJet}
    {Trace Constant : ℝ → ℝ} {x : ℝ}
    (htrace : trace.RealizesAt Trace x)
    (hconstant : constant.RealizesAt Constant x) :
    (restartFourDiscriminantScalarCellsJet trace constant).RealizesAt
      (fun y => restartFourDiscriminantScalarCellsArithmetic
        (Trace y) (Constant y)) x := by
  have hfour := RestartFourScalarJet.realizesAt_const 4 x
  apply ((htrace.mul htrace).sub (hfour.mul hconstant)).congr_fun
  funext y
  simp only [restartFourDiscriminantScalarCellsArithmetic, pow_two]
  rfl

theorem restartFourDiscriminantScalarCellsArithmetic_hasDerivAt
    {Trace Constant : ℝ → ℝ} {trace' constant' x : ℝ}
    (htrace : HasDerivAt Trace trace' x)
    (hconstant : HasDerivAt Constant constant' x) :
    HasDerivAt
      (fun y => restartFourDiscriminantScalarCellsArithmetic
        (Trace y) (Constant y))
      (restartFourDiscriminantScalarCellsJet
        ⟨Trace x, trace'⟩ ⟨Constant x, constant'⟩).slope x := by
  exact (restartFourDiscriminantScalarCellsJet_realizesAt
    (realizesAt_mk htrace) (realizesAt_mk hconstant)).1

def restartFourDiscriminantReducedDirectionalArithmetic
    (q a h0 h1 x0 x1 trace' constant' : ℝ) : ℝ :=
  (restartFourDiscriminantScalarCellsJet
    ⟨restartFourTraceReducedArithmetic q a h0 h1 x0 x1, trace'⟩
    ⟨restartFourConstantReducedArithmetic q a h0 h1 x0 x1, constant'⟩).slope

theorem restartFourDiscriminantReducedArithmetic_eq_scalarCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1 =
      restartFourDiscriminantScalarCellsArithmetic
        (restartFourTraceReducedArithmetic q a h0 h1 x0 x1)
        (restartFourConstantReducedArithmetic q a h0 h1 x0 x1) := by
  rfl

theorem restartFourDiscriminantReducedArithmetic_comp_hasDerivAt_of_trace_constant
    {Q A H0 H1 X0 X1 : ℝ → ℝ} {trace' constant' t : ℝ}
    (htrace : HasDerivAt
      (fun s => restartFourTraceReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) trace' t)
    (hconstant : HasDerivAt
      (fun s => restartFourConstantReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) constant' t) :
    HasDerivAt
      (fun s => restartFourDiscriminantReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s))
      (restartFourDiscriminantReducedDirectionalArithmetic
        (Q t) (A t) (H0 t) (H1 t) (X0 t) (X1 t)
        trace' constant') t := by
  have hcells := restartFourDiscriminantScalarCellsArithmetic_hasDerivAt
    htrace hconstant
  refine (hcells.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    exact (restartFourDiscriminantReducedArithmetic_eq_scalarCells
      (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm
  · rfl

def restartFourHopfScalarCellsArithmetic
    (trace discriminant : ℝ) : ℝ :=
  trace / 2 - discriminant / 4

def restartFourHopfScalarCellsJet
    (trace discriminant : RestartFourScalarJet) : RestartFourScalarJet :=
  sub (div trace (const 2)) (div discriminant (const 4))

theorem restartFourHopfScalarCellsJet_value
    (trace discriminant : RestartFourScalarJet) :
    (restartFourHopfScalarCellsJet trace discriminant).value =
      restartFourHopfScalarCellsArithmetic
        trace.value discriminant.value := by
  rfl

theorem restartFourHopfScalarCellsJet_realizesAt
    {trace discriminant : RestartFourScalarJet}
    {Trace Discriminant : ℝ → ℝ} {x : ℝ}
    (htrace : trace.RealizesAt Trace x)
    (hdiscriminant : discriminant.RealizesAt Discriminant x) :
    (restartFourHopfScalarCellsJet trace discriminant).RealizesAt
      (fun y => restartFourHopfScalarCellsArithmetic
        (Trace y) (Discriminant y)) x := by
  have htwo := RestartFourScalarJet.realizesAt_const 2 x
  have hfour := RestartFourScalarJet.realizesAt_const 4 x
  have htwo_ne : (RestartFourScalarJet.const 2).value ≠ 0 := by
    change (2 : ℝ) ≠ 0
    norm_num
  have hfour_ne : (RestartFourScalarJet.const 4).value ≠ 0 := by
    change (4 : ℝ) ≠ 0
    norm_num
  apply ((htrace.div htwo htwo_ne).sub
    (hdiscriminant.div hfour hfour_ne)).congr_fun
  funext y
  rfl

theorem restartFourHopfScalarCellsArithmetic_hasDerivAt
    {Trace Discriminant : ℝ → ℝ} {trace' discriminant' x : ℝ}
    (htrace : HasDerivAt Trace trace' x)
    (hdiscriminant : HasDerivAt Discriminant discriminant' x) :
    HasDerivAt
      (fun y => restartFourHopfScalarCellsArithmetic
        (Trace y) (Discriminant y))
      (restartFourHopfScalarCellsJet
        ⟨Trace x, trace'⟩ ⟨Discriminant x, discriminant'⟩).slope x := by
  exact (restartFourHopfScalarCellsJet_realizesAt
    (realizesAt_mk htrace) (realizesAt_mk hdiscriminant)).1

def restartFourHopfReducedDirectionalArithmetic
    (q a h0 h1 x0 x1 trace' discriminant' : ℝ) : ℝ :=
  (restartFourHopfScalarCellsJet
    ⟨restartFourTraceReducedArithmetic q a h0 h1 x0 x1, trace'⟩
    ⟨restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1,
      discriminant'⟩).slope

theorem restartFourHopfReducedArithmetic_eq_scalarCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourHopfReducedArithmetic q a h0 h1 x0 x1 =
      restartFourHopfScalarCellsArithmetic
        (restartFourTraceReducedArithmetic q a h0 h1 x0 x1)
        (restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1) := by
  rfl

theorem restartFourHopfReducedArithmetic_comp_hasDerivAt_of_trace_discriminant
    {Q A H0 H1 X0 X1 : ℝ → ℝ} {trace' discriminant' t : ℝ}
    (htrace : HasDerivAt
      (fun s => restartFourTraceReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) trace' t)
    (hdiscriminant : HasDerivAt
      (fun s => restartFourDiscriminantReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) discriminant' t) :
    HasDerivAt
      (fun s => restartFourHopfReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s))
      (restartFourHopfReducedDirectionalArithmetic
        (Q t) (A t) (H0 t) (H1 t) (X0 t) (X1 t)
        trace' discriminant') t := by
  have hcells := restartFourHopfScalarCellsArithmetic_hasDerivAt
    htrace hdiscriminant
  refine (hcells.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    exact (restartFourHopfReducedArithmetic_eq_scalarCells
      (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm
  · rfl

end

end ProofProject
