module

public import ProofProject.TwoRestartCurrentParametricExternalMultiplier
public import ProofProject.TwoRestartGeneralPureNormalDecodedReturn
public import ProofProject.TwoRestartGeneralPhysicalNormalColumn
public import ProofProject.TwoRestartPhysicalWeightedAnalyticity
public import ProofProject.TwoRestartPhaseTwoStepRegularJointCollar

@[expose] public section


/-!
# The arbitrary-restart current external-multiplier first jet

This file computes the complete weight-one differential of the analytic
external multiplier. The calculation is first performed in the coefficient-to-factor chart and is then transported to the current physical
chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

theorem canonicalMonicEnergy_comp_equiv_uniform
    {r : ℕ} {I K : Type*} [Fintype I] [Fintype K]
    (e : I ≃ K) (lam w : K → ℝ) :
    canonicalMonicEnergy r (lam ∘ e) (w ∘ e) =
      canonicalMonicEnergy r lam w := by
  unfold canonicalMonicEnergy
  rw [canonicalMonicPolynomial_comp_equiv e]
  exact e.sum_comp
    (fun i ↦ w i * (canonicalMonicPolynomial r lam w).eval (lam i) ^ 2)

theorem canonicalMonicEnergy_appendZeroWeight_uniform
    {r n m : ℕ} (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    canonicalMonicEnergy r (Fin.append lam external) (appendZeroWeight m w) =
      canonicalMonicEnergy r lam w := by
  unfold canonicalMonicEnergy
  rw [canonicalMonicPolynomial_appendZeroWeight]
  simp [appendZeroWeight, Fin.sum_univ_add]

set_option maxHeartbeats 4000000 in
/-- On the nondegenerate monic locus, the normalized-residual two-step
multiplier is the product-square divided by its total incoming shape.  This
version remains meaningful at a zero incoming coordinate. -/
theorem twoRestartNormalizedTwoStepMultiplier_eq_productShape
    {r : ℕ} {I : Type*} [Fintype I]
    {lam w : I → ℝ} {i : I} {A B : ℝ[X]}
    (hA : canonicalMonicPolynomial r lam w = A)
    (hB : canonicalMonicPolynomial r lam
      (generalSquaredWeightMap r lam w) = B)
    (hA0 : A.eval 0 ≠ 0) (hB0 : B.eval 0 ≠ 0)
    (hEA : canonicalMonicEnergy r lam w ≠ 0)
    (hEB : canonicalMonicEnergy r lam
      (generalSquaredWeightMap r lam w) ≠ 0) :
    twoRestartNormalizedTwoStepMultiplier r lam w i =
      (A.eval (lam i) * B.eval (lam i)) ^ 2 /
        ∑ j, w j * (A.eval (lam j) * B.eval (lam j)) ^ 2 := by
  let first := generalSquaredWeightMap r lam w
  let EA := canonicalMonicEnergy r lam w
  let EB := canonicalMonicEnergy r lam first
  have hfirstMonic : first = generalMonicSquaredWeightMap r lam w := by
    simpa only [first, hA] using
      generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
        r lam w (by simpa only [hA] using hA0)
  have hfirst (j : I) : first j =
      w j * A.eval (lam j) ^ 2 / EA := by
    rw [hfirstMonic]
    simp only [generalMonicSquaredWeightMap, EA, hA]
  have hshape :
      (∑ j, w j * (A.eval (lam j) * B.eval (lam j)) ^ 2) =
        EA * EB := by
    calc
      _ = EA * ∑ j, first j * B.eval (lam j) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hfirst j]
        field_simp [show EA ≠ 0 by simpa only [EA] using hEA]
      _ = EA * EB := by
        congr 1
        unfold EB canonicalMonicEnergy
        rw [show canonicalMonicPolynomial r lam first = B by
          simpa only [first] using hB]
  have hresEA : canonicalResidualEnergy r lam w =
      (A.eval 0)⁻¹ ^ 2 * EA := by
    unfold canonicalResidualEnergy EA canonicalMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [canonicalResidualPolynomial_eval]
    simp only [← canonicalMonicPolynomial_eval, hA]
    ring
  have hresEB : canonicalResidualEnergy r lam first =
      (B.eval 0)⁻¹ ^ 2 * EB := by
    unfold canonicalResidualEnergy EB canonicalMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [canonicalResidualPolynomial_eval]
    simp only [← canonicalMonicPolynomial_eval,
      show canonicalMonicPolynomial r lam first = B by
        simpa only [first] using hB]
    ring
  unfold twoRestartNormalizedTwoStepMultiplier
  dsimp only
  change
    (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 /
          canonicalResidualEnergy r lam w *
        ((canonicalResidualPolynomial r lam first).eval (lam i) ^ 2 /
          canonicalResidualEnergy r lam first) = _
  rw [hresEA, hresEB, canonicalResidualPolynomial_eval,
    canonicalResidualPolynomial_eval, hA,
    show canonicalMonicPolynomial r lam first = B by
      simpa only [first] using hB,
    hshape]
  simp only [← canonicalMonicPolynomial_eval, hA,
    show canonicalMonicPolynomial r lam first = B by
      simpa only [first] using hB]
  field_simp [hA0, hB0,
    show EA ≠ 0 by simpa only [EA] using hEA,
    show EB ≠ 0 by simpa only [EB, first] using hEB]

/-- The factor-coordinate direction corresponding to a scalar core direction
`(u,B)`.  Its coordinate order is `(0,u,deltaC,deltaH₀,…)` after including
the recovery coordinate. -/
def twoRestartFullCoreFactorDirection {r : ℕ} (hr : 2 ≤ r)
    (u : ℝ) (B : Fin (r - 1) → ℝ) :
    TwoRestartPhaseFactorState r :=
  (0, fun j ↦ if h : j.1 = 0 then u else B ⟨j.1 - 1, by omega⟩)

@[simp] theorem twoRestartFullCoreFactorDirection_fst
    {r : ℕ} (hr : 2 ≤ r) (u : ℝ) (B : Fin (r - 1) → ℝ) :
    (twoRestartFullCoreFactorDirection hr u B).1 = 0 := rfl

@[simp] theorem twoRestartFullCoreFactorDirection_U
    {r : ℕ} (hr : 2 ≤ r) (u : ℝ) (B : Fin (r - 1) → ℝ) :
    (twoRestartFullCoreFactorDirection hr u B).2
        ⟨0, by omega⟩ = u := by
  simp [twoRestartFullCoreFactorDirection]

@[simp] theorem twoRestartFullCoreFactorDirection_C
    {r : ℕ} (hr : 2 ≤ r) (u : ℝ) (B : Fin (r - 1) → ℝ) :
    (twoRestartFullCoreFactorDirection hr u B).2
        ⟨1, by omega⟩ = B (scalarHopfCIndex hr) := by
  simp [twoRestartFullCoreFactorDirection, scalarHopfCIndex]

@[simp] theorem twoRestartFullCoreFactorDirection_H
    {r : ℕ} (hr : 2 ≤ r) (u : ℝ) (B : Fin (r - 1) → ℝ)
    (j : Fin (r - 2)) :
    (twoRestartFullCoreFactorDirection hr u B).2
        ⟨(j : ℕ) + 2, by omega⟩ = B (scalarHopfHIndex hr j) := by
  change B ⟨(j : ℕ) + 1, by omega⟩ = B (scalarHopfHIndex hr j)
  congr 1

@[simp] theorem twoRestartCurrentRawPhaseDirectionToScalar_fullCore
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (u : ℝ) (B : Fin (r - 1) → ℝ) :
    twoRestartCurrentRawPhaseDirectionToScalar source
        (twoRestartFullCoreFactorDirection
          source.restart_ge_two u B) =
      scalarHopfStateJoin source.restart_ge_two 0 u B 0 := by
  unfold twoRestartCurrentRawPhaseDirectionToScalar
  congr 1

/-- Along a full core factor direction the monic `H` coordinate varies by
the lower polynomial represented by the `delta H` entries of `B`. -/
theorem twoRestartPhaseFactorStateH_add_fullCoreFactorDirection
    {r : ℕ} (hr : 2 ≤ r) (y : TwoRestartPhaseFactorState r)
    (s u : ℝ) (B : Fin (r - 1) → ℝ) :
    twoRestartPhaseFactorStateH hr
        (y + s • twoRestartFullCoreFactorDirection hr u B) =
    twoRestartPhaseFactorStateH hr y +
        C s * scalarHopfHVariation hr B := by
  have hdir (j : Fin (r - 2)) :
      (s • twoRestartFullCoreFactorDirection hr u B).2
          ⟨(j : ℕ) + 2, by omega⟩ =
        s * B (scalarHopfHIndex hr j) := by
    change s *
        (twoRestartFullCoreFactorDirection hr u B).2
          ⟨(j : ℕ) + 2, by omega⟩ = _
    rw [twoRestartFullCoreFactorDirection_H]
  unfold twoRestartPhaseFactorStateH scalarHopfHVariation
    generalMonicPolynomial
  simp only [Prod.snd_add, Pi.add_apply, hdir, map_add, map_mul,
    Finset.mul_sum]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have hsum :
      (∑ j : Fin (r - 2),
          C s * C (B (scalarHopfHIndex hr j)) * X ^ (j : ℕ)) =
        ∑ j : Fin (r - 2),
          C s * (C (B (scalarHopfHIndex hr j)) * X ^ (j : ℕ)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

/-- The normalized external multiplier written in the intrinsic phase chart.
The denominator is the square of the factor coordinate `C`. -/
def twoRestartPhaseExternalMultiplier
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2) (c : TwoRestartPhaseCoefficientState r) : ℝ :=
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhaseCoefficientPartner source q c
  let factorC := (twoRestartPhaseCoordinateMap source q c).2
    ⟨1, by have hr := source.restart_ge_four; omega⟩
  ((A.eval (source.germ.externalRoot q g) *
      B.eval (source.germ.externalRoot q g)) / factorC) ^ 2

/-- The normalized two-block multiplier written in the intrinsic
coefficient chart on the zero-external face. -/
def twoRestartPhaseNormalizedExternalMultiplier
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2) (c : TwoRestartPhaseCoefficientState r) : ℝ :=
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let A := twoRestartPhaseIncomingPolynomial c
  let D := twoRestartPhaseCoefficientPartner source q c
  let x := source.germ.externalRoot q g
  (A.eval x * D.eval x) ^ 2 /
    ∑ i : Fin (r + 2), w i *
      (A.eval (source.germ.coreRoot q i) *
        D.eval (source.germ.coreRoot q i)) ^ 2

/-- The normalized phase multiplier is one at every displayed base
point where the partner chart is regular. -/
theorem twoRestartPhaseNormalizedExternalMultiplier_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (g : Fin 2) :
    twoRestartPhaseNormalizedExternalMultiplier source q g
        (twoRestartPhaseCoefficientBase source q a) = 1 := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let w := twoRestartPhasePWeight source q a
  have hw : twoRestartPhaseCoefficientChartToWeight source q c₀ = w := by
    simpa only [c₀, w, twoRestartPhasePWeight] using
      twoRestartPhaseCoefficientChartToWeight_base source hq a
  have hA : twoRestartPhaseIncomingPolynomial c₀ = source.P q := by
    simpa only [c₀] using
      twoRestartPhaseCoefficientBase_incoming source hq a
  have hD : twoRestartPhaseCoefficientPartner source q c₀ =
      source.Q q := by
    rw [twoRestartPhaseCoefficientPartner, hA]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hden : (∑ i : Fin (r + 2), w i *
      ((source.P q).eval (source.germ.coreRoot q i) *
        (source.Q q).eval (source.germ.coreRoot q i)) ^ 2) =
      source.C0 ^ 2 := by
    calc
      _ = ∑ i : Fin (r + 2), w i * source.C0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have ht :=
          (twoRestartScalarFactorAt source q hq).coreRoot_product_eq_C0
            source.restart_ge_two i
        rw [twoRestartScalarFactorAt_coreRoot source hq i] at ht
        rw [show (source.P q).eval (source.germ.coreRoot q i) *
              (source.Q q).eval (source.germ.coreRoot q i) = source.C0 by
          simpa [twoRestartScalarFactorAt] using ht]
      _ = source.C0 ^ 2 := by
        rw [← Finset.sum_mul,
          show (∑ i : Fin (r + 2), w i) = 1 by
            simpa only [w] using
              twoRestartPhasePWeight_sum source hq a,
          one_mul]
  have hext := source.external_sheet_on q hq g
  simp only [twoRestartPhaseNormalizedExternalMultiplier, c₀,
    hw, hA, hD]
  rw [hext, hden]
  field_simp [ne_of_gt source.C0_pos]

/-- The phase external multiplier is one on every displayed source fixed
sheet for which the partner chart is regular. -/
theorem twoRestartPhaseExternalMultiplier_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (g : Fin 2) :
    twoRestartPhaseExternalMultiplier source q g
        (twoRestartPhaseCoefficientBase source q a) = 1 := by
  have hphi := twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hincoming := twoRestartPhaseCoefficientBase_incoming source hq a
  have hpartner : twoRestartPhaseCoefficientPartner source q
      (twoRestartPhaseCoefficientBase source q a) = source.Q q := by
    rw [twoRestartPhaseCoefficientPartner, hincoming]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hprod := source.external_sheet_on q hq g
  have hincoming' : generalMonicPolynomial r
      (twoRestartPhaseCoefficientBase source q a).2 = source.P q :=
    hincoming
  simp only [twoRestartPhaseExternalMultiplier, hincoming', hpartner,
    hphi, twoRestartPhaseIntrinsicBase]
  simp
  rw [hprod]
  field_simp [ne_of_gt source.C0_pos]
  simp

set_option maxHeartbeats 6000000 in
/-- Differentiated factor reconstruction at an arbitrary evaluation point.
This is the degree-uniform product jet used both at core and external nodes. -/
theorem hasDerivAt_twoRestartPhaseProduct_of_phaseJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a u : ℝ} {B : Fin (r - 1) → ℝ}
    (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (t : ℝ) (hta : t ≠ a)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v =
        twoRestartFullCoreFactorDirection source.restart_ge_two u B) :
    HasDerivAt
      (fun s : ℝ ↦
        (twoRestartPhaseIncomingPolynomial
          (twoRestartPhaseCoefficientBase source q a + s • v)).eval t *
        (twoRestartPhaseCoefficientPartner source q
          (twoRestartPhaseCoefficientBase source q a + s • v)).eval t)
      ((scalarHopfDelta source.germ.coreRoot q).eval t *
          (scalarHopfHVariation source.restart_ge_two B).eval t +
        B (scalarHopfCIndex source.restart_ge_two) +
        u * ((scalarHopfDelta source.germ.coreRoot q).eval t -
          (scalarHopfDelta source.germ.coreRoot q).eval a) / (t - a)) 0 := by
  let hr := source.restart_ge_two
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let target := twoRestartFullCoreFactorDirection hr u B
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let product : ℝ → ℝ := fun s ↦
    (twoRestartPhaseIncomingPolynomial (line s)).eval t *
      (twoRestartPhaseCoefficientPartner source q (line s)).eval t
  let productJet : ℝ :=
    Delta.eval t * (scalarHopfHVariation hr B).eval t +
      B (scalarHopfCIndex hr) +
      u * (Delta.eval t - Delta.eval a) / (t - a)
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_analyticAt_base source hq a hdetQ
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa only [phi, c₀, target] using hv ▸ hphiLineRaw
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have hva : v.1 = 0 := by
    have htangent := hinputRoot.unique houtputRoot
    simpa [target] using htangent
  have hrootLine (s : ℝ) : (line s).1 = a := by
    simp [line, c₀, twoRestartPhaseCoefficientBase, hva]
  have hphiBase : phi c₀ =
      twoRestartPhaseIntrinsicBase source q a := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hlocal :=
    eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap
      source hq a hdetQ
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      twoRestartPhaseFactorCoordinateReconstruction hr Delta
          (phi (line s)) =
        twoRestartPhaseFactorProduct (line s).1
          (twoRestartPhaseIncomingPolynomial (line s))
          (twoRestartPhaseCoefficientPartner source q (line s)) := by
    have htendsto : Tendsto line (nhds 0) (nhds c₀) := by
      simpa only [hline₀] using hline.continuousAt.tendsto
    exact htendsto.eventually hlocal
  let recEval : TwoRestartPhaseFactorState r → ℝ := fun y ↦
    (twoRestartPhaseFactorCoordinateReconstruction hr Delta y).eval t
  have hrecTarget : HasDerivAt
      (fun s : ℝ ↦ recEval (phi c₀ + s • target))
      ((t - a) * productJet) 0 := by
    have hexplicit : (fun s : ℝ ↦ recEval (phi c₀ + s • target)) =
        fun s ↦ recEval (phi c₀) + s * ((t - a) * productJet) := by
      funext s
      have hH :=
        twoRestartPhaseFactorStateH_add_fullCoreFactorDirection
          hr (phi c₀) s u B
      have htargetFst : (s • target).1 = 0 := by simp [target]
      have htargetU : (s • target).2 ⟨0, by omega⟩ = s * u := by
        change s * target.2 ⟨0, by omega⟩ = s * u
        rw [show target.2 ⟨0, by omega⟩ = u by simp [target]]
      have htargetC : (s • target).2 ⟨1, by omega⟩ =
          s * B (scalarHopfCIndex hr) := by
        change s * target.2 ⟨1, by omega⟩ = _
        rw [show target.2 ⟨1, by omega⟩ =
          B (scalarHopfCIndex hr) by simp [target]]
      simp only [recEval,
        twoRestartPhaseFactorCoordinateReconstruction,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      rw [hH]
      simp only [eval_add, eval_mul, eval_C]
      rw [hphiBase]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [htargetFst, htargetU, htargetC]
      simp only [twoRestartPhaseIntrinsicBase]
      simp only [if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl]
      have hne : t - a ≠ 0 := sub_ne_zero.mpr hta
      dsimp only [productJet]
      field_simp [hne]
      ring
    rw [hexplicit]
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((t - a) * productJet)).const_add
        (recEval (phi c₀))
  have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
    (twoRestartPhaseFactorCoordinateReconstruction_eval_analyticAt
      hr Delta t (phi c₀)).differentiableAt
  have hactualRaw : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s))
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hphiLine (by rw [hline₀])
  have htargetLine : HasDerivAt
      (fun s : ℝ ↦ phi c₀ + s • target) target 0 := by
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add (phi c₀)
  have htargetRaw : HasDerivAt
      (recEval ∘ fun s : ℝ ↦ phi c₀ + s • target)
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 htargetLine (by simp)
  have hrecActual : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s)) ((t - a) * productJet) 0 :=
    hactualRaw.congr_deriv (htargetRaw.unique hrecTarget)
  have hfactorActual : HasDerivAt
      (fun s ↦
        (twoRestartPhaseFactorProduct (line s).1
          (twoRestartPhaseIncomingPolynomial (line s))
          (twoRestartPhaseCoefficientPartner source q (line s))).eval t)
      ((t - a) * productJet) 0 := by
    apply hrecActual.congr_of_eventuallyEq
    filter_upwards [hlocalLine] with s hs
    exact (congrArg (fun R : ℝ[X] ↦ R.eval t) hs).symm
  have hfactorFormula : (fun s ↦
      (twoRestartPhaseFactorProduct (line s).1
        (twoRestartPhaseIncomingPolynomial (line s))
        (twoRestartPhaseCoefficientPartner source q (line s))).eval t) =
      fun s ↦ (t - a) * product s := by
    funext s
    simp [twoRestartPhaseFactorProduct, product, hrootLine,
      eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hfactorFormula] at hfactorActual
  have hdiv := hfactorActual.div_const (t - a)
  have hproduct : HasDerivAt product productJet 0 := by
    have heq : product =ᶠ[nhds 0]
        fun s ↦ (t - a) * product s / (t - a) := by
      filter_upwards with s
      field_simp [sub_ne_zero.mpr hta]
    have ht := hdiv.congr_of_eventuallyEq heq
    apply ht.congr_deriv
    field_simp [sub_ne_zero.mpr hta]
  simpa only [product, line, c₀, productJet, Delta, hr] using hproduct

set_option maxHeartbeats 8000000 in
/-- The total two-block core shape has derivative `2 C₀ deltaC`; the
pure-normal pole term cancels by the nodal interpolation identity. -/
theorem hasDerivAt_twoRestartPhase_twoBlockShapeSum_of_phaseJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a u : ℝ} {B : Fin (r - 1) → ℝ}
    (hq : q ∈ source.parameterDomain)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ a)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v =
        twoRestartFullCoreFactorDirection source.restart_ge_two u B) :
    HasDerivAt
      (fun s : ℝ ↦
        let c := twoRestartPhaseCoefficientBase source q a + s • v
        let w := twoRestartPhaseCoefficientChartToWeight source q c
        let A := twoRestartPhaseIncomingPolynomial c
        let D := twoRestartPhaseCoefficientPartner source q c
        ∑ i : Fin (r + 2), w i *
          (A.eval (source.germ.coreRoot q i) *
            D.eval (source.germ.coreRoot q i)) ^ 2)
      (2 * source.C0 * B (scalarHopfCIndex source.restart_ge_two)) 0 := by
  let hr := source.restart_ge_two
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let weight := twoRestartPhaseCoefficientChartToWeight source q
  let w₀ := weight c₀
  let z := (fderiv ℝ weight c₀) v
  have hP : generalMonicPolynomial r c₀.2 = source.P q :=
    twoRestartPhaseCoefficientBase_incoming source hq a
  have hPeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval (source.germ.coreRoot q i) ≠ 0 := by
    intro i
    rw [hP]
    exact source.core_P_eval_ne_zero hq i
  have hraw₀ : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c₀.1
        (generalMonicPolynomial r c₀.2) i) ≠ 0 := by
    rw [show c₀.1 = a by rfl, hP]
    exact twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source hq a
  have hweightAnalytic : AnalyticAt ℝ weight c₀ := by
    simpa only [weight] using
      twoRestartPhaseCoefficientChartToWeight_analyticAt
        hq hPeval hraw₀
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline₀ : line 0 = c₀ := by simp [line]
  have hw : HasDerivAt (fun s ↦ weight (line s)) z 0 := by
    change HasDerivAt (weight ∘ line) z 0
    simpa [z] using
      hweightAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
  have hsumZ : ∑ i : Fin (r + 2), z i = 0 := by
    have hcoord (i : Fin (r + 2)) :
        HasDerivAt (fun s ↦ weight (line s) i) (z i) 0 := by
      have hi := (hasFDerivAt_pi'.1 hw.hasFDerivAt i).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.proj_apply] using hi
    have hsumDeriv := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin (r + 2)))) (fun i _ ↦ hcoord i)
    let rawSum : TwoRestartPhaseCoefficientState r → ℝ := fun c ↦
      ∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q c.1
          (generalMonicPolynomial r c.2) i
    have hrawContinuous : ContinuousAt (rawSum ∘ line) 0 := by
      have heval (i : Fin (r + 2)) : AnalyticAt ℝ
          (fun c : TwoRestartPhaseCoefficientState r ↦
            (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i)) c₀ := by
        simp only [generalMonicPolynomial_eval, generalMonicEval,
          lowerPolynomialEval]
        apply analyticAt_const.add
        apply Finset.univ.analyticAt_fun_sum
        intro j _
        let proj : (Fin r → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) j
        have hc : AnalyticAt ℝ
            (fun c : TwoRestartPhaseCoefficientState r ↦ c.2 j) c₀ := by
          change AnalyticAt ℝ (proj ∘ Prod.snd) c₀
          exact (proj.analyticAt _).comp analyticAt_snd
        exact hc.mul analyticAt_const
      have hrawCoord (i : Fin (r + 2)) : AnalyticAt ℝ
          (fun c : TwoRestartPhaseCoefficientState r ↦
            twoRestartPhaseCoefficientRawWeight source q c.1
              (generalMonicPolynomial r c.2) i) c₀ := by
        unfold twoRestartPhaseCoefficientRawWeight
        exact (analyticAt_const.sub analyticAt_fst).div
          ((heval i).mul analyticAt_const)
          (mul_ne_zero (hPeval i) (source.core_delta_derivative_ne_zero hq i))
      have hrawAnalytic : AnalyticAt ℝ rawSum c₀ :=
        Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawCoord i
      exact hrawAnalytic.continuousAt.comp_of_eq
        hline.continuousAt hline₀
    have hrawLine₀ : rawSum (line 0) ≠ 0 := by
      rw [hline₀]
      exact hraw₀
    have heq : (∑ i : Fin (r + 2), fun s ↦ weight (line s) i) =ᶠ[nhds 0]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hrawContinuous.eventually_ne hrawLine₀] with s hs
      simpa only [Finset.sum_apply, weight, rawSum,
        twoRestartPhaseCoefficientChartToWeight] using
        twoRestartPhaseCoefficientWeight_sum_eq_one hs
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 :=
      hasDerivAt_const 0 1
    exact hsumDeriv.unique (hconst.congr_of_eventuallyEq heq)
  have hw₀ : w₀ = scalarHopfPhaseWeightP source.Q
      source.germ.coreRoot q a := by
    simpa only [w₀, weight, twoRestartPhasePWeight] using
      twoRestartPhaseCoefficientChartToWeight_base source hq a
  have hsumKernel : ∑ i : Fin (r + 2),
      w₀ i / (source.germ.coreRoot q i - a) = 0 := by
    have hQdegree : (source.Q q).natDegree < r + 1 := by
      rw [(source.Q_monic_on q hq).natDegree_eq]
      omega
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (source.germ.coreRoot q) (source.coreRoot_injective_on q hq) hQdegree
    have hlag' : ∑ i : Fin (r + 2),
        (source.Q q).eval (source.germ.coreRoot q i) /
          (scalarHopfDelta source.germ.coreRoot q).derivative.eval
            (source.germ.coreRoot q i) = 0 := by
      simpa [scalarHopfDelta, Lagrange.nodal] using hlag
    rw [hw₀]
    calc
      (∑ i : Fin (r + 2),
          scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i /
            (source.germ.coreRoot q i - a)) =
          ∑ i : Fin (r + 2),
            (source.Q q).eval (source.germ.coreRoot q i) /
              (scalarHopfDelta source.germ.coreRoot q).derivative.eval
                (source.germ.coreRoot q i) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [scalarHopfPhaseWeightP]
            field_simp [sub_ne_zero.mpr (hroot_ne i)]
      _ = 0 := hlag'
  have hshape (i : Fin (r + 2)) : HasDerivAt
      (fun s ↦
        weight (line s) i *
          ((twoRestartPhaseIncomingPolynomial (line s)).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line s)).eval
              (source.germ.coreRoot q i)) ^ 2)
      (z i * source.C0 ^ 2 +
        w₀ i * (2 * source.C0 *
          (B (scalarHopfCIndex hr) -
            (scalarHopfDelta source.germ.coreRoot q).eval a * u /
              (source.germ.coreRoot q i - a)))) 0 := by
    have hwi : HasDerivAt (fun s ↦ weight (line s) i) (z i) 0 := by
      have hi := (hasFDerivAt_pi'.1 hw.hasFDerivAt i).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.proj_apply] using hi
    have hpRaw := hasDerivAt_twoRestartPhaseProduct_of_phaseJet
      source hq hdetQ (source.germ.coreRoot q i) (hroot_ne i) hv
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval
        (source.germ.coreRoot q i) = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hp : HasDerivAt
        (fun s ↦
          (twoRestartPhaseIncomingPolynomial (line s)).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line s)).eval
              (source.germ.coreRoot q i))
        (B (scalarHopfCIndex hr) -
          (scalarHopfDelta source.germ.coreRoot q).eval a * u /
            (source.germ.coreRoot q i - a)) 0 := by
      have hderiv :
          (scalarHopfDelta source.germ.coreRoot q).eval
                (source.germ.coreRoot q i) *
                (scalarHopfHVariation source.restart_ge_two B).eval
                  (source.germ.coreRoot q i) +
              B (scalarHopfCIndex source.restart_ge_two) +
              u * ((scalarHopfDelta source.germ.coreRoot q).eval
                    (source.germ.coreRoot q i) -
                  (scalarHopfDelta source.germ.coreRoot q).eval a) /
                (source.germ.coreRoot q i - a) =
            B (scalarHopfCIndex hr) -
              (scalarHopfDelta source.germ.coreRoot q).eval a * u /
                (source.germ.coreRoot q i - a) := by
        rw [hdelta]
        ring
      have hp' := hpRaw.congr_deriv hderiv
      simpa only [line, c₀, hr] using hp'
    have hp₀ :
        (twoRestartPhaseIncomingPolynomial (line 0)).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line 0)).eval
              (source.germ.coreRoot q i) = source.C0 := by
      rw [hline₀]
      have hincoming := twoRestartPhaseCoefficientBase_incoming source hq a
      have hpartner : twoRestartPhaseCoefficientPartner source q c₀ =
          source.Q q := by
        rw [twoRestartPhaseCoefficientPartner, hincoming]
        exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
      rw [hincoming, hpartner]
      have ht :=
        (twoRestartScalarFactorAt source q hq).coreRoot_product_eq_C0
          source.restart_ge_two i
      rw [twoRestartScalarFactorAt_coreRoot source hq i] at ht
      simpa [twoRestartScalarFactorAt] using ht
    have ht := hwi.mul (hp.pow 2)
    have hfun :
        ((fun s ↦ weight (line s) i) *
          (fun s ↦
            (twoRestartPhaseIncomingPolynomial (line s)).eval
                (source.germ.coreRoot q i) *
              (twoRestartPhaseCoefficientPartner source q (line s)).eval
                (source.germ.coreRoot q i)) ^ 2) =
        (fun s ↦
          weight (line s) i *
            ((twoRestartPhaseIncomingPolynomial (line s)).eval
                (source.germ.coreRoot q i) *
              (twoRestartPhaseCoefficientPartner source q (line s)).eval
                (source.germ.coreRoot q i)) ^ 2) := by
      funext s
      rfl
    rw [hfun] at ht
    apply ht.congr_deriv
    have hpBase :
        (twoRestartPhaseIncomingPolynomial c₀).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q c₀).eval
              (source.germ.coreRoot q i) = source.C0 := by
      rw [← hline₀]
      exact hp₀
    have hpPow₀ :
        ((fun s ↦
          (twoRestartPhaseIncomingPolynomial (line s)).eval
                (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line s)).eval
                (source.germ.coreRoot q i)) ^ 2) 0 = source.C0 ^ 2 := by
      change
        ((twoRestartPhaseIncomingPolynomial (line 0)).eval
                (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line 0)).eval
                (source.germ.coreRoot q i)) ^ 2 = source.C0 ^ 2
      rw [hp₀]
    rw [hpPow₀, hline₀]
    rw [hpBase]
    dsimp only [w₀]
    ring
  have hsum := HasDerivAt.sum
    (u := (Finset.univ : Finset (Fin (r + 2)))) (fun i _ ↦ hshape i)
  have hsumFun :
      (∑ i : Fin (r + 2), fun s ↦
        weight (line s) i *
          ((twoRestartPhaseIncomingPolynomial (line s)).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line s)).eval
              (source.germ.coreRoot q i)) ^ 2) =
      (fun s ↦
        ∑ i : Fin (r + 2), weight (line s) i *
          ((twoRestartPhaseIncomingPolynomial (line s)).eval
              (source.germ.coreRoot q i) *
            (twoRestartPhaseCoefficientPartner source q (line s)).eval
              (source.germ.coreRoot q i)) ^ 2) := by
    funext s
    simp only [Finset.sum_apply]
  rw [hsumFun] at hsum
  apply hsum.congr_deriv
  have hsumW₀ : ∑ i : Fin (r + 2), w₀ i = 1 := by
    rw [hw₀]
    exact twoRestartPhasePWeight_sum source hq a
  have hsplit :
      (∑ i : Fin (r + 2),
          w₀ i * (2 * source.C0 *
            (B (scalarHopfCIndex hr) -
              (scalarHopfDelta source.germ.coreRoot q).eval a * u /
                (source.germ.coreRoot q i - a)))) =
        2 * source.C0 * B (scalarHopfCIndex hr) *
            (∑ i : Fin (r + 2), w₀ i) -
          2 * source.C0 *
            (scalarHopfDelta source.germ.coreRoot q).eval a * u *
            (∑ i : Fin (r + 2),
              w₀ i / (source.germ.coreRoot q i - a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hsumZ, zero_mul, zero_add]
  rw [hsplit, hsumW₀, hsumKernel]
  ring

set_option maxHeartbeats 8000000 in
/-- Complete core first jet of the normalized phase external multiplier.
The direction is ordered uniformly as `(u,deltaC,deltaH₀,…)`. -/
theorem hasDerivAt_twoRestartPhaseExternalMultiplier_of_phaseJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a u : ℝ} {B : Fin (r - 1) → ℝ} {g : Fin 2}
    (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hxa : source.germ.externalRoot q g ≠ a)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v =
        twoRestartFullCoreFactorDirection source.restart_ge_two u B) :
    HasDerivAt
      (fun s : ℝ ↦ twoRestartPhaseExternalMultiplier source q g
        (twoRestartPhaseCoefficientBase source q a + s • v))
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 q a g * u +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q g B) 0 := by
  let hr := source.restart_ge_two
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let target := twoRestartFullCoreFactorDirection hr u B
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let bcoeff := twoRestartPhasePartnerLowerCoefficients source q
  let x := source.germ.externalRoot q g
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let product : ℝ → ℝ := fun s ↦
    (generalMonicPolynomial r (line s).2).eval x *
      (generalMonicPolynomial r (bcoeff (line s))).eval x
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_analyticAt_base
        source hq a hdetQ
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa only [phi, c₀, target] using hv ▸ hphiLineRaw
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have hva : v.1 = 0 := by
    have ht := hinputRoot.unique houtputRoot
    simpa [target] using ht
  have hrootLine (s : ℝ) : (line s).1 = a := by
    simp [line, c₀, twoRestartPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff, c₀] using
      twoRestartPhasePartnerLowerCoefficients_analyticAt_base
        source hq a hdetQ
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s))
      ((fderiv ℝ bcoeff c₀) v) 0 := by
    change HasDerivAt (bcoeff ∘ line) _ 0
    exact hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hA₀ : generalMonicPolynomial r (line 0).2 = source.P q := by
    rw [hline₀]
    exact twoRestartPhaseCoefficientBase_incoming source hq a
  have hB₀ : generalMonicPolynomial r (bcoeff (line 0)) = source.Q q := by
    rw [hline₀]
    rw [← twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
    change twoRestartPhasePartnerPolynomial source q a
      (twoRestartPhaseIncomingPolynomial c₀) = source.Q q
    rw [show twoRestartPhaseIncomingPolynomial c₀ = source.P q by
      exact twoRestartPhaseCoefficientBase_incoming source hq a]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hphiBase : phi c₀ =
      twoRestartPhaseIntrinsicBase source q a := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hlocal :=
    eventually_twoRestartPhaseFactorCoordinateReconstruction_coordinateMap
      source hq a hdetQ
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      twoRestartPhaseFactorCoordinateReconstruction hr Delta
          (phi (line s)) =
        twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s))) := by
    have ht : Tendsto line (nhds 0) (nhds c₀) := by
      simpa only [hline₀] using hline.continuousAt.tendsto
    have hevent := ht.eventually hlocal
    filter_upwards [hevent] with s hs
    simpa [phi, hr, Delta, twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial,
      bcoeff] using hs
  let productJet : ℝ :=
    Delta.eval x * (scalarHopfHVariation hr B).eval x +
      B (scalarHopfCIndex hr) +
      u * (Delta.eval x - Delta.eval a) / (x - a)
  let recEval : TwoRestartPhaseFactorState r → ℝ := fun y ↦
    (twoRestartPhaseFactorCoordinateReconstruction hr Delta y).eval x
  have hrecTarget : HasDerivAt
      (fun s : ℝ ↦ recEval (phi c₀ + s • target))
      ((x - a) * productJet) 0 := by
    have hexplicit : (fun s : ℝ ↦ recEval (phi c₀ + s • target)) =
        fun s ↦ recEval (phi c₀) + s * ((x - a) * productJet) := by
      funext s
      have hH :=
        twoRestartPhaseFactorStateH_add_fullCoreFactorDirection
          hr (phi c₀) s u B
      have htargetFst : (s • target).1 = 0 := by
        simp [target]
      have htargetU : (s • target).2 ⟨0, by omega⟩ = s * u := by
        change s * target.2 ⟨0, by omega⟩ = s * u
        rw [show target.2 ⟨0, by omega⟩ = u by simp [target]]
      have htargetC : (s • target).2 ⟨1, by omega⟩ =
          s * B (scalarHopfCIndex hr) := by
        change s * target.2 ⟨1, by omega⟩ = _
        rw [show target.2 ⟨1, by omega⟩ =
          B (scalarHopfCIndex hr) by simp [target]]
      simp only [recEval,
        twoRestartPhaseFactorCoordinateReconstruction,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      rw [hH]
      simp only [eval_add, eval_mul, eval_C]
      rw [hphiBase]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [htargetFst, htargetU, htargetC]
      simp only [target, twoRestartPhaseIntrinsicBase,
        twoRestartFullCoreFactorDirection_fst,
        twoRestartFullCoreFactorDirection_U,
        twoRestartFullCoreFactorDirection_C]
      simp only [if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl]
      have hne : x - a ≠ 0 := sub_ne_zero.mpr (by simpa only [x] using hxa)
      dsimp only [productJet]
      field_simp [hne]
      ring
    rw [hexplicit]
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((x - a) * productJet)).const_add
        (recEval (phi c₀))
  have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
    (twoRestartPhaseFactorCoordinateReconstruction_eval_analyticAt
      hr Delta x (phi c₀)).differentiableAt
  have hrecActualRaw : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s))
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hphiLine (by rw [hline₀])
  have htargetLine : HasDerivAt
      (fun s : ℝ ↦ phi c₀ + s • target) target 0 := by
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add (phi c₀)
  have hrecTargetRaw : HasDerivAt
      (recEval ∘ fun s : ℝ ↦ phi c₀ + s • target)
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 htargetLine (by simp)
  have hrecActual : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s)) ((x - a) * productJet) 0 :=
    hrecActualRaw.congr_deriv (hrecTargetRaw.unique hrecTarget)
  have hfactorActual : HasDerivAt
      (fun s ↦
        (twoRestartPhaseFactorProduct (line s).1
          (generalMonicPolynomial r (line s).2)
          (generalMonicPolynomial r (bcoeff (line s)))).eval x)
      ((x - a) * productJet) 0 := by
    apply hrecActual.congr_of_eventuallyEq
    filter_upwards [hlocalLine] with s hs
    exact (congrArg (fun R : ℝ[X] ↦ R.eval x) hs).symm
  have hAi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
    hcoeffLine (t := x)
  have hBi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
    hbLine (t := x)
  let rawProductJet : ℝ :=
    (twoRestartLowerVariationPolynomial v.2).eval x *
        (source.Q q).eval x +
      (source.P q).eval x *
        (twoRestartLowerVariationPolynomial
          ((fderiv ℝ bcoeff c₀) v)).eval x
  have hproductRaw : HasDerivAt product rawProductJet 0 := by
    have ht := hAi.mul hBi
    rw [hA₀, hB₀] at ht
    have hfun :
        ((fun s ↦ (generalMonicPolynomial r (line s).2).eval x) *
          fun s ↦ (generalMonicPolynomial r (bcoeff (line s))).eval x) =
          product := by
      funext s
      rfl
    rw [hfun] at ht
    simpa only [rawProductJet] using ht
  have hfactorFormula : (fun s ↦
      (twoRestartPhaseFactorProduct (line s).1
        (generalMonicPolynomial r (line s).2)
        (generalMonicPolynomial r (bcoeff (line s)))).eval x) =
      fun s ↦ (x - a) * product s := by
    funext s
    simp [twoRestartPhaseFactorProduct, product, hrootLine,
      eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hfactorFormula] at hfactorActual
  have hscaledRaw := hproductRaw.const_mul (x - a)
  have hproductDeriv : rawProductJet = productJet := by
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (by simpa only [x] using hxa)
    exact mul_left_cancel₀ hne (hscaledRaw.unique hfactorActual)
  have hproduct : HasDerivAt product productJet 0 :=
    hproductRaw.congr_deriv hproductDeriv
  have hproduct₀ : product 0 = -source.C0 := by
    dsimp only [product]
    rw [hA₀, hB₀]
    exact source.external_sheet_on q hq g
  let factorCurve : ℝ → ℝ := fun s ↦
    (phi (line s)).2 ⟨1, by have hr4 := source.restart_ge_four; omega⟩
  have hfactorCurve : HasDerivAt factorCurve
      (B (scalarHopfCIndex hr)) 0 := by
    have hsnd := (hasFDerivAt_snd (p := phi (line 0))).comp_hasDerivAt
      0 hphiLine
    have hc := hasDerivAt_pi.1 hsnd
      ⟨1, by have hr4 := source.restart_ge_four; omega⟩
    simpa [factorCurve, target, hr] using hc
  have hfactor₀ : factorCurve 0 = source.C0 := by
    simp only [factorCurve, hline₀, hphiBase,
      twoRestartPhaseIntrinsicBase]
    simp
  have hratio := hproduct.div hfactorCurve (by
    rw [hfactor₀]
    exact ne_of_gt source.C0_pos)
  have hsq := hratio.pow 2
  have hmultiplier : HasDerivAt
      (fun s ↦ twoRestartPhaseExternalMultiplier source q g (line s))
      ((-2 / source.C0) *
        (productJet + B (scalarHopfCIndex hr))) 0 := by
    apply hsq.congr_deriv
    simp only [Pi.div_apply, hproduct₀, hfactor₀]
    field_simp [ne_of_gt source.C0_pos]
    ring
  apply hmultiplier.congr_deriv
  dsimp only [productJet, x, Delta, hr]
  unfold scalarHopfEll scalarHopfDApply
  have hne : source.germ.externalRoot q g - a ≠ 0 :=
    sub_ne_zero.mpr hxa
  field_simp [hne, ne_of_gt source.C0_pos]
  ring

set_option maxHeartbeats 10000000 in
/-- Complete core first jet of the normalized phase multiplier. The
total two-block normalizer has the same first jet as the square of the `C`
factor, so normalization introduces no additional weight-one term. -/
theorem hasDerivAt_twoRestartPhaseNormalizedExternalMultiplier_of_phaseJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a u : ℝ} {B : Fin (r - 1) → ℝ} {g : Fin 2}
    (hq : q ∈ source.parameterDomain)
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ a)
    (hxa : source.germ.externalRoot q g ≠ a)
    {v : TwoRestartPhaseCoefficientState r}
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a)) v =
        twoRestartFullCoreFactorDirection source.restart_ge_two u B) :
    HasDerivAt
      (fun s : ℝ ↦ twoRestartPhaseNormalizedExternalMultiplier
        source q g
          (twoRestartPhaseCoefficientBase source q a + s • v))
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 q a g * u +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q g B) 0 := by
  let hr := source.restart_ge_two
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let factorCurve : ℝ → ℝ := fun s ↦
    (phi (line s)).2
      ⟨1, by have hr4 := source.restart_ge_four; omega⟩
  let shapeSum : ℝ → ℝ := fun s ↦
    let c := line s
    let w := twoRestartPhaseCoefficientChartToWeight source q c
    let A := twoRestartPhaseIncomingPolynomial c
    let D := twoRestartPhaseCoefficientPartner source q c
    ∑ i : Fin (r + 2), w i *
      (A.eval (source.germ.coreRoot q i) *
        D.eval (source.germ.coreRoot q i)) ^ 2
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline₀ : line 0 = c₀ := by simp [line]
  have hphiLineRaw :=
    (twoRestartPhaseCoordinateMap_analyticAt_base
      source hq a hdetQ).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s))
      (twoRestartFullCoreFactorDirection hr u B) 0 := by
    simpa only [phi, c₀, hr] using hv ▸ hphiLineRaw
  have hfactorCurve : HasDerivAt factorCurve
      (B (scalarHopfCIndex hr)) 0 := by
    have hsnd := (hasFDerivAt_snd (p := phi (line 0))).comp_hasDerivAt
      0 hphiLine
    have hc := hasDerivAt_pi.1 hsnd
      ⟨1, by have hr4 := source.restart_ge_four; omega⟩
    simpa [factorCurve, hr] using hc
  have hphiBase : phi c₀ =
      twoRestartPhaseIntrinsicBase source q a := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hfactor₀ : factorCurve 0 = source.C0 := by
    simp only [factorCurve, hline₀, hphiBase,
      twoRestartPhaseIntrinsicBase]
    simp
  have hfactorSq : HasDerivAt (fun s ↦ factorCurve s ^ 2)
      (2 * source.C0 * B (scalarHopfCIndex hr)) 0 := by
    have ht := hfactorCurve.pow 2
    apply ht.congr_deriv
    rw [hfactor₀]
    ring
  have hden : HasDerivAt shapeSum
      (2 * source.C0 * B (scalarHopfCIndex hr)) 0 := by
    simpa only [shapeSum, line, c₀, hr] using
      hasDerivAt_twoRestartPhase_twoBlockShapeSum_of_phaseJet
        source hq hdetP hdetQ hroot_ne hv
  have hden₀ : shapeSum 0 = source.C0 ^ 2 := by
    have hbase := twoRestartPhaseNormalizedExternalMultiplier_base
      source hq hdetQ g
    have hproduct := source.external_sheet_on q hq g
    simp only [twoRestartPhaseNormalizedExternalMultiplier,
      shapeSum, line, zero_smul, add_zero, c₀] at hbase
    have hproductSq :
        ((twoRestartPhaseIncomingPolynomial c₀).eval
              (source.germ.externalRoot q g) *
            (twoRestartPhaseCoefficientPartner source q c₀).eval
              (source.germ.externalRoot q g)) ^ 2 = source.C0 ^ 2 := by
      have hA := twoRestartPhaseCoefficientBase_incoming source hq a
      have hD : twoRestartPhaseCoefficientPartner source q c₀ =
          source.Q q := by
        rw [twoRestartPhaseCoefficientPartner]
        rw [show twoRestartPhaseIncomingPolynomial c₀ = source.P q by
          simpa only [c₀] using hA]
        exact twoRestartPhasePartnerPolynomial_P_eq_Q
          source hq a hdetQ
      rw [show twoRestartPhaseIncomingPolynomial c₀ = source.P q by
        simpa only [c₀] using hA, hD, hproduct]
      ring
    have hC2 : source.C0 ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt source.C0_pos)
    rw [hproductSq] at hbase
    have hshapeDef : shapeSum 0 =
        ∑ i : Fin (r + 2),
          twoRestartPhaseCoefficientChartToWeight source q c₀ i *
            ((twoRestartPhaseIncomingPolynomial c₀).eval
                  (source.germ.coreRoot q i) *
              (twoRestartPhaseCoefficientPartner source q c₀).eval
                  (source.germ.coreRoot q i)) ^ 2 := by
      dsimp only [shapeSum]
      rw [hline₀]
    rw [← hshapeDef] at hbase
    have hshapeNe : shapeSum 0 ≠ 0 := by
      intro hs
      rw [hs] at hbase
      norm_num at hbase
    field_simp [hshapeNe] at hbase
    exact hbase.symm
  have hratio : HasDerivAt
      (fun s ↦ factorCurve s ^ 2 / shapeSum s) 0 0 := by
    have ht := hfactorSq.div hden (by
      rw [hden₀]
      exact pow_ne_zero 2 (ne_of_gt source.C0_pos))
    apply ht.congr_deriv
    rw [hfactor₀, hden₀]
    field_simp [ne_of_gt source.C0_pos]
    ring
  have hold :=
    hasDerivAt_twoRestartPhaseExternalMultiplier_of_phaseJet
      source hq hdetQ hxa hv
  have hold₀ : twoRestartPhaseExternalMultiplier source q g
      (line 0) = 1 := by
    rw [hline₀]
    exact twoRestartPhaseExternalMultiplier_base source hq hdetQ g
  have hmul := hold.mul hratio
  have heq :
      (fun s ↦ twoRestartPhaseExternalMultiplier source q g (line s) *
        (factorCurve s ^ 2 / shapeSum s)) =ᶠ[nhds 0]
      fun s ↦ twoRestartPhaseNormalizedExternalMultiplier
        source q g (line s) := by
    have hc : ContinuousAt factorCurve 0 := hfactorCurve.continuousAt
    have hC₀ : factorCurve 0 ≠ 0 := by
      rw [hfactor₀]
      exact ne_of_gt source.C0_pos
    filter_upwards [hc.eventually_ne hC₀] with s hC
    have hC' : (twoRestartPhaseCoordinateMap source q
        (c₀ + s • v)).2
          ⟨1, by have hr4 := source.restart_ge_four; omega⟩ ≠ 0 := by
      simpa only [factorCurve, phi, line] using hC
    simp only [twoRestartPhaseExternalMultiplier,
      twoRestartPhaseNormalizedExternalMultiplier,
      factorCurve, shapeSum, phi, line]
    simp only [twoRestartPhaseIncomingPolynomial]
    field_simp [hC']
  apply (hmul.congr_of_eventuallyEq heq.symm).congr_deriv
  rw [hold₀, hfactor₀, hden₀]
  field_simp [ne_of_gt source.C0_pos]
  ring

set_option maxHeartbeats 8000000 in
/-- On the regular zero-external coefficient face, the full-spectrum
analytic multiplier is exactly the normalized phase product-shape. -/
theorem twoRestartNormalizedTwoStepMultiplier_embedCoefficientWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r} (g : Fin 2)
    (h : TwoRestartPhaseTwoStepRegularData source q c) :
    twoRestartNormalizedTwoStepMultiplier r (source.spectrumAt q)
        (source.coreFaceWeight
          (twoRestartPhaseCoefficientChartToWeight source q c) ∘
            twoRestartWeightIndexEquiv r)
        (twoRestartCurrentExternalWeightIndex g) =
      twoRestartPhaseNormalizedExternalMultiplier source q g c := by
  let lam := source.germ.coreRoot q
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let A := twoRestartPhaseIncomingPolynomial c
  let B := twoRestartPhaseCoefficientPartner source q c
  let e := twoRestartWeightIndexEquiv r
  let W : Fin (r + 4) → ℝ := source.coreFaceWeight w ∘ e
  let ie : Fin (r + 4) := twoRestartCurrentExternalWeightIndex g
  have hAcore : A = canonicalMonicPolynomial r lam w := by
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      h.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A, lam,
        twoRestartPhaseIncomingPolynomial] using h.incoming_eval_ne)
      (by simpa only [w, lam, A,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientChartToWeight] using
          h.incoming_weight_det_ne)
  let c' := twoRestartPhaseSuccessorState source q c
  have hfirstMonic : generalMonicSquaredWeightMap r lam w =
      twoRestartPhaseCoefficientChartToWeight source q c' := by
    simpa only [lam, w, c'] using
      twoRestartPhase_monicSquaredWeightMap_eq_successorWeight
        h.parameter_mem h.incoming_eval_ne h.incoming_raw_sum_ne
          h.incoming_weight_det_ne h.partner_raw_det_ne h.factorC_ne
          h.partner_eval_ne h.successor_raw_sum_ne
  have hgeneralFirst : generalSquaredWeightMap r lam w =
      generalMonicSquaredWeightMap r lam w :=
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap r lam w
      (by rw [← hAcore]; simpa only [A,
        twoRestartPhaseIncomingPolynomial] using h.incoming_zero_ne)
  have hBcore : B = canonicalMonicPolynomial r lam
      (generalSquaredWeightMap r lam w) := by
    rw [hgeneralFirst, hfirstMonic]
    have hc'poly : generalMonicPolynomial r c'.2 = B := by
      simpa only [c', A, B, twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner] using
        twoRestartPhaseSuccessorState_polynomial source q c
    rw [← hc'poly]
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      h.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c'.2)
      (by rw [hc'poly]; simpa only [A, B,
        twoRestartPhaseCoefficientPartner,
        twoRestartPhaseIncomingPolynomial] using h.partner_eval_ne)
      (by simpa only [c', lam,
        twoRestartPhaseCoefficientChartToWeight] using
          h.successor_weight_det_ne)
  have hPembed : canonicalMonicPolynomial r (source.spectrumAt q) W = A := by
    change canonicalMonicPolynomial r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight w ∘ e) = A
    rw [canonicalMonicPolynomial_comp_equiv]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicPolynomial_appendZeroWeight]
    exact hAcore.symm
  have hfirstEmbed : generalSquaredWeightMap r (source.spectrumAt q) W =
      source.coreFaceWeight (generalSquaredWeightMap r lam w) ∘ e := by
    change generalSquaredWeightMap r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight w ∘ e) =
        source.coreFaceWeight (generalSquaredWeightMap r lam w) ∘ e
    rw [generalSquaredWeightMap_comp_equiv]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [generalSquaredWeightMap_appendZeroWeight]
  have hQembed : canonicalMonicPolynomial r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q) W) = B := by
    rw [hfirstEmbed]
    change canonicalMonicPolynomial r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight (generalSquaredWeightMap r lam w) ∘ e) = B
    rw [canonicalMonicPolynomial_comp_equiv]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicPolynomial_appendZeroWeight]
    exact hBcore.symm
  have hEA : canonicalMonicEnergy r (source.spectrumAt q) W ≠ 0 := by
    change canonicalMonicEnergy r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight w ∘ e) ≠ 0
    rw [canonicalMonicEnergy_comp_equiv_uniform]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicEnergy_appendZeroWeight_uniform]
    simpa only [lam, w] using h.incoming_energy_ne
  have hEB : canonicalMonicEnergy r (source.spectrumAt q)
      (generalSquaredWeightMap r (source.spectrumAt q) W) ≠ 0 := by
    rw [hfirstEmbed]
    change canonicalMonicEnergy r (source.uncastSpectrumAt q ∘ e)
      (source.coreFaceWeight (generalSquaredWeightMap r lam w) ∘ e) ≠ 0
    rw [canonicalMonicEnergy_comp_equiv_uniform]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    rw [canonicalMonicEnergy_appendZeroWeight_uniform]
    rw [hgeneralFirst, hfirstMonic]
    simpa only [c', lam] using h.successor_energy_ne
  have hshape :
      (∑ i : Fin (r + 4), W i *
        (A.eval (source.spectrumAt q i) *
          B.eval (source.spectrumAt q i)) ^ 2) =
      ∑ i : Fin (r + 2), w i *
        (A.eval (lam i) * B.eval (lam i)) ^ 2 := by
    change (∑ i : Fin (r + 4),
      (source.coreFaceWeight w ∘ e) i *
        (A.eval ((source.uncastSpectrumAt q ∘ e) i) *
          B.eval ((source.uncastSpectrumAt q ∘ e) i)) ^ 2) = _
    rw [show (∑ i : Fin (r + 4),
        (source.coreFaceWeight w ∘ e) i *
          (A.eval ((source.uncastSpectrumAt q ∘ e) i) *
            B.eval ((source.uncastSpectrumAt q ∘ e) i)) ^ 2) =
        ∑ k : Fin ((r + 2) + 2), source.coreFaceWeight w k *
          (A.eval (source.uncastSpectrumAt q k) *
            B.eval (source.uncastSpectrumAt q k)) ^ 2 by
      simpa only [Function.comp_apply] using e.sum_comp
        (fun k : Fin ((r + 2) + 2) ↦ source.coreFaceWeight w k *
          (A.eval (source.uncastSpectrumAt q k) *
            B.eval (source.uncastSpectrumAt q k)) ^ 2)]
    unfold SpectralElevatableHopfConfiguration.uncastSpectrumAt
      SpectralElevatableHopfConfiguration.coreFaceWeight
    simp [appendZeroWeight, Fin.sum_univ_add, lam]
  have hspectrum : source.spectrumAt q ie =
      source.germ.externalRoot q g := by
    simp [ie, twoRestartCurrentExternalWeightIndex,
      SpectralElevatableHopfConfiguration.spectrumAt,
      SpectralElevatableHopfConfiguration.uncastSpectrumAt,
      twoRestartWeightIndexEquiv]
  have hmul := twoRestartNormalizedTwoStepMultiplier_eq_productShape
    hPembed hQembed
      (by simpa only [A, twoRestartPhaseIncomingPolynomial] using
        h.incoming_zero_ne)
      (by simpa only [B, twoRestartPhaseCoefficientPartner,
        twoRestartPhaseIncomingPolynomial] using h.partner_zero_ne)
      hEA hEB (i := ie)
  rw [hmul, hspectrum, hshape]
  rfl

set_option maxHeartbeats 12000000 in
/-- Complete core differential of the physical external multiplier
at an arbitrary regular moving fixed-sheet point. -/
theorem fderiv_twoRestartCurrentPhysicalExternalMultiplier_fixedSheet_apply
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hcoprimeAt : IsCoprime (source.P q) (source.Q q))
    (hdetP :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ a)
    (hsource : ∀ᶠ c in nhds
      (twoRestartPhaseCoefficientBase source q a),
        (q, c) ∈
          (twoRestartPhaseCoordinateJointHomeomorph
            source hcoprime).source)
    (hregular : ∀ᶠ c in nhds
      (twoRestartPhaseCoefficientBase source q a),
        TwoRestartPhaseTwoStepRegularData source q c)
    (g : Fin 2)
    (hactual : DifferentiableAt ℝ
      (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q z g)
      (twoRestartCurrentFixedSheetState source q a))
    (hxa : source.germ.externalRoot q g ≠ a)
    (u : ℝ) (B : Fin (r - 1) → ℝ) :
    (fderiv ℝ
      (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q z g)
      (twoRestartCurrentFixedSheetState source q a))
        (scalarHopfStateJoin source.restart_ge_two 0 u B 0) =
      scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 q a g * u +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q g B := by
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let target := twoRestartFullCoreFactorDirection
    source.restart_ge_two u B
  let L := twoRestartPhaseCoordinateLinearEquiv
    source hq a hcoprimeAt hdetQ
  let v : TwoRestartPhaseCoefficientState r := L.symm target
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let phaseCurve : ℝ → TwoRestartPhaseFactorState r :=
    fun s ↦ phi (line s)
  let scalarCurve : ℝ → SourceState r := fun s ↦
    twoRestartCurrentRawPhaseToScalar source q (phaseCurve s) 0
  have hv : (fderiv ℝ phi c₀) v = target := by
    change (L : TwoRestartPhaseCoefficientState r →L[ℝ]
      TwoRestartPhaseFactorState r) (L.symm target) = target
    exact L.apply_symm_apply target
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline₀ : line 0 = c₀ := by simp [line]
  have hphaseRaw : HasDerivAt phaseCurve ((fderiv ℝ phi c₀) v) 0 := by
    change HasDerivAt (phi ∘ line) _ 0
    exact (twoRestartPhaseCoordinateMap_analyticAt_base
      source hq a hdetQ).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hline hline₀.symm
  have hphase : HasDerivAt phaseCurve target 0 :=
    hphaseRaw.congr_deriv hv
  have hphiBase : phi c₀ =
      twoRestartPhaseIntrinsicBase source q a := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hphase₀ : phaseCurve 0 = phi c₀ := by simp [phaseCurve, hline₀]
  have hscalarRaw :=
    hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
      source q hphase hphase₀
  have hscalar : HasDerivAt scalarCurve
      (scalarHopfStateJoin source.restart_ge_two 0 u B 0) 0 := by
    simpa only [scalarCurve, target,
      twoRestartCurrentRawPhaseDirectionToScalar_fullCore]
      using hscalarRaw
  have hscalar₀ : scalarCurve 0 =
      twoRestartCurrentFixedSheetState source q a := by
    rw [show scalarCurve 0 =
        twoRestartCurrentRawPhaseToScalar source q
          (twoRestartPhaseIntrinsicBase source q a) 0 by
      simp only [scalarCurve, phaseCurve, hline₀, hphiBase]]
    rw [← twoRestartCurrentScalarToRawPhase_fixedSheet source q a]
    simpa [twoRestartCurrentFixedSheetState] using
      twoRestartCurrentRawPhaseToScalar_scalarToRawPhase source q
        (twoRestartCurrentFixedSheetState source q a)
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      TwoRestartPhaseTwoStepRegularData source q (line s) := by
    have ht := hline.continuousAt.tendsto
    rw [hline₀] at ht
    exact ht.eventually hregular
  have esource : ∀ᶠ s in nhds (0 : ℝ),
      (q, line s) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source := by
    have ht := hline.continuousAt.tendsto
    rw [hline₀] at ht
    exact ht.eventually hsource
  have heq :
      (fun s ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q (scalarCurve s) g) =ᶠ[nhds 0]
      fun s ↦ twoRestartPhaseNormalizedExternalMultiplier
        source q g (line s) := by
    filter_upwards [eregular, esource] with s hs hc
    have hweight :=
      twoRestartCurrentIntrinsicChartToWeight_rawPhase_zeroExternal
        source hcoprime hc
    unfold twoRestartCurrentPhysicalExternalMultiplier
    rw [show twoRestartCurrentIntrinsicChartToWeight source hcoprime q
          (scalarCurve s) =
        source.coreFaceWeight
            (twoRestartPhaseCoefficientChartToWeight source q (line s)) ∘
          twoRestartWeightIndexEquiv r by
      simpa only [scalarCurve, phaseCurve, phi] using hweight]
    exact twoRestartNormalizedTwoStepMultiplier_embedCoefficientWeight
      g hs
  have hexplicit :=
    hasDerivAt_twoRestartPhaseNormalizedExternalMultiplier_of_phaseJet
      source hq hdetP hdetQ hroot_ne hxa hv
  have hactualExplicit : HasDerivAt
      (fun s ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q (scalarCurve s) g)
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 q a g * u +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q g B) 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hchain : HasDerivAt
      (fun s ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q (scalarCurve s) g)
      ((fderiv ℝ
        (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
          source hcoprime q z g)
        (twoRestartCurrentFixedSheetState source q a))
          (scalarHopfStateJoin source.restart_ge_two 0 u B 0)) 0 :=
    hactual.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscalar hscalar₀.symm
  exact hchain.unique hactualExplicit

set_option maxHeartbeats 12000000 in
/-- One joint collar simultaneously identifies the moving fixed-sheet value
and the complete core differential of both physical external
multipliers. This is the parameter-uniform form used by the
weighted logarithmic remainder. -/
theorem twoRestartCurrentPhysicalExternalMultiplier_fixedSheet_eventually_jet
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalExternalMultiplier
            configuration.source configuration.phase_coprime qa.1
            (twoRestartCurrentFixedSheetState
              configuration.source qa.1 qa.2) g = 1 ∧
        ∀ (u : ℝ) (B : Fin (r - 1) → ℝ),
          (fderiv ℝ
            (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
              configuration.source configuration.phase_coprime qa.1 z g)
            (twoRestartCurrentFixedSheetState
              configuration.source qa.1 qa.2))
              (scalarHopfStateJoin configuration.source.restart_ge_two
                0 u B 0) =
            scalarHopfEll configuration.source.germ.coreRoot
                configuration.source.germ.externalRoot
                configuration.source.C0 qa.1 qa.2 g * u +
              scalarHopfDApply configuration.source.restart_ge_two
                configuration.source.germ.coreRoot
                configuration.source.germ.externalRoot
                configuration.source.C0 qa.1 g B := by
  let source := configuration.source
  let hcoprime := configuration.phase_coprime
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let cbase : ℝ × ℝ → TwoRestartPhaseCoefficientState r :=
    fun qa ↦ twoRestartPhaseCoefficientBase source qa.1 qa.2
  let qcbase : ℝ × ℝ → TwoRestartParameterCoefficientState r :=
    fun qa ↦ (qa.1, cbase qa)
  let fixed : ℝ × ℝ → SourceState r := fun qa ↦
    twoRestartCurrentFixedSheetState source qa.1 qa.2
  let qfixed : ℝ × ℝ → ℝ × SourceState r := fun qa ↦
    (qa.1, fixed qa)
  have hcbase : AnalyticAt ℝ cbase p := by
    have ha : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.2) p := analyticAt_snd
    have hc : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ fun j : Fin r ↦
          (source.P qa.1).coeff (j : ℕ)) p := by
      apply AnalyticAt.pi
      intro j
      have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p :=
        analyticAt_fst
      change AnalyticAt ℝ
        ((fun q ↦ (source.P q).coeff (j : ℕ)) ∘ Prod.fst) p
      exact (source.P_coeff_analyticAt (j : ℕ)).comp
        (f := fun qa : ℝ × ℝ ↦ qa.1) hq
    simpa only [cbase, twoRestartPhaseCoefficientBase] using ha.prod hc
  have hqcbase : AnalyticAt ℝ qcbase p :=
    analyticAt_fst.prod hcbase
  have hqcbase_zero : qcbase p =
      (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter)) := by
    rfl
  have hqcbase_tendsto : Tendsto qcbase (nhds p)
      (nhds (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter))) := by
    simpa only [hqcbase_zero] using hqcbase.continuousAt.tendsto
  have hdetP₀ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 := by
    simpa only [twoRestartPhasePWeight,
      twoRestartPhaseCoefficientChartToWeight_base source
        source.parameter_mem (source.germ.recovery source.parameter)] using
      twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source
  have hdetQ₀ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 :=
    twoRestartPhasePartner_base_det_ne_zero source
  have eregular : ∀ᶠ qa in nhds p,
      TwoRestartPhaseTwoStepRegularData source qa.1 (cbase qa) := by
    have hjoint :=
      twoRestartPhaseTwoStepRegularData_eventually_joint_base source
        configuration.P_eval_zero_ne configuration.Q_eval_zero_ne
        hdetP₀ hdetQ₀
    simpa only [qcbase] using hqcbase_tendsto.eventually hjoint
  have esource : ∀ᶠ qa in nhds p,
      (qa.1, cbase qa) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source := by
    have hopen :=
      (twoRestartPhaseCoordinateJointHomeomorph source hcoprime
        ).open_source.mem_nhds
          (twoRestartPhaseCoordinateJointBase_mem_source
            source hcoprime)
    change ∀ᶠ qa in nhds p, qcbase qa ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source
    exact hqcbase_tendsto.eventually hopen
  have ecoprime : ∀ᶠ qa in nhds p,
      IsCoprime (source.P qa.1) (source.Q qa.1) := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.1) (nhds p)
        (nhds source.parameter) := by
      simpa only [p] using
        (continuousAt_fst : ContinuousAt (fun qa : ℝ × ℝ ↦ qa.1) p)
          |>.tendsto
    exact ht.eventually (source.eventually_coprime hcoprime)
  have edomain : ∀ᶠ qa in nhds p, qa.1 ∈ source.parameterDomain :=
    continuousAt_fst.tendsto.eventually source.parameterDomain_mem_nhds
  have hrootBase (i : Fin (r + 2)) :
      source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
    intro heq
    have hp := source.phaseP_pos i
    rw [scalarHopfPhaseWeightP, heq, sub_self, zero_mul, zero_div] at hp
    exact lt_irrefl 0 hp
  have eroot : ∀ᶠ qa in nhds p,
      ∀ i : Fin (r + 2), source.germ.coreRoot qa.1 i ≠ qa.2 := by
    rw [eventually_all]
    intro i
    have hfun : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i - qa.2) p := by
      have hr : AnalyticAt ℝ
          (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i) p := by
        have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p :=
          analyticAt_fst
        change AnalyticAt ℝ
          ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) p
        exact (source.coreRoot_analyticAt i).comp
          (f := fun qa : ℝ × ℝ ↦ qa.1) hq
      exact hr.sub analyticAt_snd
    have hne : source.germ.coreRoot p.1 i - p.2 ≠ 0 :=
      sub_ne_zero.mpr (hrootBase i)
    filter_upwards [hfun.continuousAt.eventually_ne hne] with qa hqa
    exact sub_ne_zero.mp hqa
  have eexternal : ∀ᶠ qa in nhds p,
      ∀ g : Fin 2, source.germ.externalRoot qa.1 g ≠ qa.2 := by
    rw [eventually_all]
    intro g
    have hfun : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ source.germ.externalRoot qa.1 g - qa.2) p := by
      have hx : AnalyticAt ℝ
          (fun qa : ℝ × ℝ ↦ source.germ.externalRoot qa.1 g) p := by
        have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p :=
          analyticAt_fst
        change AnalyticAt ℝ
          ((fun q ↦ source.germ.externalRoot q g) ∘ Prod.fst) p
        exact (source.externalRoot_analyticAt g).comp
          (f := fun qa : ℝ × ℝ ↦ qa.1) hq
      exact hx.sub analyticAt_snd
    have hne : source.germ.externalRoot p.1 g - p.2 ≠ 0 := by
      exact sub_ne_zero.mpr (by
        simpa only [p] using source.recovery_external_ne g)
    filter_upwards [hfun.continuousAt.eventually_ne hne] with qa hqa
    exact sub_ne_zero.mp hqa
  have hqfixed : AnalyticAt ℝ qfixed p := by
    let insert : ℝ × ℝ →
        ((ℝ × ℝ) × ((Fin r → ℝ) × (Fin 2 → ℝ))) :=
      fun qa ↦ (qa, 0)
    have hinsert : AnalyticAt ℝ insert p :=
      analyticAt_id.prod analyticAt_const
    have hstate :=
      twoRestartCurrentParametricPhysicalJointState_analyticAt
        configuration
    have heq :
        ((fun qaw ↦
          (qaw.1.1, twoRestartCurrentParametricPhysicalState
            source qaw.1 qaw.2)) ∘ insert) = qfixed := by
      funext qa
      simp [insert, qfixed, fixed,
        twoRestartCurrentParametricPhysicalState_zero]
    rw [← heq]
    exact hstate.comp_of_eq hinsert rfl
  have hqfixed_zero : qfixed p =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    apply Prod.ext
    · rfl
    · simp [qfixed, fixed, p, twoRestartCurrentFixedSheetState,
        ScalarHopfLeadingGerm.equilibrium]
  have hqfixed_tendsto : Tendsto qfixed (nhds p)
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) := by
    simpa only [hqfixed_zero] using hqfixed.continuousAt.tendsto
  have ediff : ∀ᶠ qa in nhds p, ∀ g : Fin 2,
      DifferentiableAt ℝ
        (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
          source hcoprime qa.1 z g) (fixed qa) := by
    rw [eventually_all]
    intro g
    have hjoint :=
      twoRestartCurrentPhysicalExternalMultiplier_joint_analyticAt
        configuration g
    have eanalytic := hqfixed_tendsto.eventually hjoint.eventually_analyticAt
    filter_upwards [eanalytic] with qa hqa
    let insert : SourceState r → ℝ × SourceState r :=
      fun z ↦ (qa.1, z)
    have hins : AnalyticAt ℝ insert (fixed qa) :=
      analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((fun qz ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime qz.1 qz.2 g) ∘ insert) (fixed qa)
    exact (hqa.comp_of_eq hins rfl).differentiableAt
  filter_upwards [eregular, esource, ecoprime, edomain, eroot,
    eexternal, ediff] with qa hregular hsource hcoprimeAt hq hroot hxa hdiff
  intro g
  have hdetP :
      (finiteMomentGram r (source.germ.coreRoot qa.1)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot qa.1 qa.2)).det
        ≠ 0 := by
    simpa only [cbase, twoRestartPhasePWeight,
      twoRestartPhaseCoefficientChartToWeight_base source hq qa.2] using
      hregular.incoming_weight_det_ne
  have hdetQ :
      (finiteMomentGram r (source.germ.coreRoot qa.1)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot qa.1 qa.2)).det
        ≠ 0 := by
    have ht := hregular.partner_raw_det_ne
    have hincoming : generalMonicPolynomial r (cbase qa).2 =
        source.P qa.1 := by
      simpa only [cbase, twoRestartPhaseIncomingPolynomial] using
        twoRestartPhaseCoefficientBase_incoming source hq qa.2
    rw [hincoming] at ht
    change (finiteMomentGram r (source.germ.coreRoot qa.1)
      (twoRestartPhasePartnerRawWeight source qa.1 qa.2
        (source.P qa.1))).det ≠ 0 at ht
    rw [twoRestartPhasePartnerRawWeight_P_eq_phaseQ
      source hq qa.2] at ht
    exact ht
  have hsourceFixed : ∀ᶠ c in nhds (cbase qa),
      (qa.1, c) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source := by
    exact (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph source hcoprime
        ).open_source.mem_nhds hsource)
  have hregularFixed : ∀ᶠ c in nhds (cbase qa),
      TwoRestartPhaseTwoStepRegularData source qa.1 c := by
    exact twoRestartPhaseTwoStepRegularData_eventually_of_regular
      hregular
  constructor
  · unfold twoRestartCurrentPhysicalExternalMultiplier
    rw [twoRestartCurrentIntrinsicChartToWeight_fixedSheet
      source hcoprime hq hdetQ hsource]
    rw [← twoRestartPhaseCoefficientChartToWeight_base
      source hq qa.2]
    have hembed :=
      twoRestartNormalizedTwoStepMultiplier_embedCoefficientWeight
        (source := source) (q := qa.1)
        (c := twoRestartPhaseCoefficientBase source qa.1 qa.2)
        g (by simpa only [cbase] using hregular)
    rw [hembed]
    exact twoRestartPhaseNormalizedExternalMultiplier_base
      source hq hdetQ g
  · intro u B
    exact fderiv_twoRestartCurrentPhysicalExternalMultiplier_fixedSheet_apply
      hcoprime hq hcoprimeAt hdetP hdetQ hroot hsourceFixed hregularFixed g
        (hdiff g) (hxa g) u B

end

end ProofProject
