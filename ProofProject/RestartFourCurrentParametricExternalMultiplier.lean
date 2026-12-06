module

public import ProofProject.RestartFourCurrentIntrinsicJointReturn
public import ProofProject.RestartFourCurrentExternalLogColumns
public import ProofProject.RestartFourCurrentIntrinsicTwoStepGerm

@[expose] public section


/-!
# The analytic two-block external multiplier

The squared-weight return is coordinate-divisible. We record the
quotient without dividing by the (possibly zero) input coordinate: it is the
two canonical monic factors, divided by the total unnormalised return shape.
This gives the analytic extension of the logarithmic external cocycle across
the zero-external face.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Position of an external mass in the seven-dimensional scalar chart. -/
def restartFourScalarExternalIndex (h : Fin 2) : Fin 7 :=
  ![5, 6] h

set_option maxHeartbeats 1200000

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The analytic coordinate factor in a normalized two-block degree-four
squared-weight return. -/
def degreeFourNormalizedTwoStepMultiplier
    (lam w : ι → ℝ) (i : ι) : ℝ :=
  let P := canonicalMonicPolynomial 4 lam w
  let raw := degreeFourUnnormalizedNextWeight lam w
  let Q := canonicalMonicPolynomial 4 lam raw
  (P.eval (lam i) * Q.eval (lam i)) ^ 2 /
    ∑ j, degreeFourUnnormalizedReturnShape lam w j

/-- Exact coordinate divisibility of the normalized two-block map. -/
theorem generalSquaredWeightMap_twice_coordinate_factor
    {lam w : ι → ℝ} (i : ι)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial 4 lam w).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy 4 lam w ≠ 0)
    (hdetRaw : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hdetFirst : (finiteMomentGram 4 lam
      (generalSquaredWeightMap 4 lam w)).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial 4 lam
      (generalSquaredWeightMap 4 lam w)).eval 0 ≠ 0) :
    generalSquaredWeightMap 4 lam
        (generalSquaredWeightMap 4 lam w) i =
      w i * degreeFourNormalizedTwoStepMultiplier lam w i := by
  have hreturn := congrFun
    (generalSquaredWeightMap_twice_eq_normalized_degreeFourReturnShape
      hdet hzero henergy hdetRaw hdetFirst hzeroFirst) i
  rw [hreturn]
  simp only [degreeFourNormalizedTwoStepMultiplier,
    degreeFourUnnormalizedReturnShape,
    degreeFourUnnormalizedNextWeight]
  ring

/-- Joint analyticity of the normalized two-block coordinate multiplier. -/
theorem degreeFourNormalizedTwoStepMultiplier_analyticAt_comp
    (lam w : E → ι → ℝ) (i : ι) {x : E}
    (hlam : ∀ j, AnalyticAt ℝ (fun y ↦ lam y j) x)
    (hw : ∀ j, AnalyticAt ℝ (fun y ↦ w y j) x)
    (hdet : (finiteMomentGram 4 (lam x) (w x)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (lam x)
      (degreeFourUnnormalizedNextWeight (lam x) (w x))).det ≠ 0)
    (hsum : (∑ j, degreeFourUnnormalizedReturnShape
      (lam x) (w x) j) ≠ 0) :
    AnalyticAt ℝ
      (fun y ↦ degreeFourNormalizedTwoStepMultiplier
        (lam y) (w y) i) x := by
  let raw : E → ι → ℝ := fun y ↦
    degreeFourUnnormalizedNextWeight (lam y) (w y)
  have hP (j : ι) : AnalyticAt ℝ
      (fun y ↦ (canonicalMonicPolynomial 4 (lam y) (w y)).eval
        (lam y j)) x :=
    analyticAt_canonicalMonicPolynomial_comp_eval
      4 lam w (fun y ↦ lam y j) hlam hw (hlam j) hdet
  have hraw (j : ι) : AnalyticAt ℝ (fun y ↦ raw y j) x := by
    change AnalyticAt ℝ
      (fun y ↦ w y j *
        (canonicalMonicPolynomial 4 (lam y) (w y)).eval (lam y j) ^ 2) x
    exact (hw j).mul ((hP j).pow 2)
  have hQ (j : ι) : AnalyticAt ℝ
      (fun y ↦ (canonicalMonicPolynomial 4 (lam y) (raw y)).eval
        (lam y j)) x :=
    analyticAt_canonicalMonicPolynomial_comp_eval
      4 lam raw (fun y ↦ lam y j) hlam hraw (hlam j) hdetRaw
  have hfactor (j : ι) : AnalyticAt ℝ
      (fun y ↦
        ((canonicalMonicPolynomial 4 (lam y) (w y)).eval (lam y j) *
          (canonicalMonicPolynomial 4 (lam y) (raw y)).eval (lam y j)) ^ 2) x :=
    ((hP j).mul (hQ j)).pow 2
  have hshape (j : ι) : AnalyticAt ℝ
      (fun y ↦ degreeFourUnnormalizedReturnShape
        (lam y) (w y) j) x := by
    change AnalyticAt ℝ
      (fun y ↦ w y j *
        ((canonicalMonicPolynomial 4 (lam y) (w y)).eval (lam y j) *
          (canonicalMonicPolynomial 4 (lam y) (raw y)).eval (lam y j)) ^ 2) x
    exact (hw j).mul (hfactor j)
  have hden : AnalyticAt ℝ
      (fun y ↦ ∑ j, degreeFourUnnormalizedReturnShape
        (lam y) (w y) j) x :=
    Finset.univ.analyticAt_fun_sum fun j _ ↦ hshape j
  change AnalyticAt ℝ
    (fun y ↦
      ((canonicalMonicPolynomial 4 (lam y) (w y)).eval (lam y i) *
        (canonicalMonicPolynomial 4 (lam y) (raw y)).eval (lam y i)) ^ 2 /
      ∑ j, degreeFourUnnormalizedReturnShape (lam y) (w y) j) x
  exact (hfactor i).div hden hsum

/-- The same normalized multiplier written in the intrinsic coefficient
chart on the zero-external face. -/
def restartFourPhaseNormalizedExternalMultiplier
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2)
    (c : RestartFourPhaseCoefficientState) : ℝ :=
  let w := restartFourPhaseCoefficientChartToWeight d q c
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let x := restartFourExternalRoot d q h
  (A.eval x * B.eval x) ^ 2 /
    ∑ i : Fin 6, w i *
      (A.eval (restartFourCoreRoot d q i) *
        B.eval (restartFourCoreRoot d q i)) ^ 2

/-- The total intrinsic two-block shape is the product of the incoming
coefficient normalizer and the phase factor coordinate. -/
theorem restartFourPhase_twoBlockShapeSum_eq_normalizer_mul_factorC
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hstep : RestartFourPhaseStepRegular d q c) :
    let w := restartFourPhaseCoefficientChartToWeight d q c
    let A := generalMonicPolynomial 4 c.2
    let B := restartFourPhaseCoefficientPartner d q c
    ∑ i : Fin 6, w i *
        (A.eval (restartFourCoreRoot d q i) *
          B.eval (restartFourCoreRoot d q i)) ^ 2 =
      restartFourPhaseCoefficientNormalizer d q c.1 A *
        restartFourPhaseFactorC d q c.1 A B := by
  dsimp only
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let C₀ := restartFourPhaseFactorC d q c.1 A B
  let a' := restartFourPhaseNextRecoveryRoot d q c.1 A B
  let R : ℝ[X] := (X - C a') * B
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := c.1) (A := A)
    (by simpa only [A] using hstep.incoming_eval_ne)
    (by simpa only [A, B, restartFourPhaseCoefficientPartner] using
      hstep.partner_raw_det_ne)
  have hid := restartFourPhaseFactor_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A) (B := B)
    hstep.core_injective hmom
    (by simpa only [C₀, A, B, restartFourPhaseCoefficientPartner] using
      hstep.factorC_ne)
  have hR : IsMonicOfDegree R 5 :=
    (isMonicOfDegree_X_sub_one a').mul
      (by simpa only [B, restartFourPhaseCoefficientPartner] using
        restartFourPhasePartnerPolynomial_isMonicOfDegree d q c.1 A)
  have hlag := sum_eval_div_nodal_derivative_eq_one
    (restartFourCoreRoot d q) hstep.core_injective hR.monic hR.natDegree_eq
  have hlag' : (∑ i : Fin 6,
      (restartFourCoreRoot d q i - a') *
          B.eval (restartFourCoreRoot d q i) /
        (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i)) = 1 := by
    simpa [R, restartFourDelta, Lagrange.nodal,
      eval_mul, eval_sub, eval_X, eval_C] using hlag
  calc
    (∑ i : Fin 6,
        restartFourPhaseCoefficientChartToWeight d q c i *
          (A.eval (restartFourCoreRoot d q i) *
            B.eval (restartFourCoreRoot d q i)) ^ 2) =
        ∑ i : Fin 6,
          restartFourPhaseCoefficientNormalizer d q c.1 A * C₀ *
            ((restartFourCoreRoot d q i - a') *
                B.eval (restartFourCoreRoot d q i) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      let xi := restartFourCoreRoot d q i
      let av := A.eval xi
      let bv := B.eval xi
      let dv := (restartFourDelta d q).derivative.eval xi
      have hav : av ≠ 0 := by
        simpa only [av, A, xi] using hstep.incoming_eval_ne i
      have hdv : dv ≠ 0 := by
        simpa only [dv, xi] using
          restartFourDelta_derivative_coreRoot_ne_zero hstep.core_injective i
      have heval := congrArg (fun P : ℝ[X] ↦ P.eval xi) hid
      have hdelta : (restartFourDelta d q).eval xi = 0 := by
        simpa only [xi] using restartFourDelta_eval_coreRoot d q i
      have hfactor : (xi - c.1) * av * bv = C₀ * (xi - a') := by
        simpa only [restartFourPhaseFactorProduct, eval_mul, eval_add,
          eval_sub, eval_X, eval_C, hdelta, zero_mul, zero_add,
          A, B, C₀, a', xi] using heval
      simp only [restartFourPhaseCoefficientChartToWeight,
        restartFourPhaseCoefficientWeight,
        restartFourPhaseCoefficientRawWeight]
      change (restartFourPhaseCoefficientNormalizer d q c.1 A *
          ((xi - c.1) / (av * dv))) * (av * bv) ^ 2 =
        restartFourPhaseCoefficientNormalizer d q c.1 A * C₀ *
          ((xi - a') * bv / dv)
      field_simp [hav, hdv]
      linear_combination
        (restartFourPhaseCoefficientNormalizer d q c.1 A * bv) * hfactor
    _ = restartFourPhaseCoefficientNormalizer d q c.1 A * C₀ *
        ∑ i : Fin 6,
          ((restartFourCoreRoot d q i - a') *
              B.eval (restartFourCoreRoot d q i) /
            (restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i)) := by
      rw [Finset.mul_sum]
    _ = restartFourPhaseCoefficientNormalizer d q c.1 A * C₀ := by
      rw [hlag', mul_one]

set_option maxHeartbeats 3000000 in
/-- On the open two-step locus, the boundary value of the full eight-node
analytic multiplier is the normalized intrinsic phase multiplier. -/
theorem degreeFourNormalizedTwoStepMultiplier_embedCoefficientWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState} (h : Fin 2)
    (hregular : RestartFourPhaseTwoStepRegularData d (q, c)) :
    degreeFourNormalizedTwoStepMultiplier
        (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight
          (restartFourPhaseCoefficientChartToWeight d q c))
        (restartFourSelectedExternalIndex h) =
      restartFourPhaseNormalizedExternalMultiplier d q h c := by
  let lam := restartFourCoreRoot d q
  let A := generalMonicPolynomial 4 c.2
  let w := restartFourPhaseCoefficientChartToWeight d q c
  let partnerRaw := restartFourPhasePartnerRawWeight d q c.1 A
  let nu := restartFourPhaseCoefficientNormalizer d q c.1 A
  let raw := degreeFourUnnormalizedNextWeight lam w
  let B := restartFourPhaseCoefficientPartner d q c
  have hnu : nu ≠ 0 := inv_ne_zero hregular.first.incoming_raw_sum_ne
  have hA : A = canonicalMonicPolynomial 4 lam w := by
    exact restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      hregular.first.core_injective
      (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
      (by simpa only [A, lam] using hregular.first.incoming_eval_ne)
      (by simpa only [w, A, lam,
          restartFourPhaseCoefficientChartToWeight] using
        hregular.first.incoming_weight_det_ne)
  have hrawEq : raw = fun i ↦ nu * partnerRaw i := by
    funext i
    simp only [raw, degreeFourUnnormalizedNextWeight]
    rw [← hA]
    simp only [w, nu, partnerRaw, A,
      restartFourPhaseCoefficientChartToWeight,
      restartFourPhaseCoefficientWeight,
      restartFourPhasePartnerRawWeight]
    ring
  have hdetRaw : (finiteMomentGram 4 lam raw).det ≠ 0 := by
    rw [hrawEq]
    exact restartFour_finiteMomentGram_const_mul_det_ne_zero hnu
      (by simpa only [partnerRaw, A, lam] using
        hregular.first.partner_raw_det_ne)
  have hB : B = canonicalMonicPolynomial 4 lam raw := by
    have hdetScaled :
        (finiteMomentGram 4 lam (fun i ↦ nu * partnerRaw i)).det ≠ 0 := by
      simpa only [← hrawEq] using hdetRaw
    change canonicalMonicPolynomial 4 lam partnerRaw =
      canonicalMonicPolynomial 4 lam raw
    rw [hrawEq, canonicalMonicPolynomial_commonScale hnu
      (by simpa only [partnerRaw, A, lam] using
        hregular.first.partner_raw_det_ne) hdetScaled]
  have hPembed : canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q) (restartFourEmbedCoreWeight w) = A := by
    rw [restartFour_canonicalMonicPolynomial_embedCoreWeight]
    exact hA.symm
  have hrawEmbed : degreeFourUnnormalizedNextWeight
      (restartFourSelectedSpectrum d q) (restartFourEmbedCoreWeight w) =
        restartFourEmbedCoreWeight raw := by
    exact (restartFour_degreeFourUnnormalizedNextWeight_embedCoreWeight
      d q w).symm
  have hQembed : canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
        (degreeFourUnnormalizedNextWeight
          (restartFourSelectedSpectrum d q) (restartFourEmbedCoreWeight w)) = B := by
    rw [hrawEmbed, restartFour_canonicalMonicPolynomial_embedCoreWeight]
    exact hB.symm
  unfold degreeFourNormalizedTwoStepMultiplier
  dsimp only
  unfold degreeFourUnnormalizedReturnShape
  rw [hPembed, hQembed]
  unfold restartFourPhaseNormalizedExternalMultiplier
  dsimp only
  fin_cases h <;>
    simp only [restartFourSelectedExternalIndex,
      restartFourSelectedSpectrum, restartFourExternalRoot,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals
    simp [restartFourEmbedCoreWeight, restartFourSelectedSpectrum,
      Fin.sum_univ_succ, A, B]

/-- The analytic external-coordinate multiplier of the actual current
scalar-chart return. -/
def restartFourCurrentPhysicalExternalMultiplier
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) (h : Fin 2) : ℝ :=
  degreeFourNormalizedTwoStepMultiplier
    (restartFourSelectedSpectrum d q)
    (restartFourCurrentIntrinsicScalarChartToWeight hd q z)
    (restartFourSelectedExternalIndex h)

/-- On the ordinary two-block regular locus, the selected output mass is
the selected input mass times the analytic multiplier above. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_external_factor
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState} (h : Fin 2)
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourCurrentIntrinsicScalarChartToWeight hd q z)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (restartFourCurrentIntrinsicScalarChartToWeight hd q z)).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy 4
      (restartFourSelectedSpectrum d q)
      (restartFourCurrentIntrinsicScalarChartToWeight hd q z) ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
        (restartFourCurrentIntrinsicScalarChartToWeight hd q z))).det ≠ 0)
    (hdetFirst : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourCurrentIntrinsicScalarChartToWeight hd q z))).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourCurrentIntrinsicScalarChartToWeight hd q z))).eval 0 ≠ 0) :
    restartFourCurrentCertifiedIntrinsicScalarReturn d hd q z
        (restartFourScalarExternalIndex h) =
      z (restartFourScalarExternalIndex h) *
        restartFourCurrentPhysicalExternalMultiplier d hd q z h := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourCurrentIntrinsicScalarChartToWeight hd q z
  have hm := generalSquaredWeightMap_twice_coordinate_factor
    (lam := lam) (w := w) (restartFourSelectedExternalIndex h)
    hdet hzero henergy hdetRaw hdetFirst hzeroFirst
  have hout (v : RestartFourWeight) :
      restartFourCurrentIntrinsicScalarWeightToChart d q v
          (restartFourScalarExternalIndex h) =
        v (restartFourSelectedExternalIndex h) := by
    fin_cases h <;> rfl
  have hin : w (restartFourSelectedExternalIndex h) =
      z (restartFourScalarExternalIndex h) := by
    fin_cases h <;> rfl
  change restartFourCurrentIntrinsicScalarWeightToChart d q
      (generalSquaredWeightMap 4 lam
        (generalSquaredWeightMap 4 lam w))
        (restartFourScalarExternalIndex h) = _
  rw [hout, hm, hin]
  rfl

/-- The actual multiplier is jointly analytic at the certified fixed-sheet
point, including the zero-external boundary. -/
theorem restartFourCurrentPhysicalExternalMultiplier_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentPhysicalExternalMultiplier
          d hd qz.1 qz.2 h)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let z₀ := restartFourLeadingEquilibrium d q₀
  let wP := restartFourEmbeddedWeightP d q₀ a₀
  let p : ℝ × RestartFourState := (q₀, z₀)
  let lam : (ℝ × RestartFourState) → RestartFourWeight := fun qz ↦
    restartFourSelectedSpectrum d qz.1
  let w : (ℝ × RestartFourState) → RestartFourWeight := fun qz ↦
    restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2
  have hq₀ : q₀ ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q₀ hq₀
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q₀) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hfactor : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀ := hdata.2.2.1
  have hdetP : (finiteMomentGram 4
      (restartFourSelectedSpectrum d q₀) wP).det ≠ 0 := by
    simpa only [wP] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate
        hd hq₀
  have hdetQ : (finiteMomentGram 4
      (restartFourSelectedSpectrum d q₀)
      (restartFourEmbeddedWeightQ d q₀ a₀)).det ≠ 0 :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq₀
  have hdetRaw : (finiteMomentGram 4
      (restartFourSelectedSpectrum d q₀)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q₀) wP)).det ≠ 0 := by
    simpa only [wP] using
      restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
        hd hq₀
  have hchartBase : w p = wP := by
    simpa only [w, p, q₀, a₀, z₀, wP] using
      restartFourCurrentIntrinsicScalarChartToWeight_base hd
  have hlam (i : Fin 8) : AnalyticAt ℝ (fun y ↦ lam y i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
        fun qz : ℝ × RestartFourState ↦ qz.1) p
    exact (restartFourSelectedSpectrum_analyticAt_of_certificate hd i).comp
      (f := fun qz : ℝ × RestartFourState ↦ qz.1) analyticAt_fst
  have hw (i : Fin 8) : AnalyticAt ℝ (fun y ↦ w y i) p := by
    let proj : RestartFourWeight →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ w) p
    exact (proj.analyticAt _).comp (by
      simpa only [w, p, q₀, z₀] using
        restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd)
  have hsum : (∑ i, degreeFourUnnormalizedReturnShape
      (lam p) (w p) i) ≠ 0 := by
    have hs := restartFourExternalReturnedShape_sum_zero_of_regular
      (g := (0 : Fin 2)) hfactor hcore hdetP hdetQ hdetRaw
    have hs' : (∑ i, degreeFourUnnormalizedReturnShape
        (restartFourSelectedSpectrum d q₀) wP i) = restartFourC ^ 2 := by
      simpa only [restartFourExternalReturnedShape, zero_mul, add_zero] using hs
    rw [show lam p = restartFourSelectedSpectrum d q₀ by rfl,
      hchartBase, hs']
    norm_num [restartFourC]
  change AnalyticAt ℝ
    (fun qz ↦ degreeFourNormalizedTwoStepMultiplier
      (lam qz) (w qz) (restartFourSelectedExternalIndex h)) p
  exact degreeFourNormalizedTwoStepMultiplier_analyticAt_comp
    lam w (restartFourSelectedExternalIndex h) hlam hw
    (by simpa only [hchartBase] using hdetP)
    (by simpa only [hchartBase] using hdetRaw) hsum

end

end ProofProject
