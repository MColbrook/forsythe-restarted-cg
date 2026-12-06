module

public import ProofProject.LocalRealHopfEigenpairBranch
public import ProofProject.RestartFourHopfKernelSpan

@[expose] public section


/-!
# A local normalized real Hopf eigenpair branch at restart four

This module discharges the algebraic hypotheses of the square bordered
eigenpair implicit-function theorem at the certified restart-four Hopf
matrix.  the visible base pair is extracted
from the specified spectral certificate, while polynomial coprimality proves
semisimplicity of the real pair operator.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- Product-Euclidean dot product against the scale direction `(u,v)`. -/
def restartFourHopfPairScaleGauge
    (u v : RestartFourState) :
    (RestartFourState × RestartFourState) →L[ℝ] ℝ :=
  (finitePiDotSL u).comp
      (ContinuousLinearMap.fst ℝ RestartFourState RestartFourState) +
    (finitePiDotSL v).comp
      (ContinuousLinearMap.snd ℝ RestartFourState RestartFourState)

/-- Product-Euclidean dot product against the phase direction `(-v,u)`. -/
def restartFourHopfPairPhaseGauge
    (u v : RestartFourState) :
    (RestartFourState × RestartFourState) →L[ℝ] ℝ :=
  (finitePiDotSL (-v)).comp
      (ContinuousLinearMap.fst ℝ RestartFourState RestartFourState) +
    (finitePiDotSL u).comp
      (ContinuousLinearMap.snd ℝ RestartFourState RestartFourState)

@[simp]
theorem restartFourHopfPairScaleGauge_apply
    (u v : RestartFourState) (x : RestartFourState × RestartFourState) :
    restartFourHopfPairScaleGauge u v x =
      u ⬝ᵥ x.1 + v ⬝ᵥ x.2 := by
  simp [restartFourHopfPairScaleGauge]

@[simp]
theorem restartFourHopfPairPhaseGauge_apply
    (u v : RestartFourState) (x : RestartFourState × RestartFourState) :
    restartFourHopfPairPhaseGauge u v x =
      (-v) ⬝ᵥ x.1 + u ⬝ᵥ x.2 := by
  simp [restartFourHopfPairPhaseGauge]

/-- The two product-dot gauges separate the scale/phase plane. -/
theorem restartFourHopfPairDotGauges_separate_span
    (u v : RestartFourState) :
    ∀ x : RestartFourState × RestartFourState,
      x ∈ Submodule.span ℝ
        ({realHopfScaleDirection u v,
          realHopfPhaseDirection u v} :
          Set (RestartFourState × RestartFourState)) →
      restartFourHopfPairScaleGauge u v x = 0 →
      restartFourHopfPairPhaseGauge u v x = 0 →
      x = 0 := by
  intro x hx hscale hphase
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
  change u ⬝ᵥ x.1 + v ⬝ᵥ x.2 = 0 at hscale
  change (-v) ⬝ᵥ x.1 + u ⬝ᵥ x.2 = 0 at hphase
  have hnorm : x.1 ⬝ᵥ x.1 + x.2 ⬝ᵥ x.2 = 0 := by
    have hab₁ := congrArg Prod.fst hab
    have hab₂ := congrArg Prod.snd hab
    simp only [realHopfScaleDirection, realHopfPhaseDirection,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hab₁ hab₂
    nth_rewrite 1 [← hab₁]
    nth_rewrite 1 [← hab₂]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc
      a * (u ⬝ᵥ x.1) + b * ((-v) ⬝ᵥ x.1) +
          (a * (v ⬝ᵥ x.2) + b * (u ⬝ᵥ x.2)) =
          a * (u ⬝ᵥ x.1 + v ⬝ᵥ x.2) +
            b * ((-v) ⬝ᵥ x.1 + u ⬝ᵥ x.2) := by ring
      _ = 0 := by rw [hscale, hphase, mul_zero, mul_zero, add_zero]
  have hfirstNonneg : 0 ≤ x.1 ⬝ᵥ x.1 := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x.1 i))
  have hsecondNonneg : 0 ≤ x.2 ⬝ᵥ x.2 := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x.2 i))
  have hfirstZero : x.1 ⬝ᵥ x.1 = 0 := by linarith
  have hsecondZero : x.2 ⬝ᵥ x.2 = 0 := by linarith
  exact Prod.ext (dotProduct_self_eq_zero.mp hfirstZero)
    (dotProduct_self_eq_zero.mp hsecondZero)

/-- The kernel of the real pair operator at the certified pure Hopf root
is exactly the scale/phase plane of any certified nonzero real Hopf pair. -/
theorem restartFourRealHopfPairOperator_ker_eq_span
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (u v : RestartFourState)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d d.qStar).mulVec u =
      (-d.omegaStar) • v)
    (hv : (restartFourScalarJacobian d d.qStar).mulVec v =
      d.omegaStar • u) :
    LinearMap.ker
        (realHopfPairOperator
          ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
          0 d.omegaStar).toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u v,
          realHopfPhaseDirection u v} :
          Set (RestartFourState × RestartFourState)) := by
  let A : RestartFourState →L[ℝ] RestartFourState :=
    ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
  let B := realHopfPairOperator A 0 d.omegaStar
  have homega : d.omegaStar ≠ 0 := ne_of_gt (restartFourOmegaStar_pos hd)
  have huA : A u = (-d.omegaStar) • v := by
    simpa only [A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hu
  have hvA : A v = d.omegaStar • u := by
    simpa only [A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hv
  have hlin : LinearIndependent ℝ ![u, v] := by
    exact realHopfPair_linearIndependent
      (A := (restartFourScalarJacobian d d.qStar).toLin')
      homega u v hnonzero
      (by simpa only [Matrix.toLin'_apply] using hu)
      (by simpa only [Matrix.toLin'_apply] using hv)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  change LinearMap.ker B.toLinearMap = _
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    change A z.1 - 0 • z.1 + d.omegaStar • z.2 = 0 at hz₁
    change A z.2 - d.omegaStar • z.1 - 0 • z.2 = 0 at hz₂
    simp only [zero_smul, sub_zero] at hz₁ hz₂
    have hAz₁ : A z.1 = (-d.omegaStar) • z.2 := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz₁
    have hAz₂ : A z.2 = d.omegaStar • z.1 := sub_eq_zero.mp hz₂
    have hzHopf := realHopfPair_mem_restartFourHopfKernel z.1 z.2
      (by simpa only [A, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply] using hAz₁)
      (by simpa only [A, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply] using hAz₂)
    have hkernelSpan :=
      restartFourHopfKernel_eq_span_of_realHopfPair hd u v hnonzero hu hv
    rw [hkernelSpan] at hzHopf
    obtain ⟨a, b, hab₁⟩ := Submodule.mem_span_pair.mp hzHopf.1
    obtain ⟨c, e, hab₂⟩ := Submodule.mem_span_pair.mp hzHopf.2
    have hcombo :
        (d.omegaStar * (b + c)) • u +
          (d.omegaStar * (-a + e)) • v = 0 := by
      calc
        _ = A z.1 + d.omegaStar • z.2 := by
          rw [← hab₁, ← hab₂, map_add, map_smul, map_smul,
            huA, hvA]
          module
        _ = 0 := hz₁
    obtain ⟨hbcScaled, haeScaled⟩ := hseparate _ _ hcombo
    have hbc : b + c = 0 :=
      (mul_eq_zero.mp hbcScaled).resolve_left homega
    have hae : -a + e = 0 :=
      (mul_eq_zero.mp haeScaled).resolve_left homega
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, -b, ?_⟩
    apply Prod.ext
    · change a • u + (-b) • (-v) = z.1
      rw [← hab₁]
      module
    · change a • v + (-b) • u = z.2
      rw [← hab₂]
      have hc : c = -b := by linarith
      have he : e = a := by linarith
      rw [hc, he]
      module
  · intro hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    have hscale : B (realHopfScaleDirection u v) = 0 := by
      apply Prod.ext
      · change A u - 0 • u + d.omegaStar • v = 0
        rw [huA]
        module
      · change A v - d.omegaStar • u - 0 • v = 0
        rw [hvA]
        module
    have hphase : B (realHopfPhaseDirection u v) = 0 := by
      apply Prod.ext
      · change A (-v) - 0 • (-v) + d.omegaStar • u = 0
        rw [map_neg, hvA]
        module
      · change A u - d.omegaStar • (-v) - 0 • u = 0
        rw [huA]
        module
    have hscaleLin : B.toLinearMap (realHopfScaleDirection u v) = 0 := hscale
    have hphaseLin : B.toLinearMap (realHopfPhaseDirection u v) = 0 := hphase
    rw [map_add, map_smul, map_smul, hscaleLin, hphaseLin]
    simp

/-- The certified characteristic polynomial, regrouped into the pure Hopf
factor and its coprime complement. -/
theorem restartFourScalarJacobian_charpoly_eq_hopf_mul_nonHopf
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (restartFourScalarJacobian d d.qStar).toLin'.charpoly =
      restartFourHopfFactor d.omegaStar *
        restartFourNonHopfFactor d.omegaStar := by
  rw [Matrix.charpoly_toLin', restartFourScalarJacobian_charpoly_at_hopf hd]
  unfold restartFourHopfFactor restartFourNonHopfFactor
  unfold restartFourMinusOneFactor restartFourOneFactor restartFourTwoFactor
  unfold restartFourShiftedHopfFactor
  ring

/-- The real pair operator at the certified simple Hopf root is semisimple:
its range is disjoint from its kernel. -/
theorem restartFourRealHopfPairOperator_range_disjoint_ker
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Disjoint
      (LinearMap.range
        (realHopfPairOperator
          ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
          0 d.omegaStar).toLinearMap)
      (LinearMap.ker
        (realHopfPairOperator
          ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
          0 d.omegaStar).toLinearMap) := by
  let A : Module.End ℝ RestartFourState :=
    (restartFourScalarJacobian d d.qStar).toLin'
  let AC : RestartFourState →L[ℝ] RestartFourState :=
    LinearMap.toContinuousLinearMap A
  let B := realHopfPairOperator AC 0 d.omegaStar
  let P := restartFourHopfFactor d.omegaStar
  let Q := restartFourNonHopfFactor d.omegaStar
  have homega : d.omegaStar ≠ 0 := ne_of_gt (restartFourOmegaStar_pos hd)
  have hcoprime : IsCoprime P Q := by
    exact restartFourHopfFactor_coprime_nonHopfFactor
      d.omegaStar homega
  have hchar : A.charpoly = P * Q := by
    simpa only [A, P, Q] using
      restartFourScalarJacobian_charpoly_eq_hopf_mul_nonHopf hd
  rw [Submodule.disjoint_def]
  intro z hzRange hzKer
  obtain ⟨w, hw⟩ := hzRange
  change B w = z at hw
  change B z = 0 at hzKer
  have hw₁ := congrArg Prod.fst hw
  have hw₂ := congrArg Prod.snd hw
  have hz₁ := congrArg Prod.fst hzKer
  have hz₂ := congrArg Prod.snd hzKer
  change AC w.1 - 0 • w.1 + d.omegaStar • w.2 = z.1 at hw₁
  change AC w.2 - d.omegaStar • w.1 - 0 • w.2 = z.2 at hw₂
  change AC z.1 - 0 • z.1 + d.omegaStar • z.2 = 0 at hz₁
  change AC z.2 - d.omegaStar • z.1 - 0 • z.2 = 0 at hz₂
  simp only [zero_smul, sub_zero] at hw₁ hw₂ hz₁ hz₂
  have hw₁A : A w.1 + d.omegaStar • w.2 = z.1 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₁
  have hw₂A : A w.2 - d.omegaStar • w.1 = z.2 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₂
  have hz₁A : A z.1 + d.omegaStar • z.2 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₁
  have hz₂A : A z.2 - d.omegaStar • z.1 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₂
  have hAz₁ : A z.1 = (-d.omegaStar) • z.2 := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hz₁
  have hAz₂ : A z.2 = d.omegaStar • z.1 := sub_eq_zero.mp hz₂
  obtain ⟨hPz₁, hPz₂⟩ := realHopfPair_mem_restartFourHopfKernel z.1 z.2
    (by simpa only [A, Matrix.toLin'_apply] using hAz₁)
    (by simpa only [A, Matrix.toLin'_apply] using hAz₂)
  change aeval A P z.1 = 0 at hPz₁
  change aeval A P z.2 = 0 at hPz₂
  let pP : RestartFourState := aeval A P w.1
  let qP : RestartFourState := aeval A P w.2
  have hcomm (x : RestartFourState) :
      A (aeval A P x) = aeval A P (A x) := by
    dsimp only [P, restartFourHopfFactor]
    rw [aeval_hopfQuadratic_apply, aeval_hopfQuadratic_apply,
      map_add, map_smul]
  have hpPair₁ : A pP + d.omegaStar • qP = 0 := by
    change A (aeval A P w.1) + d.omegaStar • aeval A P w.2 = 0
    rw [hcomm, ← map_smul, ← map_add, hw₁A, hPz₁]
  have hpPair₂ : A qP - d.omegaStar • pP = 0 := by
    change A (aeval A P w.2) - d.omegaStar • aeval A P w.1 = 0
    rw [hcomm, ← map_smul, ← map_sub, hw₂A, hPz₂]
  have hpA : A pP = (-d.omegaStar) • qP := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hpPair₁
  have hqA : A qP = d.omegaStar • pP := sub_eq_zero.mp hpPair₂
  obtain ⟨hPpP, _hPqP⟩ := realHopfPair_mem_restartFourHopfKernel pP qP
    (by simpa only [A, Matrix.toLin'_apply] using hpA)
    (by simpa only [A, Matrix.toLin'_apply] using hqA)
  change aeval A P pP = 0 at hPpP
  have hcharKill : aeval A (P * Q) w.1 = 0 := by
    rw [← hchar, LinearMap.aeval_self_charpoly]
    rfl
  have hQpP : aeval A Q pP = 0 := by
    change aeval A Q (aeval A P w.1) = 0
    calc
      _ = aeval A (Q * P) w.1 := by simp
      _ = aeval A (P * Q) w.1 := by rw [mul_comm]
      _ = 0 := hcharKill
  have hpPZero : pP = 0 :=
    eq_zero_of_coprime_aeval_eq_zero A hcoprime hPpP hQpP
  have hPw₁ : A (A w.1) + d.omegaStar ^ 2 • w.1 = 0 := by
    have hpPZero' : aeval A P w.1 = 0 := by
      simpa only [pP] using hpPZero
    simpa only [P, restartFourHopfFactor, aeval_hopfQuadratic_apply] using hpPZero'
  have htwiceOmegaZ₂ : (2 * d.omegaStar) • z.2 = 0 := by
    calc
      (2 * d.omegaStar) • z.2 =
          (A z.1 + d.omegaStar • z.2) -
            (A (A w.1) + d.omegaStar ^ 2 • w.1) := by
        rw [← hw₁A, ← hw₂A]
        change (2 * d.omegaStar) •
            (A w.2 - d.omegaStar • w.1) =
          (A (A w.1 + d.omegaStar • w.2) +
              d.omegaStar • (A w.2 - d.omegaStar • w.1)) -
            (A (A w.1) + d.omegaStar ^ 2 • w.1)
        rw [map_add, map_smul]
        module
      _ = 0 := by rw [hz₁A, hPw₁, sub_zero]
  have htwoOmega : 2 * d.omegaStar ≠ 0 := mul_ne_zero (by norm_num) homega
  have hz₂Zero : z.2 = 0 :=
    (smul_eq_zero.mp htwiceOmegaZ₂).resolve_left htwoOmega
  have hz₁Scaled : d.omegaStar • z.1 = 0 := by
    rw [hz₂Zero, map_zero, zero_sub] at hz₂A
    exact neg_eq_zero.mp hz₂A
  have hz₁Zero : z.1 = 0 :=
    (smul_eq_zero.mp hz₁Scaled).resolve_left homega
  exact Prod.ext hz₁Zero hz₂Zero

/-- A supplied certified nonzero real Hopf pair gives a normalized local
`C¹` eigendata branch for every `C¹` operator family through the certified
restart-four scalar Jacobian. -/
theorem restartFour_exists_contDiff_realHopfEigenpair_branch_of_pair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (A : ℝ → (RestartFourState →L[ℝ] RestartFourState))
    (hA : ContDiffAt ℝ 1 A 0)
    (hA₀ : A 0 =
      ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap)
    (u₀ v₀ : RestartFourState)
    (hnonzero : u₀ ≠ 0 ∨ v₀ ≠ 0)
    (hu₀ : (restartFourScalarJacobian d d.qStar).mulVec u₀ =
      (-d.omegaStar) • v₀)
    (hv₀ : (restartFourScalarJacobian d d.qStar).mulVec v₀ =
      d.omegaStar • u₀) :
    ∃ sigma omega : ℝ → ℝ,
      ∃ u v : ℝ → RestartFourState,
      sigma 0 = 0 ∧ omega 0 = d.omegaStar ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧
      ContDiffAt ℝ 1 sigma 0 ∧ ContDiffAt ℝ 1 omega 0 ∧
      ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ q in nhds 0,
        (u q ≠ 0 ∨ v q ≠ 0) ∧
        A q (u q) = sigma q • u q - omega q • v q ∧
        A q (v q) = omega q • u q + sigma q • v q ∧
        restartFourHopfPairScaleGauge u₀ v₀
            ((u q, v q) - (u₀, v₀)) = 0 ∧
        restartFourHopfPairPhaseGauge u₀ v₀
            ((u q, v q) - (u₀, v₀)) = 0 := by
  let A₀ : RestartFourState →L[ℝ] RestartFourState :=
    ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap
  let B := realHopfPairOperator A₀ 0 d.omegaStar
  let kScale := realHopfScaleDirection u₀ v₀
  let kPhase := realHopfPhaseDirection u₀ v₀
  let ψ₁ := restartFourHopfPairScaleGauge u₀ v₀
  let ψ₂ := restartFourHopfPairPhaseGauge u₀ v₀
  have homega : d.omegaStar ≠ 0 := ne_of_gt (restartFourOmegaStar_pos hd)
  have huA₀ : A₀ u₀ = (-d.omegaStar) • v₀ := by
    simpa only [A₀, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hu₀
  have hvA₀ : A₀ v₀ = d.omegaStar • u₀ := by
    simpa only [A₀, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hv₀
  have huBase : A 0 u₀ = (0 : ℝ) • u₀ - d.omegaStar • v₀ := by
    rw [hA₀]
    simpa only [zero_smul, zero_sub, neg_smul] using huA₀
  have hvBase : A 0 v₀ = d.omegaStar • u₀ + (0 : ℝ) • v₀ := by
    rw [hA₀, hvA₀, zero_smul, add_zero]
  have hker₀ : LinearMap.ker B.toLinearMap =
      Submodule.span ℝ ({kScale, kPhase} :
        Set (RestartFourState × RestartFourState)) := by
    simpa only [B, A₀, kScale, kPhase] using
      restartFourRealHopfPairOperator_ker_eq_span
        hd u₀ v₀ hnonzero hu₀ hv₀
  have hrangeKer : Disjoint (LinearMap.range B.toLinearMap)
      (LinearMap.ker B.toLinearMap) := by
    simpa only [B, A₀] using
      restartFourRealHopfPairOperator_range_disjoint_ker hd
  have hrangeSpan : Disjoint (LinearMap.range B.toLinearMap)
      (Submodule.span ℝ ({kScale, kPhase} :
        Set (RestartFourState × RestartFourState))) := by
    rw [← hker₀]
    exact hrangeKer
  have hlin : LinearIndependent ℝ ![u₀, v₀] := by
    exact realHopfPair_linearIndependent
      (A := (restartFourScalarJacobian d d.qStar).toLin')
      homega u₀ v₀ hnonzero
      (by simpa only [Matrix.toLin'_apply] using hu₀)
      (by simpa only [Matrix.toLin'_apply] using hv₀)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  have hcoeff : ∀ a b : ℝ, a • kScale + b • kPhase = 0 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have hab₁ := congrArg Prod.fst hab
    change a • u₀ + b • (-v₀) = 0 at hab₁
    have hfirst : a • u₀ + (-b) • v₀ = 0 := by
      calc
        _ = a • u₀ + b • (-v₀) := by module
        _ = 0 := hab₁
    obtain ⟨ha, hb⟩ := hseparate a (-b) hfirst
    exact ⟨ha, neg_eq_zero.mp hb⟩
  have hgauge : ∀ x : RestartFourState × RestartFourState,
      x ∈ Submodule.span ℝ ({kScale, kPhase} :
        Set (RestartFourState × RestartFourState)) →
      ψ₁ x = 0 → ψ₂ x = 0 → x = 0 := by
    simpa only [kScale, kPhase, ψ₁, ψ₂] using
      restartFourHopfPairDotGauges_separate_span u₀ v₀
  have hbranch := exists_contDiff_local_bordered_realHopfEigenpair
    A 0 d.omegaStar u₀ v₀ ψ₁ ψ₂ hA huBase hvBase
    (by simpa only [B, A₀, hA₀] using hker₀)
    (by simpa only [B, A₀, hA₀, kScale, kPhase] using hrangeSpan)
    (by simpa only [kScale, kPhase] using hcoeff)
    (by simpa only [kScale, kPhase] using hgauge)
  simpa only [ψ₁, ψ₂] using hbranch

/-- Fully packaged visible restart-four branch.  The certificate chooses a
base Hopf pair whose recovery-root coordinate is visible, and the preceding
theorem continues it with fixed product-dot normalization gauges. -/
theorem restartFour_exists_contDiff_visible_realHopfEigenpair_branch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (A : ℝ → (RestartFourState →L[ℝ] RestartFourState))
    (hA : ContDiffAt ℝ 1 A 0)
    (hA₀ : A 0 =
      ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap) :
    ∃ u₀ v₀ : RestartFourState,
      (u₀ ≠ 0 ∨ v₀ ≠ 0) ∧
      (u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0) ∧
      (restartFourScalarJacobian d d.qStar).mulVec u₀ =
        (-d.omegaStar) • v₀ ∧
      (restartFourScalarJacobian d d.qStar).mulVec v₀ =
        d.omegaStar • u₀ ∧
      ∃ sigma omega : ℝ → ℝ,
        ∃ u v : ℝ → RestartFourState,
        sigma 0 = 0 ∧ omega 0 = d.omegaStar ∧
        u 0 = u₀ ∧ v 0 = v₀ ∧
        ContDiffAt ℝ 1 sigma 0 ∧ ContDiffAt ℝ 1 omega 0 ∧
        ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 v 0 ∧
        ∀ᶠ q in nhds 0,
          (u q ≠ 0 ∨ v q ≠ 0) ∧
          A q (u q) = sigma q • u q - omega q • v q ∧
          A q (v q) = omega q • u q + sigma q • v q ∧
          restartFourHopfPairScaleGauge u₀ v₀
              ((u q, v q) - (u₀, v₀)) = 0 ∧
          restartFourHopfPairPhaseGauge u₀ v₀
              ((u q, v q) - (u₀, v₀)) = 0 := by
  obtain ⟨u₀, v₀, hnonzero, hu₀, hv₀, hvis⟩ :=
    restartFour_exists_visible_real_hopf_eigenpair hd
  refine ⟨u₀, v₀, hnonzero, hvis, hu₀, hv₀, ?_⟩
  exact restartFour_exists_contDiff_realHopfEigenpair_branch_of_pair
    hd A hA hA₀ u₀ v₀ hnonzero hu₀ hv₀

end

end ProofProject
