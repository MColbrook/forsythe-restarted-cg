module

public import ProofProject.SpectralHopfReturnGeometry
public import ProofProject.LocalRealHopfEigenpairBranch

@[expose] public section


/-!
# Real-Hopf eigenpair geometry for the source family

The simple positive-frequency root makes the bordered real eigenpair
operator semisimple.  This module supplies its exact kernel, range
disjointness, and the two product-dot gauges used by the local eigenpair IFT.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- Product dot product against the scale direction `(u,v)`. -/
def spectralHopfPairScaleGauge {n : ℕ}
    (u v : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  (finitePiDotSL u).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
    (finitePiDotSL v).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- Product dot product against the phase direction `(-v,u)`. -/
def spectralHopfPairPhaseGauge {n : ℕ}
    (u v : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  (finitePiDotSL (-v)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
    (finitePiDotSL u).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

@[simp] theorem spectralHopfPairScaleGauge_apply {n : ℕ}
    (u v : Fin n → ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    spectralHopfPairScaleGauge u v x =
      u ⬝ᵥ x.1 + v ⬝ᵥ x.2 := by
  simp [spectralHopfPairScaleGauge]

@[simp] theorem spectralHopfPairPhaseGauge_apply {n : ℕ}
    (u v : Fin n → ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    spectralHopfPairPhaseGauge u v x =
      (-v) ⬝ᵥ x.1 + u ⬝ᵥ x.2 := by
  simp [spectralHopfPairPhaseGauge]

/-- The product-dot gauges separate the scale/phase plane in every finite
coordinate dimension. -/
theorem spectralHopfPairDotGauges_separate_span {n : ℕ}
    (u v : Fin n → ℝ) :
    ∀ x : (Fin n → ℝ) × (Fin n → ℝ),
      x ∈ Submodule.span ℝ
        ({realHopfScaleDirection u v, realHopfPhaseDirection u v} :
          Set ((Fin n → ℝ) × (Fin n → ℝ))) →
      spectralHopfPairScaleGauge u v x = 0 →
      spectralHopfPairPhaseGauge u v x = 0 →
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
  have hfirstNonneg : 0 ≤ x.1 ⬝ᵥ x.1 :=
    Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (x.1 i))
  have hsecondNonneg : 0 ≤ x.2 ⬝ᵥ x.2 :=
    Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (x.2 i))
  have hfirstZero : x.1 ⬝ᵥ x.1 = 0 := by linarith
  have hsecondZero : x.2 ⬝ᵥ x.2 = 0 := by linarith
  exact Prod.ext (dotProduct_self_eq_zero.mp hfirstZero)
    (dotProduct_self_eq_zero.mp hsecondZero)

/-- The kernel of the real pair operator is exactly the scale/phase plane
of any nonzero source Hopf pair. -/
theorem SpectralElevatableHopfConfiguration.realHopfPairOperator_ker_eq_span
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    LinearMap.ker
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u v, realHopfPhaseDirection u v} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ))) := by
  let M := source.hopfFamily.linearData.linearization
  let omega := source.hopfFamily.linearData.frequency
  let A : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
    M.toLin'.toContinuousLinearMap
  let B := realHopfPairOperator A 0 omega
  have homega : omega ≠ 0 := source.hopfFamily.linearData.frequency_pos.ne'
  have huA : A u = (-omega) • v := by
    simpa only [A, M, omega, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hu
  have hvA : A v = omega • u := by
    simpa only [A, M, omega, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hv
  have hlin := spectral_realHopfPair_linearIndependent
    (A := M.toLin') homega u v hnonzero
      (by simpa only [M, omega, Matrix.toLin'_apply] using hu)
      (by simpa only [M, omega, Matrix.toLin'_apply] using hv)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  have hkernelSpan := spectralRealHopfKernel_eq_span_of_pair
    M omega homega source.hopfFamily.linearData.positiveRootSimple
      u v hnonzero
      (by simpa only [M, omega] using hu)
      (by simpa only [M, omega] using hv)
  change LinearMap.ker B.toLinearMap = _
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    change A z.1 - 0 • z.1 + omega • z.2 = 0 at hz₁
    change A z.2 - omega • z.1 - 0 • z.2 = 0 at hz₂
    simp only [zero_smul, sub_zero] at hz₁ hz₂
    have hAz₁ : A z.1 = (-omega) • z.2 := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz₁
    have hAz₂ : A z.2 = omega • z.1 := sub_eq_zero.mp hz₂
    have hzHopf := spectral_realHopfPair_mem_kernel M omega z.1 z.2
      (by simpa only [A, M, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply] using hAz₁)
      (by simpa only [A, M, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply] using hAz₂)
    rw [hkernelSpan] at hzHopf
    obtain ⟨a, b, hab₁⟩ := Submodule.mem_span_pair.mp hzHopf.1
    obtain ⟨c, e, hab₂⟩ := Submodule.mem_span_pair.mp hzHopf.2
    have hcombo :
        (omega * (b + c)) • u + (omega * (-a + e)) • v = 0 := by
      calc
        _ = A z.1 + omega • z.2 := by
          rw [← hab₁, ← hab₂, map_add, map_smul, map_smul, huA, hvA]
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
      · change A u - 0 • u + omega • v = 0
        rw [huA]
        module
      · change A v - omega • u - 0 • v = 0
        rw [hvA]
        module
    have hphase : B (realHopfPhaseDirection u v) = 0 := by
      apply Prod.ext
      · change A (-v) - 0 • (-v) + omega • u = 0
        rw [map_neg, hvA]
        module
      · change A u - omega • (-v) - 0 • u = 0
        rw [huA]
        module
    have hscaleLin : B.toLinearMap (realHopfScaleDirection u v) = 0 := hscale
    have hphaseLin : B.toLinearMap (realHopfPhaseDirection u v) = 0 := hphase
    rw [map_add, map_smul, map_smul, hscaleLin, hphaseLin]
    simp

/-- The real pair operator has no Jordan chain at the source Hopf root. -/
theorem SpectralElevatableHopfConfiguration.realHopfPairOperator_range_disjoint_ker
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Disjoint
      (LinearMap.range
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap)
      (LinearMap.ker
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap) := by
  let M := source.hopfFamily.linearData.linearization
  let A : Module.End ℝ (Fin (r + 3) → ℝ) := M.toLin'
  let AC : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
    LinearMap.toContinuousLinearMap A
  let omega := source.hopfFamily.linearData.frequency
  let B := realHopfPairOperator AC 0 omega
  let P := restartFourHopfFactor omega
  let Q := spectralNonHopfFactor r omega
  have homega : omega ≠ 0 := source.hopfFamily.linearData.frequency_pos.ne'
  have hcoprime : IsCoprime P Q :=
    restartFourHopfFactor_coprime_spectralNonHopfFactor r omega homega
  have hchar : A.charpoly = P * Q := by
    simpa only [A, M, P, Q, omega] using source.charpoly_eq_hopf_mul_nonHopf
  change Disjoint (LinearMap.range B.toLinearMap) (LinearMap.ker B.toLinearMap)
  rw [Submodule.disjoint_def]
  intro z hzRange hzKer
  obtain ⟨w, hw⟩ := hzRange
  change B w = z at hw
  change B z = 0 at hzKer
  have hw₁ := congrArg Prod.fst hw
  have hw₂ := congrArg Prod.snd hw
  have hz₁ := congrArg Prod.fst hzKer
  have hz₂ := congrArg Prod.snd hzKer
  change AC w.1 - 0 • w.1 + omega • w.2 = z.1 at hw₁
  change AC w.2 - omega • w.1 - 0 • w.2 = z.2 at hw₂
  change AC z.1 - 0 • z.1 + omega • z.2 = 0 at hz₁
  change AC z.2 - omega • z.1 - 0 • z.2 = 0 at hz₂
  simp only [zero_smul, sub_zero] at hw₁ hw₂ hz₁ hz₂
  have hw₁A : A w.1 + omega • w.2 = z.1 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₁
  have hw₂A : A w.2 - omega • w.1 = z.2 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₂
  have hz₁A : A z.1 + omega • z.2 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₁
  have hz₂A : A z.2 - omega • z.1 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₂
  have hAz₁ : A z.1 = (-omega) • z.2 := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hz₁A
  have hAz₂ : A z.2 = omega • z.1 := sub_eq_zero.mp hz₂A
  obtain ⟨hPz₁, hPz₂⟩ := spectral_realHopfPair_mem_kernel
    M omega z.1 z.2
      (by simpa only [A, M, Matrix.toLin'_apply] using hAz₁)
      (by simpa only [A, M, Matrix.toLin'_apply] using hAz₂)
  change aeval A P z.1 = 0 at hPz₁
  change aeval A P z.2 = 0 at hPz₂
  let pP : Fin (r + 3) → ℝ := aeval A P w.1
  let qP : Fin (r + 3) → ℝ := aeval A P w.2
  have hcomm (x : Fin (r + 3) → ℝ) :
      A (aeval A P x) = aeval A P (A x) := by
    dsimp only [P, restartFourHopfFactor]
    rw [spectral_aeval_hopfQuadratic_apply,
      spectral_aeval_hopfQuadratic_apply, map_add, map_smul]
  have hpPair₁ : A pP + omega • qP = 0 := by
    change A (aeval A P w.1) + omega • aeval A P w.2 = 0
    rw [hcomm, ← map_smul, ← map_add, hw₁A, hPz₁]
  have hpPair₂ : A qP - omega • pP = 0 := by
    change A (aeval A P w.2) - omega • aeval A P w.1 = 0
    rw [hcomm, ← map_smul, ← map_sub, hw₂A, hPz₂]
  have hpA : A pP = (-omega) • qP := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hpPair₁
  have hqA : A qP = omega • pP := sub_eq_zero.mp hpPair₂
  obtain ⟨hPpP, _hPqP⟩ := spectral_realHopfPair_mem_kernel
    M omega pP qP
      (by simpa only [A, M, Matrix.toLin'_apply] using hpA)
      (by simpa only [A, M, Matrix.toLin'_apply] using hqA)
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
  have hPw₁ : A (A w.1) + omega ^ 2 • w.1 = 0 := by
    have hpPZero' : aeval A P w.1 = 0 := by
      simpa only [pP] using hpPZero
    simpa only [P, restartFourHopfFactor,
      spectral_aeval_hopfQuadratic_apply] using hpPZero'
  have htwiceOmegaZ₂ : (2 * omega) • z.2 = 0 := by
    calc
      (2 * omega) • z.2 =
          (A z.1 + omega • z.2) -
            (A (A w.1) + omega ^ 2 • w.1) := by
        rw [← hw₁A, ← hw₂A]
        change (2 * omega) • (A w.2 - omega • w.1) =
          (A (A w.1 + omega • w.2) +
              omega • (A w.2 - omega • w.1)) -
            (A (A w.1) + omega ^ 2 • w.1)
        rw [map_add, map_smul]
        module
      _ = 0 := by rw [hz₁A, hPw₁, sub_zero]
  have htwoOmega : 2 * omega ≠ 0 := mul_ne_zero (by norm_num) homega
  have hz₂Zero : z.2 = 0 :=
    (smul_eq_zero.mp htwiceOmegaZ₂).resolve_left htwoOmega
  have hz₁Scaled : omega • z.1 = 0 := by
    rw [hz₂Zero, map_zero, zero_sub] at hz₂A
    exact neg_eq_zero.mp hz₂A
  have hz₁Zero : z.1 = 0 :=
    (smul_eq_zero.mp hz₁Scaled).resolve_left homega
  exact Prod.ext hz₁Zero hz₂Zero

end

end ProofProject

