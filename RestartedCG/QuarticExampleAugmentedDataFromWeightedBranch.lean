module

public import RestartedCG.QuarticExampleAugmentedDataFromWeightedBranchStatement
public import RestartedCG.QuarticExampleWeightedEigenbranch
public import RestartedCG.QuarticExampleWeightedSpectralProjectors
public import RestartedCG.QuarticExampleFourier
public import RestartedCG.PrescribedComplexVectorCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1000000 in
theorem prescribedAugmentedDataFromWeightedBranchWithBasis :
    PrescribedAugmentedDataFromWeightedBranchWithBasis := by
  classical
  intro d hd T L Jr J J'
  dsimp only
  intro hL hA hT hCL hCov hJr hDeriv hReal hNorm
  let E := PrescribedComplexState
  let D := fun μ ↦ prescribedLogMassScale (d.amplitude (d.qStar + μ))
  let P := prescribedPolynomialProjector d.omegaStar J
  let lam := fourierSpectrumValue d.omegaStar
  let C := prescribedComplexVectorCoordinates 7
  have hCoord (x : E) : (T x).ofLp 0 = x.ofLp 0 := by
    rw [hT, hA]
    simp [prescribedLogMassScale]
  have hJ (x : E) : Jr 0 x = J x := by
    rw [hJr]
    rfl
  have hSim (x : E) : J (T x) = T (prescribedScalarJacobian d d.qStar x) := by
    have h := hCov.self_of_nhds x
    rw [hJ] at h
    simpa only [hT, D, add_zero] using h
  obtain ⟨b, ell, hbA, hDual, hP, hSum, hPL, hPR, hEll, hPNorm⟩ :=
    prescribedWeightedSpectralProjectors d hd T J hSim hCoord hNorm
  obtain ⟨sigma, omega, V, ds, dw, dV, hσ₀, hω₀, hσ, hω, hV, hSpeed, hVA, hBranch⟩ :=
    prescribedWeightedEigenbranch d hd L Jr hL hA hCL hCov
  let t (μ : ℝ) := (sigma μ : ℂ) + (omega μ : ℂ) * Complex.I
  have hτ : t 0 = lam 2 := by
    simp [t, hσ₀, hω₀, lam, fourierSpectrumValue, fourierSpectrumReal, fourierSpectrumImaginary]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hEigenV : J (V 0) = lam 2 • V 0 := by
    have hh := hBranch.self_of_nhds
    change Jr 0 (V 0) = t 0 • V 0 at hh
    rw [hJr, hτ] at hh
    exact hh
  have hVanishing (i : Fin 7) (hi : i ≠ 2) : ell i (V 0) = 0 := by
    have hGap (h : lam 2 - lam i = 0) : False := by
      have hSep := (prescribedFourierSpectrumBounds d hd).2.1 2 i (Ne.symm hi)
      change 1 ≤ ‖lam 2 - lam i‖ at hSep
      norm_num [h] at hSep
    have hh := hEll i (V 0)
    rw [hEigenV, map_smul, smul_eq_mul] at hh
    have hz : (lam 2 - lam i) * ell i (V 0) = 0 := by
      rw [sub_mul, hh, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left hGap
  have hPV : P 2 (V 0) = V 0 := by
    have hh := DFunLike.congr_fun hSum (V 0)
    simp only [sum_apply, ContinuousLinearMap.id_apply] at hh
    rw [Finset.sum_eq_single (2 : Fin 7)] at hh
    · exact hh
    · intro i _ hi
      change P i (V 0) = 0
      rw [hP, hVanishing i hi, zero_smul]
    · simp
  have hEllV : ell 2 (V 0) = 1 := by
    have hh := congrArg (fun x : E ↦ x.ofLp 0) ((hP 2 (V 0)).symm.trans hPV)
    change ell 2 (V 0) * (b 2).ofLp 0 = (V 0).ofLp 0 at hh
    simpa only [hbA, hVA, mul_one] using hh
  have hVb : V 0 = b 2 := by
    rw [hP, hEllV, one_smul] at hPV
    exact hPV.symm
  have hCross : (ell 2 (J' (V 0))).re = prescribedFourierCrossingSpeed d := by
    let dt : ℂ := (ds : ℂ) + (dw : ℂ) * Complex.I
    have hσC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hσ
    have hωC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hω
    have hT' : HasDerivAt t dt 0 := hσC.add (hωC.mul_const Complex.I)
    have hE := congrArg (ell 2)
      ((hDeriv.clm_apply hV).unique ((hT'.smul hV).congr_of_eventuallyEq hBranch))
    have hLeft (x : E) : ell 2 (Jr 0 x) = t 0 * ell 2 x := by
      rw [hJr, hτ]
      exact hEll 2 x
    have hJ' (x : E) : (J'.restrictScalars ℝ) x = J' x := rfl
    simp only [map_add, map_smul, smul_eq_mul, hLeft, hEllV, mul_one, hJ'] at hE
    have hEq : ell 2 (J' (V 0)) = dt := by linear_combination hE
    rw [hEq, ← hSpeed]
    simp [dt, Complex.mul_re]
  let aₗ : E →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have haₗ (x : E) : ‖aₗ x‖ ≤ 1 * ‖x‖ := by
    change ‖x.ofLp 0‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using PiLp.norm_apply_le x (0 : Fin 7)
  let A := aₗ.mkContinuous 1 haₗ
  have hConj (x : E) : C.conj (J x) = J (C.conj x) := by
    apply WithLp.ofLp_injective
    funext i
    rw [C.conj_apply]
    have hK : C.conj x = WithLp.toLp 2 (fun j : Fin 7 ↦ star (x.ofLp j)) := by
      apply WithLp.ofLp_injective
      funext j
      exact C.conj_apply x j
    rw [hK]
    exact hReal x i
  let data : PrescribedAugmentedFourierData E :=
    { d := d
      certificate := hd
      J := J
      Jprime := J'
      P := P
      conjugate := C.conj
      conjugate_invol := C.conj_invol
      conjugate_sub := C.conj.map_sub
      conjugate_smul := C.conj_smul
      conjugate_J := hConj
      conjugate_norm := C.conj_isometry
      projector_sum := hSum
      J_projector := hPL
      projector_J := hPR
      projector_norm := fun i ↦ (hPNorm i).le
      v := V 0
      ell := ell 2
      a := A
      J_v := hEigenV
      ell_J := hEll 2
      ell_v := hEllV
      projector_centre := by intro x; rw [hP, hVb]
      a_v := hVA
      a_norm := LinearMap.mkContinuous_norm_le aₗ zero_le_one haₗ
      crossing := hCross }
  have hEigenBasis (i : Fin 7) : J (b i) = lam i • b i := by
    have hPi : P i (b i) = b i := by
      rw [hP, hDual, if_pos rfl, one_smul]
    have h := DFunLike.congr_fun (hPL i) (b i)
    change J (P i (b i)) = lam i • P i (b i) at h
    simpa only [hPi] using h
  exact ⟨data, ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, C.conj_apply⟩,
    b, ell, hVb, rfl, hDual, hP, hEigenBasis, hEll, hPL, hPR⟩

theorem prescribedAugmentedDataFromWeightedBranch : PrescribedAugmentedDataFromWeightedBranch := by
  intro d hd T L Jr J J'
  dsimp only
  intro hL hA hT hCL hCov hJr hDeriv hReal hNorm
  obtain ⟨c, hc, _⟩ := prescribedAugmentedDataFromWeightedBranchWithBasis
    d hd T L Jr J J' hL hA hT hCL hCov hJr hDeriv hReal hNorm
  exact ⟨c, hc⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedAugmentedDataFromWeightedBranch
#print axioms ForsytheCG.prescribedAugmentedDataFromWeightedBranchWithBasis
