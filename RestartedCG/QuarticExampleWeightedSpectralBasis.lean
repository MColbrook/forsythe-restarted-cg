module

public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement
public import RestartedCG.QuarticExampleFourier
public import ProofProject.RestartFourHopfSpectrum

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial
open scoped BigOperators

private theorem prescribed_matrix_root (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) (i : Fin 7) :
    (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).charpoly).IsRoot
      (fourierSpectrumValue d.omegaStar i) := by
  rw [Matrix.charpoly_map, restartFourScalarJacobian_charpoly_at_hopf hd]
  have hsq : (Complex.I * (d.omegaStar : ℂ)) ^ 2 + (d.omegaStar : ℂ) ^ 2 = 0 := by
    rw [mul_pow, pow_two Complex.I, Complex.I_mul_I]
    ring
  have lam0 : fourierSpectrumValue d.omegaStar 0 = -1 := by apply Complex.ext <;> norm_num [fourierSpectrumValue, fourierSpectrumReal, fourierSpectrumImaginary]
  have lam1 : fourierSpectrumValue d.omegaStar 1 = 2 := by apply Complex.ext <;> norm_num [fourierSpectrumValue, fourierSpectrumReal, fourierSpectrumImaginary]
  have lam2 : fourierSpectrumValue d.omegaStar 2 = Complex.I * (d.omegaStar : ℂ) := by
    change Complex.mk 0 (1 * d.omegaStar) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have lam3 : fourierSpectrumValue d.omegaStar 3 = -(Complex.I * (d.omegaStar : ℂ)) := by
    change Complex.mk 0 (-1 * d.omegaStar) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have lam4 : fourierSpectrumValue d.omegaStar 4 = 1 := by
    change Complex.mk 1 (0 * d.omegaStar) = _
    apply Complex.ext <;> simp
  have lam5 : fourierSpectrumValue d.omegaStar 5 = 1 + Complex.I * (d.omegaStar : ℂ) := by
    change Complex.mk 1 (1 * d.omegaStar) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have lam6 : fourierSpectrumValue d.omegaStar 6 = 1 - Complex.I * (d.omegaStar : ℂ) := by
    change Complex.mk 1 (-1 * d.omegaStar) = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  fin_cases i
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 0)
    rw [lam0]
    norm_num [Polynomial.IsRoot]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 1)
    rw [lam1]
    norm_num [Polynomial.IsRoot]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 2)
    rw [lam2]
    simp [Polynomial.IsRoot, hsq]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 3)
    rw [lam3]
    simp [Polynomial.IsRoot, hsq]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 4)
    rw [lam4]
    norm_num [Polynomial.IsRoot]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 5)
    rw [lam5]
    simp [Polynomial.IsRoot, hsq]
  · change IsRoot _ (fourierSpectrumValue d.omegaStar 6)
    rw [lam6]
    simp [Polynomial.IsRoot, hsq]

private theorem preserved_visible_eigenvector
    (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : PrescribedComplexState) (hx : x ≠ 0)
    (hEigen : prescribedScalarJacobian d d.qStar x = fourierSpectrumValue d.omegaStar 2 • x) :
    WithLp.ofLp x 0 ≠ 0 := by
  let z := WithLp.ofLp x
  have hz : z ≠ 0 := by
    intro h
    apply hx
    exact WithLp.ofLp_injective 2 h
  let A := restartFourScalarJacobian d d.qStar
  let u (i : Fin 7) := (z i).re
  let v (i : Fin 7) := (z i).im
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    obtain ⟨hu, hv⟩ := not_or.mp h
    apply hz
    funext i
    exact Complex.ext (congrFun (not_ne_iff.mp hu) i) (congrFun (not_ne_iff.mp hv) i)
  have hVec := congrArg WithLp.ofLp hEigen
  change (A.map Complex.ofRealHom).mulVec z = fourierSpectrumValue d.omegaStar 2 • z at hVec
  have hlam : fourierSpectrumValue d.omegaStar 2 = ⟨0, d.omegaStar⟩ := by
    change Complex.mk 0 (1 * d.omegaStar) = _
    simp
  have hu : A.mulVec u = (-d.omegaStar) • v := by
    funext i
    have hi := congrArg Complex.re (congrFun hVec i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, hlam, u, v] using hi
  have hv : A.mulVec v = d.omegaStar • u := by
    funext i
    have hi := congrArg Complex.im (congrFun hVec i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, hlam, u, v] using hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVisible⟩ := hd
  have hvis := hVisible u v hnonzero hu hv
  intro h
  change z 0 = 0 at h
  rcases hvis with hvis | hvis
  · exact hvis (by simp [u, h])
  · exact hvis (by simp [v, h])

theorem prescribedWeightedSpectralBasis : PrescribedWeightedSpectralBasis := by
  classical
  intro d hd L J hConj hCoord
  let lam (i : Fin 7) := fourierSpectrumValue d.omegaStar i
  let J₀ := prescribedScalarJacobian d d.qStar
  have hEigen (i : Fin 7) : Module.End.HasEigenvalue J₀ (lam i) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    change lam i ∈ spectrum ℂ (Matrix.toEuclideanLin ((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom))
    rw [Matrix.spectrum_toLpLin 2, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact prescribed_matrix_root d hd i
  choose e he using fun i ↦ (hEigen i).exists_hasEigenvector
  let t (i : Fin 7) : PrescribedComplexState := L (e i)
  let a := WithLp.ofLp (t 2) 0
  have ha : a ≠ 0 := by
    change WithLp.ofLp (L (e 2)) 0 ≠ 0
    rw [hCoord]
    exact preserved_visible_eigenvector d hd (e 2) (he 2).2 (he 2).apply_eq_smul
  let v (i : Fin 7) := if i = 2 then a⁻¹ • t i else t i
  have ht (i : Fin 7) : J (t i) = lam i • t i := by
    dsimp only [t]
    rw [hConj, (he i).apply_eq_smul, map_smul]
  have hv (i : Fin 7) : Module.End.HasEigenvector J.toLinearMap (lam i) (v i) := by
    have ht0 : t i ≠ 0 := by
      intro h
      exact (he i).2 (L.injective (h.trans L.map_zero.symm))
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change J (v i) = lam i • v i
      by_cases hi : i = 2
      · simp only [v, hi, if_true, map_smul, ht]
        exact smul_comm a⁻¹ (lam 2) (t 2)
      · simpa only [v, if_neg hi] using ht i
    · by_cases hi : i = 2
      · simpa only [v, if_pos hi] using smul_ne_zero (inv_ne_zero ha) ht0
      · simpa only [v, if_neg hi] using ht0
  have hInjective : Function.Injective lam := by
    intro i j h
    by_contra hij
    have hsep := (prescribedFourierSpectrumBounds d hd).2.1 i j hij
    change 1 ≤ ‖lam i - lam j‖ at hsep
    norm_num [h] at hsep
  let b := basisOfLinearIndependentOfCardEqFinrank
    (Module.End.eigenvectors_linearIndependent' J.toLinearMap lam hInjective v hv)
    (by simp [finrank_euclideanSpace])
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, fun i ↦ ?_, ?_⟩
  · simp only [hb]
    exact (hv i).apply_eq_smul
  · change WithLp.ofLp ((⇑b) 2) 0 = 1
    rw [hb]
    simp only [v, if_pos rfl, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ ha

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightedSpectralBasis
