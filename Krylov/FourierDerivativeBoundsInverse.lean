module
public import RestartedCG.PrescribedActualFourierInverse
public import RestartedCG.PrescribedLiteralOperatorBundle

@[expose] public section
noncomputable section
open ForsytheCG MeasureTheory
namespace KrylovAnalysis.FourierDerivativeBounds

/- The inverse Fourier construction is due to Colbrook, Stepaniants and
Townsend (RestartedCG.PrescribedActualFourierInverse and
RestartedCG.PrescribedLiteralOperatorBundle). Here the inverse norm retains
the strict estimate from the augmented coefficient equations. -/
private theorem sharpNormEstimate :
  ∀ (A J : ℝ), 0 ≤ A → 0 ≤ J →
    A ≤ supplementDyadic 30000 →
    J ≤ supplementDyadic 3000010 * (1 + supplementDyadic 21200000) →
    100 * (1 + A) * supplementDyadic 18100000 ^ 2 * (1 + J) < supplementDyadic 60800001 := by
  intro A J hA hJ hAupper hJupper
  let p := supplementDyadic 18100000
  let q := supplementDyadic 21200000
  have hdPos (k : ℤ) : 0 < supplementDyadic k := zpow_pos (by norm_num) _
  have hdMono : Monotone supplementDyadic := fun _ _ h ↦
    zpow_le_zpow_right₀ (by norm_num) h
  have hdOne (k : ℤ) (hk : 0 ≤ k) : 1 ≤ supplementDyadic k := by
    simpa only [supplementDyadic, zpow_zero] using hdMono hk
  have hmul (i j : ℤ) : supplementDyadic i * supplementDyadic j = supplementDyadic (i + j) :=
    (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) i j).symm
  have hTwo : supplementDyadic 1 = 2 := zpow_one _
  have h100 : (100 : ℝ) ≤ supplementDyadic 7 := by norm_num [supplementDyadic]
  have hA₂ : 1 + A ≤ supplementDyadic 30001 := by
    calc
      _ ≤ supplementDyadic 30000 + supplementDyadic 30000 := add_le_add (hdOne _ (by norm_num)) hAupper
      _ = supplementDyadic 1 * supplementDyadic 30000 := by rw [hTwo, two_mul]
      _ = _ := hmul 1 30000
  have hDOne : 1 ≤ supplementDyadic 3000010 * (1 + q) := by
    calc
      _ = (1 : ℝ) * 1 := by norm_num
      _ ≤ _ := mul_le_mul (hdOne _ (by norm_num)) (by linarith only [hdPos 21200000]) zero_le_one (hdPos _).le
  have hJ₂ : 1 + J ≤ supplementDyadic 1 * (supplementDyadic 3000010 * (1 + q)) := by
    rw [hTwo, two_mul]
    exact add_le_add hDOne hJupper
  have hPsum := supplementHopfInverseScalars
  dsimp only [SupplementHopfInverseScalars] at hPsum
  change 100 * (1 + A) * p ^ 2 * (1 + J) < _
  calc
    _ ≤ supplementDyadic 7 * supplementDyadic 30001 * p ^ 2 *
        (supplementDyadic 1 * (supplementDyadic 3000010 * (1 + q))) := by
      have hbase : 100 * (1 + A) ≤ supplementDyadic 7 * supplementDyadic 30001 :=
        mul_le_mul h100 hA₂ (by linarith) (hdPos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hbase (sq_nonneg p)) hJ₂ (by linarith)
        (mul_nonneg (mul_nonneg (hdPos _).le (hdPos _).le) (sq_nonneg p))
    _ = p ^ 2 * supplementDyadic 3000000 * (1 + q) * supplementDyadic 30019 := by
      have hsplit : supplementDyadic 3000010 = supplementDyadic 3000000 * supplementDyadic 10 := by
        rw [hmul]
        exact congrArg supplementDyadic (by norm_num : (3000010 : ℤ) = 3000000 + 10)
      rw [hsplit]
      calc
        _ = p ^ 2 * supplementDyadic 3000000 * (1 + q) *
            (supplementDyadic 7 * supplementDyadic 30001 * supplementDyadic 1 * supplementDyadic 10) := by ring
        _ = _ := by simp only [hmul]; congr 1
    _ ≤ p ^ 2 * supplementDyadic 3000000 * (1 + q) * supplementDyadic 400000 :=
      mul_le_mul_of_nonneg_left (hdMono (by norm_num))
        (mul_nonneg (mul_nonneg (sq_nonneg p) (hdPos _).le) (by linarith only [show 0 < q from hdPos _]))
    _ < supplementDyadic 60800001 := hPsum.1

def StrictActualFourierInverse : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let Z := PeriodicRealVector n
    let _E := PeriodicComplexVector n
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 Z
    let decoded := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
    ∀ (D : (X × ℝ × ℝ) →L[ℝ] Y),
      (∀ v, c.conjugate v = C.conj v) → (∀ v, c.a v = a v) →
      ‖c.v‖ ≤ supplementDyadic 30000 →
      ‖c.Jprime‖ ≤ supplementDyadic 3000010 * (1+ supplementDyadic 21200000) →
      (∀ (u : X × ℝ × ℝ) k, F.coefficient (D u) k =
        augmentedFourierApply c (decoded u.1) u.2.1 u.2.2 k) →
      ∃ D₀ : (X × ℝ × ℝ) ≃L[ℝ] Y,
        D₀.toContinuousLinearMap = D ∧ ‖D₀.symm.toContinuousLinearMap‖ < supplementDyadic 60800001

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 3500000 in
theorem strictActualFourierInverse : StrictActualFourierInverse := by
  intro n C F c a Z E X Y decoded D hConj hA hV hJ hAction
  let S := realPeriodicCoefficientSpace C.conj
  let _ : NormedSpace ℝ S := Submodule.normedSpace (𝕜 := ℝ) S
  let _ : NormedSpace ℝ X := Submodule.normedSpace (𝕜 := ℝ) X
  let _ : NormedSpace ℝ (X × ℝ × ℝ) := Prod.normedSpace
  let _ : NormedSpace ℝ Y := inferInstanceAs (NormedSpace ℝ (PrescribedStateL2 Z))
  have hReal (f : Y) (k : ℤ) : F.coefficient f (-k) = c.conjugate (F.coefficient f k) := by
    rw [hConj]
    apply WithLp.ofLp_injective
    funext i
    rw [C.conj_apply]
    exact F.real f k i
  let B := 100 * (1 + ‖c.v‖) * supplementDyadic 18100000 ^ 2 * (1 + ‖c.Jprime‖)
  have hB : B < supplementDyadic 60800001 :=
    sharpNormEstimate _ _ (norm_nonneg _) (norm_nonneg _) hV hJ
  have hInv := prescribedBoundedAugmentedFourierInverse E c
  have hSurj (f : Y) : ∃ u, D u = f ∧ ‖u‖ ≤ B*‖f‖ := by
    let y := F.coefficient f
    have hPos : 0 < 2*Real.pi := by positivity
    have hY : Summable (fun k ↦ ‖y k‖^2) := by
      have hl := ((F.parseval f).summable.mul_left (2*Real.pi)⁻¹)
      simpa only [← mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul] using hl
    obtain ⟨res,hRes,_⟩ := hInv y (hReal f) hY
    obtain ⟨hh,hh₀,hhNorm⟩ := prescribedGaugeRealization E C.conj a res.1
      (fun k ↦ by rw [hRes.1,hConj]) (by rw [← hA]; exact hRes.2.1) hRes.2.2.2.1
    let u : X × ℝ × ℝ := (hh,res.2)
    refine ⟨u,F.injective (funext (fun k ↦ ?_)),?_⟩
    · have hDec : decoded hh = res.1 := funext hh₀
      rw [hAction]
      change augmentedFourierApply c (decoded hh) res.2.1 res.2.2 k = y k
      rw [hDec]
      exact hRes.2.2.1 k
    · have hNorm : ‖u‖ = augmentedPeriodicNorm res.1 res.2.1 res.2.2 := by
        simp only [u,Prod.norm_def,hhNorm,augmentedPeriodicNorm,Real.norm_eq_abs]
      have hRange : (2*Real.pi)*∑' k, ‖y k‖^2 = ‖f‖^2 :=
        (hY.hasSum.mul_left (2*Real.pi)).unique (F.parseval f)
      rw [hNorm]
      simpa only [hRange,Real.sqrt_sq (norm_nonneg f)] using hRes.2.2.2.2
  obtain ⟨D₀,hD,_⟩ := prescribedActualFourierInverse n C F c a D hConj hA hV hJ hAction
  refine ⟨D₀,hD,?_⟩
  have hb0 : 0 ≤ max 0 B := le_max_left _ _
  have hInvNorm : ‖D₀.symm.toContinuousLinearMap‖ ≤ max 0 B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb0
    intro y
    obtain ⟨u,hu,hN⟩ := hSurj y
    have he : D₀.symm y = u := by
      apply D₀.injective
      rw [D₀.apply_symm_apply]
      change y = D₀.toContinuousLinearMap u
      rw [hD,hu]
    change ‖D₀.symm y‖ ≤ _
    rw [he]
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact hInvNorm.trans_lt (max_lt (zpow_pos (by norm_num) _) hB)

def LiteralOperatorBundleWithBound (bound : ℝ) : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let Z := PeriodicRealVector n
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 Z
    ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (J : ℝ → Z →L[ℝ] Z) (J' : Z →L[ℝ] Z),
      (∀ u, c.conjugate u = C.conj u) → (∀ u, c.a u = a u) →
      (∀ u, c.conjugate (c.Jprime u) = c.Jprime (c.conjugate u)) →
      (∀ v, C.ofReal (J 0 v) = c.J (C.ofReal v)) →
      (∀ v, C.ofReal (J' v) = c.Jprime (C.ofReal v)) →
      (∀ μ, fderiv ℝ (prescribedTranslatedField G z c.d.qStar μ) 0 = J μ) →
      HasDerivAt J J' 0 → ‖c.v‖ ≤ supplementDyadic 30000 →
      ‖c.Jprime‖ ≤ supplementDyadic 3000010 * (1+supplementDyadic 21200000) →
      ∃ (profiles : PrescribedHopfProfiles X Z) (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
        (E E' : X →L[ℝ] Y) (ψ ψ' : Y) (D₀ : (X × ℝ × ℝ) ≃L[ℝ] Y),
        let H := prescribedHopfOperator G z c.d.qStar c.d.omegaStar profiles
        ‖E₀‖ ≤ 1 ∧ ‖E'‖ ≤ 1 ∧
        (∀ h θ, E₀ h θ = profiles.perturbation h θ) ∧ Continuous profiles.mode ∧
        (∀ θ, ‖profiles.mode θ‖ ≤ 2*‖c.v‖) ∧
        (ψ : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.mode ∧
        (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative ∧
        (∀ h : X, (E h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbation h) ∧
        (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) ∧
        (∀ k, F.coefficient ψ k = prescribedModeCoefficients c k) ∧
        (∀ k, F.coefficient ψ' k = prescribedModeDerivative (prescribedModeCoefficients c) k) ∧
        (∀ h k, F.coefficient (E h) k = periodicDecodedCoefficient periodicH1Weight (h.val.val) k) ∧
        (∀ h k, F.coefficient (E' h) k =
          prescribedModeDerivative (periodicDecodedCoefficient periodicH1Weight (h.val.val)) k) ∧
        ‖D₀.symm.toContinuousLinearMap‖ < bound ∧
        HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 ∧ H 0 0 = 0

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem literalOperatorBundleWithBound {bound : ℝ} (hb : supplementDyadic 60800001 ≤ bound) : LiteralOperatorBundleWithBound bound := by
  intro n C F c a Z X Y G z J J' hConj ha hJConj hJ hJ' hDer hJ0 hSize hJSize
  let normalizedSpace : NormedSpace ℝ ↥X := Submodule.normedSpace X
  let Ω := c.d.omegaStar
  let decoded := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
  obtain ⟨profiles,E₀,E,E',ψ,ψ',hE₀,hE',hProfile,hMode,hModeBound,hψRep,hψ'Rep,
      hErep,hE'rep,hψ,hψ',hE,hE'Coeff⟩ := prescribedPeriodicProfiles n C F c a hConj
  let D := @prescribedHopfLinearization (↥X) Z inferInstance normalizedSpace
    inferInstance inferInstance E E' ψ ψ' (J 0) J' Ω
  obtain ⟨_,hZero,hD⟩ := @prescribedLiteralHopfLinearization (↥X) Z inferInstance normalizedSpace
    inferInstance inferInstance inferInstance G z c.d.qStar Ω profiles
    E E' ψ ψ' J J' hψRep hψ'Rep hErep hE'rep hDer hJ0
  obtain ⟨_,hAdd,hSmul,hOp⟩ := prescribedVectorFourierAction n C F
  have hSub (f g : Y) (k : ℤ) : F.coefficient (f-g) k = F.coefficient f k-F.coefficient g k := by
    have hNeg : F.coefficient (-g) k = -F.coefficient g k := by
      simpa only [neg_one_smul] using hSmul (-1) g k
    simp only [sub_eq_add_neg,hAdd,hNeg]
  have hZ (k : ℤ) : F.coefficient (0 : Y) k = 0 := by
    simpa only [zero_smul] using hSmul 0 ψ k
  obtain ⟨hEig,hAlgebra⟩ := prescribedFourierModeAlgebra (PeriodicComplexVector n) c hJConj
  have hAction (x : X × ℝ × ℝ) (k : ℤ) :
      F.coefficient (D x) k = augmentedFourierApply c (decoded x.1) x.2.1 x.2.2 k := by
    change F.coefficient
      (Ω • E' x.1 - prescribedL2Operator (J 0) (E x.1) - x.2.1 • prescribedL2Operator J' ψ +
        x.2.2 • ψ') k = _
    rw [hAdd,hSub,hSub,hSmul,hSmul,hSmul,hOp (J 0) c.J hJ,hOp J' c.Jprime hJ',
      hE,hE'Coeff,hψ,hψ']
    exact hAlgebra (decoded x.1) x.2.1 x.2.2 k
  obtain ⟨D₀,hDmatch,hNorm⟩ :=
    strictActualFourierInverse n C F c a D hConj ha hSize hJSize hAction
  have hActualZero : prescribedHopfOperator G z c.d.qStar Ω profiles 0 0 = 0 := by
    apply F.injective
    funext k
    rw [hZero,hSub,hSmul,hOp (J 0) c.J hJ,hψ',hψ,hZ,hEig k,sub_self]
  refine ⟨profiles,E₀,E,E',ψ,ψ',D₀,hE₀,hE',hProfile,hMode,hModeBound,hψRep,hψ'Rep,
    hErep,hE'rep,hψ,hψ',hE,hE'Coeff,hNorm.trans_le hb,?_,hActualZero⟩
  rw [hDmatch]
  exact hD

/-- Strict inverse estimate (S.6.12) for the actual normalized Fourier operator. -/
theorem sharpLiteralOperatorBundle : LiteralOperatorBundleWithBound (supplementDyadic 60800001) :=
  literalOperatorBundleWithBound le_rfl

theorem strictLiteralOperatorBundle : LiteralOperatorBundleWithBound (supplementDyadic 70000000) :=
  literalOperatorBundleWithBound supplementHopfInverseScalars.2.le

end KrylovAnalysis.FourierDerivativeBounds

#print axioms KrylovAnalysis.FourierDerivativeBounds.sharpLiteralOperatorBundle

#print axioms KrylovAnalysis.FourierDerivativeBounds.strictLiteralOperatorBundle
