module
public import RestartedCG.PrescribedPeriodicHopfRayAssembly
public import RestartedCG.PrescribedLiteralHopfJointJet

@[expose] public section
noncomputable section
open ForsytheCG MeasureTheory Set
open scoped ENNReal
namespace KrylovAnalysis.FourierDerivativeBounds

/- The bounds below retain the constants in the proofs of Colbrook, Stepaniants
and Townsend in RestartedCG.PrescribedHopfRayBounds, PrescribedLiteralHopfJointJet
and PrescribedPeriodicHopfRayAssembly. -/
private theorem dyadicPos (j : ℤ) : 0 < supplementDyadic j := zpow_pos (by norm_num) _
private theorem dyadicLe {i j : ℤ} (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
  zpow_le_zpow_right₀ (by norm_num) h
private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem tightDyadic :
    let D := supplementDyadic 3000010
    let W := supplementDyadic 30002
    let p := supplementDyadic 21200002
    let q := supplementDyadic 64000001
    Real.sqrt (2*Real.pi) * (D*(p^2+q)*W + 2*D*p) + 2 ≤ supplementDyadic 67030017 := by
  intro D W p q
  have hOne (j : ℤ) (h : 0 ≤ j) : 1 ≤ supplementDyadic j :=
    (show supplementDyadic 0 = 1 from zpow_zero _).symm ▸ dyadicLe h
  have hS : Real.sqrt (2*Real.pi) ≤ 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have hD : 0 < D := dyadicPos _
  have hW : 0 < W := dyadicPos _
  have hp : 0 < p := dyadicPos _
  have hq : 0 < q := dyadicPos _
  have hpq : p^2 ≤ q := by
    change supplementDyadic 21200002 ^ 2 ≤ supplementDyadic 64000001
    rw [pow_two,dyadicMul]
    exact dyadicLe (by norm_num)
  have hpp : p ≤ q := dyadicLe (by norm_num)
  have hW₁ : 1 ≤ W := hOne _ (by norm_num)
  have hqW : p ≤ q*W := hpp.trans (le_mul_of_one_le_right hq.le hW₁)
  have hPos : 0 ≤ D*(p^2+q)*W + 2*D*p :=
    add_nonneg (mul_nonneg (mul_nonneg hD.le (add_nonneg (sq_nonneg _) hq.le)) hW.le)
      (mul_nonneg (mul_nonneg (by norm_num) hD.le) hp.le)
  have hProd : D*(p^2+q)*W + 2*D*p ≤ 4*(D*q*W) := by
    have he₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hpq q) hD.le) hW.le
    have he₂ := mul_le_mul_of_nonneg_left hqW (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.le)
    linarith only [he₁, he₂]
  have hAtLeast : 1 ≤ D*q*W := by
    have hD₁ : 1 ≤ D := hOne _ (by norm_num)
    have hq₁ : 1 ≤ q := hOne _ (by norm_num)
    have hDq : 1 ≤ D*q := by simpa only [one_mul] using mul_le_mul hD₁ hq₁ zero_le_one hD.le
    exact hDq.trans
      (le_mul_of_one_le_right (mul_nonneg hD.le hq.le) hW₁)
  calc
      _ ≤ 3*(4*(D*q*W))+2 := add_le_add (mul_le_mul hS hProd hPos (by norm_num)) le_rfl
      _ ≤ 16*(D*q*W) := by linarith only [hAtLeast]
      _ = supplementDyadic 67030017 := by
        change 16*(supplementDyadic 3000010*supplementDyadic 64000001*supplementDyadic 30002) = _
        rw [show (16 : ℝ) = supplementDyadic 4 by norm_num [supplementDyadic],
          dyadicMul,dyadicMul,dyadicMul]
        congr 1

def TightPrescribedLiteralHopfJointJet : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : ℝ → Z → Z) (z : ℝ → Z) (q ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let H := fun x : U ↦ prescribedHopfOperator G z q ω profiles x.1 x.2
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    let pmax := supplementDyadic 21200002
    let qmax := supplementDyadic 64000001
    let C := D*(pmax^2+qmax)*w+2*D*pmax
    ∀ (S : Set U) (E' : X →L[ℝ] Y) (ψ' : Y) (f : U → C(PrescribedPeriodCircle,Z))
      (g : U → PrescribedPeriodCircle → U →L[ℝ] Z),
    ‖E'‖ ≤ 1 →
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
    (∀ u : X, (E' u : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative u) →
    (∀ x ∈ S, ∀ θ, f x θ = prescribedHopfRayPointwise G z q profiles x θ) →
    (∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧ (∀ θ, ‖g x θ‖ ≤ M) ∧
      ∀ v, Continuous (fun θ ↦ g x θ v)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖f y θ-f x θ-g x θ (y-x)‖ ≤ C*‖y-x‖^2) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖g y θ-g x θ‖ ≤ C*‖y-x‖) →
    ∃ DH : U → U →L[ℝ] Y,
      (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q ω profiles x.1 x.2) 2 volume ∧
        HasFDerivWithinAt H (DH x) S x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖DH y-DH x‖ ≤ supplementDyadic 67030017*‖y-x‖)

set_option maxHeartbeats 1300000 in
theorem tightPrescribedLiteralHopfJointJet : TightPrescribedLiteralHopfJointJet := by
  classical
  intro X Z _ _ _ _ G z q ω profiles E U Y H D w pmax qmax C
    S E' ψ' f g hE' hψ' hErep hPoint hg hTaylor hLip
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (mul_nonneg (dyadicPos _).le (add_nonneg (sq_nonneg _) (dyadicPos _).le)) (dyadicPos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) (dyadicPos _).le) (dyadicPos _).le)
  let V := fun x ↦ ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (f x)
  obtain ⟨L,hL,hLips⟩ := periodicRayL2Jet U Z S f g C hC hg hTaylor hLip
  let first : U →L[ℝ] X := (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ)
  let ν : U →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))
  let velocityLinear := E'.comp first
  have hν : ‖ν‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.2.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hvelocityLinear : ‖velocityLinear‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖E' x.1.1‖ ≤ 1*‖x‖
    rw [one_mul]
    have hx : ‖x.1.1‖ ≤ ‖x‖ := (le_max_left _ _).trans (le_max_left _ _)
    exact (E'.le_opNorm _).trans (by simpa only [one_mul] using
      (mul_le_mul hE' hx (norm_nonneg _) zero_le_one))
  let F := fun x : U ↦ (ω+ν x) • (ψ'+velocityLinear x)
  let DF := fun x : U ↦ (ω+ν x) • velocityLinear + ν.smulRight (ψ'+velocityLinear x)
  obtain ⟨hF,hFlip⟩ := affineFrequencyDifferential U Y ν velocityLinear ψ' ω hν hvelocityLinear
  let HF := fun x : U ↦ F x-V x
  have hRep (x : U) (hx : x ∈ S) :
      (HF x : PrescribedPeriodCircle → Z) =ᵐ[volume] prescribedHopfPointwise G z q ω profiles x.1 x.2 := by
    have hr := ContinuousMap.coeFn_toLp (volume : Measure PrescribedPeriodCircle) (f x) (p := 2) (𝕜 := ℝ)
    have hAdd := Lp.coeFn_add ψ' (velocityLinear x)
    have hSmul := Lp.coeFn_smul (ω+ν x) (ψ'+velocityLinear x)
    have hSub := Lp.coeFn_sub ((ω+ν x) • (ψ'+velocityLinear x)) (V x)
    filter_upwards [hr,hAdd,hSmul,hSub,hψ',hErep x.1.1] with θ hRay hPlus hScale hMinus hψ hEx
    change (F x-V x) θ = _
    rw [show (F x-V x) θ = (F x) θ-(V x) θ from hMinus]
    rw [show (F x) θ = (ω+ν x) • (ψ'+velocityLinear x) θ from hScale]
    rw [show (ψ'+velocityLinear x : Y) θ = ψ' θ+(velocityLinear x) θ from hPlus]
    change (ω+x.1.2.2) • ((ψ' : PrescribedPeriodCircle → Z) θ+(E' x.1.1 : PrescribedPeriodCircle → Z) θ)
      -(ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (f x)) θ = _
    rw [hRay,hψ,hEx,hPoint x hx θ]
    rfl
  have hMem (x : U) (hx : x ∈ S) :
      MemLp (prescribedHopfPointwise G z q ω profiles x.1 x.2) 2 volume :=
    (memLp_congr_ae (hRep x hx)).mp (Lp.memLp (HF x))
  have hEq (x : U) (hx : x ∈ S) : HF x = H x := by
    unfold H prescribedHopfOperator
    rw [dite_eq_left (hMem x hx)]
    apply Lp.ext
    exact (hRep x hx).trans (hMem x hx).coeFn_toLp.symm
  let DH := fun x : U ↦ DF x-L x
  refine ⟨DH,?_,?_⟩
  · intro x hx
    have hHF : HasFDerivWithinAt HF (DH x) S x :=
      (hF x).hasFDerivWithinAt.sub (hL x hx)
    exact ⟨hMem x hx,hHF.congr (fun y hy ↦ (hEq y hy).symm) (hEq x hx).symm⟩
  · intro x hx y hy
    have he : DH y-DH x = (DF y-DF x)-(L y-L x) := by dsimp only [DH]; abel
    rw [he]
    calc
      _ ≤ ‖DF y-DF x‖+‖L y-L x‖ := norm_sub_le _ _
      _ ≤ 2*‖y-x‖+(Real.sqrt (2*Real.pi)*C)*‖y-x‖ := add_le_add (hFlip x y) (hLips x hx y hy)
      _ = (Real.sqrt (2*Real.pi)*C+2)*‖y-x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tightDyadic (norm_nonneg _)


def TightPrescribedPeriodicHopfRayAssembly : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (q₀ ω : ℝ) (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let H := fun x : U ↦ prescribedHopfOperator G z q₀ ω profiles x.1 x.2
    let p := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))
    let e := ContinuousLinearMap.snd ℝ E ℝ
    let q := fun x : U ↦ q₀+p x
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    let pmax := supplementDyadic 21200002
    let qmax := supplementDyadic 64000001
    let _C := D*(pmax^2+qmax)*w+2*D*pmax
    ∀ (S : Set U) (W₁ : PrescribedPeriodCircle → U →L[ℝ] Z) (E' : X →L[ℝ] Y) (ψ' : Y)
      (J : (ℝ × Z) → Z →L[ℝ] Z) (J₁ : (ℝ × Z) → (ℝ × Z) →L[ℝ] Z →L[ℝ] Z)
      (J₂ : (ℝ × Z) → (ℝ × Z) →L[ℝ] (ℝ × Z) →L[ℝ] Z →L[ℝ] Z),
    let W := fun θ x ↦ profiles.mode θ+W₁ θ x
    let φ := fun θ s ↦ hopfRayArgument p e (W₁ θ) (profiles.mode θ) z q₀ s
    let f := fun θ s x ↦ J (φ θ s x) (W θ x)
    let L := fun θ s ↦ hopfRayIntegrandDifferential p e (W₁ θ) (profiles.mode θ) z z₁ q₀ s J J₁
    Convex ℝ S → ‖E'‖ ≤ 1 →
    (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
    (∀ u : X, (E' u : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative u) →
    (∀ θ, ‖W₁ θ‖ ≤ 1) → (∀ θ x, W₁ θ x = profiles.perturbation x.1.1 θ) →
    (∀ x ∈ S, ∀ θ, ‖W θ x‖ ≤ w) →
    (∀ x ∈ S, |e x| ≤ supplementDyadic (-350000000) ∧
      HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
      HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
    (∀ x ∈ S, ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
      J (φ θ s x) = fderiv ℝ (prescribedTranslatedField G z q₀ x.1.2.1) ((s*x.2) • W θ x) ∧
      HasFDerivAt J (J₁ (φ θ s x)) (φ θ s x) ∧ HasFDerivAt J₁ (J₂ (φ θ s x)) (φ θ s x) ∧
      ‖J (φ θ s x)‖ ≤ D ∧ ‖J₁ (φ θ s x)‖ ≤ D ∧ (∀ a, ‖J₂ (φ θ s x) a‖ ≤ D*‖a‖)) →
    (∀ x ∈ S, ContinuousOn (Function.uncurry (fun θ s ↦ f θ s x)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ v, ContinuousOn (Function.uncurry (fun θ s ↦ L θ s x v)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ θ, IntervalIntegrable (fun s ↦ L θ s x) volume 0 1) →
    ∃ DH : U → U →L[ℝ] Y,
      (∀ x ∈ S, MemLp (prescribedHopfPointwise G z q₀ ω profiles x.1 x.2) 2 volume ∧
        HasFDerivWithinAt H (DH x) S x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖DH y-DH x‖ ≤ supplementDyadic 67030017*‖y-x‖)

set_option maxHeartbeats 1500000 in
theorem tightPrescribedPeriodicHopfRayAssembly : TightPrescribedPeriodicHopfRayAssembly := by
  intro X Z _ _ _ _ _ G z z₁ z₂ q₀ ω profiles E U Y H p e q D w pmax qmax _C S W₁ E' ψ' J J₁ J₂ W φ f L
    hS hE' hψ' hErep hW₁ hWrep hW hZ hJ hContF hContL hInt
  have hp : ‖p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.2.1‖ ≤ 1*‖x‖
    rw [one_mul]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact le_max_right _ _
  have hd : 0 ≤ D := (dyadicPos _).le
  have hw : 0 ≤ w := (dyadicPos _).le
  have hp₀ : 0 ≤ pmax := (dyadicPos _).le
  let M := D + D*pmax*w
  have hM : 0 ≤ M := add_nonneg hd (mul_nonneg (mul_nonneg hd hp₀) hw)
  have hPhi (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    prescribedHopfRayArgument U Z p e (W₁ θ) (profiles.mode θ) z z₁ z₂ q₀ s x hs hp he (hW₁ θ)
      (hW x hx θ) (hZ x hx).1 (hZ x hx).2.1 (hZ x hx).2.2.1
      (hZ x hx).2.2.2.1 (hZ x hx).2.2.2.2
  have hCap (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L θ s x‖ ≤ M := by
    apply continuousLinearMap_norm_le_of_unit _ _ hM
    intro u hu
    let φ₁ := hopfRayArgumentFirst p e (W₁ θ) (profiles.mode θ) z₁ q₀ s x
    have hX : ‖φ₁ u‖ ≤ pmax := by
      exact (φ₁.le_opNorm u).trans (by simpa only [mul_one] using
        (mul_le_mul (hPhi x hx θ s hs).2.1.le hu (norm_nonneg _) hp₀))
    have hV : ‖W₁ θ u‖ ≤ 1 := (W₁ θ).le_opNorm u |>.trans (by
      simpa only [one_mul] using (mul_le_mul (hW₁ θ) hu (norm_nonneg _) zero_le_one))
    have hK : ‖J₁ (φ θ s x) (φ₁ u)‖ ≤ D*pmax := ((J₁ (φ θ s x)).le_opNorm _).trans
      (mul_le_mul (hJ x hx θ s hs).2.2.2.2.1 hX (norm_nonneg _) hd)
    change ‖J (φ θ s x) (W₁ θ u)+J₁ (φ θ s x) (φ₁ u) (W θ x)‖ ≤ _
    calc
      _ ≤ ‖J (φ θ s x) (W₁ θ u)‖ + ‖J₁ (φ θ s x) (φ₁ u) (W θ x)‖ := norm_add_le _ _
      _ ≤ D*1 + (D*pmax)*w := add_le_add
        (((J (φ θ s x)).le_opNorm _).trans
          (mul_le_mul (hJ x hx θ s hs).2.2.2.1 hV (norm_nonneg _) hd))
        (((J₁ (φ θ s x) (φ₁ u)).le_opNorm _).trans
          (mul_le_mul hK (hW x hx θ) (norm_nonneg _) (mul_nonneg hd hp₀)))
      _ = _ := by rw [mul_one]
  obtain ⟨F,DF,hF,hDF,hUniform⟩ := periodicRayProfiles U Z S (fun x θ s ↦ f θ s x)
    (fun x θ s ↦ L θ s x) hContF hContL hInt (fun x hx ↦ ⟨M,hM,hCap x hx⟩)
  have hFInt (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) :
      IntervalIntegrable (fun s ↦ f θ s x) volume 0 1 := by
    have hh : ContinuousOn (fun s ↦ f θ s x) (Icc (0 : ℝ) 1) :=
      (hContF x hx).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨mem_univ _,hs⟩)
    exact (by simpa only [uIcc_of_le zero_le_one] using hh
        : ContinuousOn (fun s ↦ f θ s x) (uIcc (0 : ℝ) 1)).intervalIntegrable
  have hJet (θ : PrescribedPeriodCircle) :=
    prescribedHopfRayJet U Z S p e (W₁ θ) (profiles.mode θ) z z₁ z₂ q₀ J J₁ J₂ hS hp he (hW₁ θ)
      (fun x hx ↦ ⟨hW x hx θ,hZ x hx⟩)
      (fun s hs x hx ↦ ⟨(hJ x hx θ s hs).2.1,(hJ x hx θ s hs).2.2.1,
        (hJ x hx θ s hs).2.2.2.2.1,(hJ x hx θ s hs).2.2.2.2.2⟩)
      (fun x hx ↦ ⟨hFInt x hx θ,hInt x hx θ⟩)
  have hFExact (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) :
      F x θ = prescribedHopfRayPointwise G z q₀ profiles x θ := by
    rw [hF x hx θ,prescribedHopfRayPointwise]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    have he : W θ x = profiles.mode θ+profiles.perturbation x.1.1 θ := by
      change profiles.mode θ+W₁ θ x = _
      rw [hWrep θ x]
    change J (φ θ s x) (W θ x) = _
    rw [(hJ x hx θ s hs').1,he]
  exact tightPrescribedLiteralHopfJointJet X Z G z q₀ ω profiles S E' ψ' F DF hE' hψ' hErep hFExact hUniform
    (fun x hx y hy θ ↦ by rw [hF x hx θ,hF y hy θ,hDF x hx θ]; exact (hJet θ).2 x hx y hy)
    (fun x hx y hy θ ↦ by rw [hDF x hx θ,hDF y hy θ]; exact (hJet θ).1 x hx y hy)


end KrylovAnalysis.FourierDerivativeBounds
