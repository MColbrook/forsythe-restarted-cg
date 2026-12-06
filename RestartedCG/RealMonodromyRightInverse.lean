module

public import RestartedCG.RealMonodromyRightInverseStatement
public import RestartedCG.ComplexMonodromyBounds
public import RestartedCG.ShadowingGreenOperator

@[expose] public section


namespace ForsytheCG

open RestartedCG
open scoped ENNReal Matrix

private noncomputable def sequenceMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    ShadowingSequence E →L[ℝ] ShadowingSequence F := by
  let v (z : ShadowingSequence E) (j : ℕ) := A (z j)
  have hBound (z : ShadowingSequence E) (j : ℕ) : ‖v z j‖ ≤ ‖A‖ * ‖z‖ :=
    (A.le_opNorm (z j)).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero z j) (norm_nonneg A))
  let a (z : ShadowingSequence E) : ShadowingSequence F :=
    ⟨v z, memℓp_infty ⟨‖A‖ * ‖z‖, by
      rintro _ ⟨j, rfl⟩
      exact hBound z j⟩⟩
  let lin : ShadowingSequence E →ₗ[ℝ] ShadowingSequence F :=
    { toFun := a
      map_add' := fun z w ↦ by
        apply lp.ext
        funext j
        change A (z j + w j) = A (z j) + A (w j)
        exact map_add _ _ _
      map_smul' := fun c z ↦ by
        apply lp.ext
        funext j
        change A (c • z j) = c • A (z j)
        exact map_smul _ _ _ }
  exact lin.mkContinuous ‖A‖ (fun z ↦ lp.norm_le_of_forall_le' _ (hBound z))

private theorem sequenceMap_coordinate {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (ρ : ℝ) (z : ShadowingSequence E) (j : ℕ) :
    shadowingCoordinate ρ (sequenceMap A z) j = A (shadowingCoordinate ρ z j) := by
  change ρ ^ j • A (z j) = A (ρ ^ j • z j)
  exact (map_smul _ _ _).symm

private theorem restrictPow {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] (A : Z →L[ℂ] Z) (n : ℕ) (x : Z) :
    ((A.restrictScalars ℝ) ^ n) x = (A ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change A (((A.restrictScalars ℝ) ^ n) x) = A ((A ^ n) x)
    rw [ih]

theorem realMonodromyRightInverse : RealMonodromyRightInverse := by
  intro E _ _ _ _ L α hα hα1
  let d := Module.finrank ℝ E
  let X := Fin d → ℝ
  let Z := Fin d → ℂ
  let e : E ≃L[ℝ] X := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let L₀ : X →ₗ[ℝ] X := e.toLinearEquiv.toLinearMap.comp
    (L.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' L₀
  let Lc : Z →L[ℂ] Z := LinearMap.toContinuousLinearMap (M.map (fun a : ℝ ↦ (a : ℂ))).mulVecLin
  let Re : Z →L[ℝ] X := LinearMap.toContinuousLinearMap (LinearMap.pi
    (fun i : Fin d ↦ Complex.reCLM.toLinearMap.comp (LinearMap.proj i)))
  let I : X →L[ℝ] Z := LinearMap.toContinuousLinearMap (LinearMap.pi
    (fun i : Fin d ↦ Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i)))
  let i : E →L[ℝ] Z := I.comp e.toContinuousLinearMap
  let r : Z →L[ℝ] E := e.symm.toContinuousLinearMap.comp Re
  let Lr : Z →L[ℝ] Z := Lc.restrictScalars ℝ
  have hri (x : E) : r (i x) = x := by
    change e.symm (fun j : Fin d ↦ ((e x j : ℝ) : ℂ).re) = x
    simpa only [Complex.ofReal_re] using e.symm_apply_apply x
  have hM (x : X) : M.mulVec x = L₀ x := by
    change Matrix.toLin' (LinearMap.toMatrix' L₀) x = L₀ x
    rw [Matrix.toLin'_toMatrix']
  have hRe (z : Z) : Re (Lc z) = L₀ (Re z) := by
    rw [← hM]
    funext j
    change (((M.map (fun a : ℝ ↦ (a : ℂ))).mulVec z) j).re =
      (M.mulVec (fun k : Fin d ↦ (z k).re)) j
    simp [Matrix.mulVec, dotProduct, Complex.mul_re]
  have hrl (z : Z) : r (Lr z) = L (r z) := by
    change e.symm (Re (Lc z)) = L (e.symm (Re z))
    rw [hRe]
    change e.symm (e (L (e.symm (Re z)))) = _
    exact e.symm_apply_apply _
  obtain ⟨P, Q, U, ρ, θ, C, hαρ, hρ1, hθ, hθ1, hC,
    hPQ, hQQ, hLU, hQU, hP, hU⟩ := complexMonodromyBounds Z Lc α hα hα1
  have hρ := hα.trans_lt hαρ
  obtain ⟨Kc, _, hRight⟩ := shadowingGreenOperator Z Lr
    (P.restrictScalars ℝ) (Q.restrictScalars ℝ) (U.restrictScalars ℝ) ρ θ C
    hρ hρ1 hθ hθ1 hC hPQ hQQ hLU hQU
    (fun n x ↦ by
      change ‖((Lc.restrictScalars ℝ) ^ n) (P x)‖ ≤ _
      rw [restrictPow]
      exact hP n x)
    (fun n x ↦ by
      change ‖((U.restrictScalars ℝ) ^ (n + 1)) (Q x)‖ ≤ _
      rw [restrictPow]
      exact hU n x)
  let K := (sequenceMap r).comp (Kc.comp (sequenceMap i))
  refine ⟨ρ, K, hαρ, hρ1, ?_⟩
  have hK (f : ShadowingSequence E) (j : ℕ) :
      shadowingCoordinate ρ (K f) j =
        r (shadowingCoordinate ρ (Kc (sequenceMap i f)) j) :=
    sequenceMap_coordinate r ρ _ j
  intro f j
  have h := congrArg r (hRight (sequenceMap i f) j)
  simpa only [map_sub, hrl, sequenceMap_coordinate, hri, hK] using h

private theorem sequenceMap_norm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) :
    ‖sequenceMap A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro f
  refine lp.norm_le_of_forall_le' _ (fun j ↦ ?_)
  change ‖A (f j)‖ ≤ ‖A‖ * ‖f‖
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f j) (norm_nonneg A))

theorem shadowingRightInverseConjugacy : ShadowingRightInverseConjugacy := by
  intro E _ _ A B L₀ L ρ K₀ hAB hComm hRight
  let kA := sequenceMap A
  let kB := sequenceMap B
  let K := kA.comp (K₀.comp kB)
  refine ⟨K, ?_, ?_⟩
  · calc
      ‖K‖ ≤ ‖kA‖ * ‖K₀.comp kB‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ * (‖K₀‖ * ‖B‖) := by
        apply mul_le_mul (sequenceMap_norm A) _ (norm_nonneg _) (norm_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (sequenceMap_norm B) (norm_nonneg K₀))
      _ = ‖A‖ * ‖K₀‖ * ‖B‖ := (mul_assoc _ _ _).symm
  · have hK (f : ShadowingSequence E) (j : ℕ) :
        shadowingCoordinate ρ (K f) j = A (shadowingCoordinate ρ (K₀ (kB f)) j) :=
      sequenceMap_coordinate A ρ _ j
    intro f j
    have h := congrArg A (hRight (kB f) j)
    simpa only [map_sub, hComm, kB, sequenceMap_coordinate, hAB, hK] using h

end ForsytheCG
