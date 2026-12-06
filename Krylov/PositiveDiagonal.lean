module
public import Krylov.PositiveComplexContract
public import Krylov.RealSystems
import Krylov.MatrixOperator

/-! Real diagonal witnesses in complex affine Krylov spaces. The energy
of a complex error splits into the energies of its real and imaginary parts. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveDiagonal
open Matrix ClassificationTarget PositiveComplexContract RealSystems
open scoped BigOperators Topology
variable {n s : ℕ}

private theorem cast_inverse (A : HermitianContract.Mat n) (hA : A.PosDef) :
    (cm A)⁻¹ = cm A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  let f := Complex.ofRealHom.mapMatrix (m := Fin n)
  change f A⁻¹ * f A = 1
  rw [← map_mul,Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det A |>.mp hA.isUnit),map_one]

private theorem cast_diagonal (d : Fin n → ℝ) :
    cm (Matrix.diagonal d) = Matrix.diagonal (lift d) := by
  ext i j
  by_cases h : i=j <;> simp [h,cm,lift]

private theorem complex_energy (d b : Fin n → ℝ) (hA : (Matrix.diagonal d).PosDef)
    (z : CVec n) :
    let A := Matrix.diagonal d
    let y := A⁻¹.mulVec b
    energyError (cm A) (lift b) z =
      Real.sqrt (∑ i, d i * ((y i-(z i).re)^2+(z i).im^2)) := by
  dsimp only
  let e := lift ((Matrix.diagonal d)⁻¹.mulVec b) - z
  unfold energyError
  rw [cast_inverse _ hA,cast_mulVec]
  change Real.sqrt (inner ℂ (MatrixOperator.embed e)
    (MatrixOperator.embed ((cm (Matrix.diagonal d)).mulVec e))).re = _
  rw [MatrixOperator.inner_embed,Complex.re_sum,cast_diagonal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [e,Matrix.mulVec_diagonal,Complex.mul_re,Complex.mul_im,lift]
  ring

private theorem real_energy (d b z : Fin n → ℝ) :
    let A := Matrix.diagonal d
    let y := A⁻¹.mulVec b
    HermitianContract.errorLength A b z =
      Real.sqrt (∑ i, d i * (y i-z i)^2) := by
  dsimp [HermitianContract.errorLength,dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec_diagonal,Pi.sub_apply]
  ring

private theorem cgRun_lift (d b x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (hA : (Matrix.diagonal d).PosDef)
    (hr : HermitianContract.run s (Matrix.diagonal d) b x₀ x
      (HermitianContract.errorLength (Matrix.diagonal d) b)) :
    cgRun s (cm (Matrix.diagonal d)) (lift b) (fun k => lift (x k)) := by
  let A := Matrix.diagonal d
  intro k hn
  rw [cast_res] at hn
  have hne : HermitianContract.res A b (x k) ≠ 0 := by
    intro h
    exact hn (by rw [h]; rfl)
  obtain ⟨⟨a,ha⟩,hmin,_⟩ := hr.2 k hne
  dsimp only
  constructor
  · refine ⟨fun j => (a j : ℂ),?_⟩
    rw [ha,cast_res]
    funext i
    simp only [power,cast_mulVec]
    simp [lift,Finset.sum_apply]
  · rintro z ⟨c,hc⟩
    have hspace : part z ∈ HermitianContract.space s A (HermitianContract.res A b (x k)) (x k) := by
      refine ⟨fun j => (c j).re,?_⟩
      rw [hc,cast_res]
      funext i
      simp only [power,cast_mulVec]
      simp [A,part,lift,Finset.sum_apply,Complex.mul_re]
    calc
      _ = HermitianContract.errorLength A b (x (k+1)) := by
        change energyError (cm (Matrix.diagonal d)) _ _ =
          HermitianContract.errorLength (Matrix.diagonal d) _ _
        rw [complex_energy d b hA,real_energy]
        simp [lift]
      _ ≤ HermitianContract.errorLength A b (part z) := hmin _ hspace
      _ ≤ _ := by
        rw [complex_energy d b hA]
        change HermitianContract.errorLength (Matrix.diagonal d) _ _ ≤ _
        rw [real_energy]
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
          (Matrix.posDef_diagonal_iff.mp hA i).le

/-- For each method, the order-`n` real diagonal example is still a
counterexample when the competitors range over the full complex Krylov space. -/
theorem witness (s n : ℕ) (hs : 4 ≤ s) (hn : s+4 ≤ n) (euclidean : Bool) :
    DiagonalWitness s n euclidean := by
  obtain ⟨A,hd,hA,h⟩ := Hermitian.positiveWitness s n hs hn
  obtain ⟨b,x₀,x,hr,hinf,hbad⟩ := h euclidean
  let d := A.diag
  have hdiag : Matrix.diagonal d = A := hd.diagonal_diag
  have hdpos : (Matrix.diagonal d).PosDef := hdiag.symm ▸ hA
  refine ⟨d,lift b,fun k => lift (x k),Matrix.posDef_diagonal_iff.mp hdpos,
    fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · change methodRun euclidean s (Matrix.diagonal (lift d)) _ _
    rw [← cast_diagonal]
    cases euclidean with
    | true => rw [hdiag]; exact RealSystems.run _ _ _ _ hr
    | false =>
      apply cgRun_lift d b x₀ x hdpos
      rw [hdiag]
      exact hr
  · change badEven (fun k => residual (Matrix.diagonal (lift d)) (lift b) (lift (x k)))
    rw [← cast_diagonal,hdiag]
    refine ⟨fun k hk => hinf k ?_,?_⟩
    · change residual (cm A) (lift b) (lift (x k)) = 0 at hk
      rw [cast_res] at hk
      exact congrArg part hk
    · rintro ⟨v,hv⟩
      apply hbad
      refine ⟨part v,converges.mpr ?_⟩
      simpa only [Function.comp_def,cast_direction,part_lift] using
        continuous_part.continuousAt.tendsto.comp hv

#print axioms witness
end ForsytheKrylov.PositiveDiagonal
