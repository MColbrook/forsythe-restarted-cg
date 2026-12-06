module
public import Krylov.OppositeContract
public import Krylov.CyclicThreshold

/-! # The sharp threshold for equal projections at opposite eigenvalues -/
@[expose] public section
noncomputable section
open Filter Polynomial Matrix
open scoped Topology BigOperators MatrixOrder
namespace ForsytheKrylov.Opposite
open KrylovAnalysis KrylovAnalysis.Cyclic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def hadamard : Blocks 2 E →ₗ[ℝ] E × E where
  toFun v := (v 0+v 1,v 0-v 1)
  map_add' _ _ := by ext <;> simp <;> abel
  map_smul' c v := by ext <;> simp [smul_add,smul_sub]

def inverse (v : E × E) : Blocks 2 E := fun j ↦
  if j=0 then (2:ℝ)⁻¹ • (v.1+v.2) else (2:ℝ)⁻¹ • (v.1-v.2)

theorem right_inverse (v : E × E) : hadamard (inverse v) = v := by
  ext <;> simp [hadamard,inverse] <;> module

theorem left_inverse (v : Blocks 2 E) : inverse (hadamard v) = v := by
  funext j
  have hj : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
  rcases hj j with rfl | rfl <;> simp [hadamard,inverse] <;> module

theorem injective : Function.Injective (hadamard : Blocks 2 E →ₗ[ℝ] E × E) :=
  (show Function.LeftInverse inverse hadamard from left_inverse).injective

theorem intertwines (R : E →ₗ[ℝ] E) (v : Blocks 2 E) :
    hadamard (shift R v) = (R.prodMap (-R)) (hadamard v) := by
  have h : (0:ZMod 2)-1=1 := by decide
  ext <;> simp [hadamard,shift,h,map_add,map_sub] <;> abel

theorem power (R : E →ₗ[ℝ] E) (v : Blocks 2 E) (j : ℕ) :
    hadamard ((shift R ^ j) v) = ((R.prodMap (-R))^j) (hadamard v) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',pow_succ' (R.prodMap (-R)),Module.End.mul_apply,Module.End.mul_apply,intertwines,ih]

theorem split_mass (v : Blocks 2 E) :
    ‖(hadamard v).1‖^2+‖(hadamard v).2‖^2 = 2*blockEnergy v := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  simpa [blockEnergy,hu,hadamard,mul_add] using parallelogram_law_with_norm ℝ (v 0) (v 1)

theorem full_space (R : E →ₗ[ℝ] E) (u y : Blocks 2 E) (s : ℕ) :
    hadamard y ∈ attainable (R.prodMap (-R)) (hadamard u) s ↔ y ∈ attainable (shift R) u s := by
  rw [attainable_iff,attainable_iff]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,injective ?_⟩
    simpa [map_add,map_sum,map_smul,power] using hc
  · rintro ⟨c,rfl⟩
    exact ⟨c,by simp [map_add,map_sum,map_smul,power]⟩

theorem cycle_iff (R : E →ₗ[ℝ] E) (u y : Blocks 2 E) (s : ℕ) :
    isMinimum (attainable (R.prodMap (-R)) (hadamard u) s)
      (fun v ↦ ‖v.1‖^2+‖v.2‖^2) (hadamard y) ↔
    isMinimum (attainable (shift R) u s) blockEnergy y := by
  constructor
  · rintro ⟨hmem,hmin⟩; refine ⟨(full_space ..).mp hmem,?_⟩
    intro v hv; have h := hmin _ ((full_space ..).mpr hv)
    simp only [split_mass] at h; linarith
  · rintro ⟨hmem,hmin⟩; refine ⟨(full_space ..).mpr hmem,?_⟩
    intro v hv
    rw [←right_inverse v] at hv ⊢
    have h := hmin _ ((full_space ..).mp hv)
    simp only [split_mass]; linarith

open OppositeContract (mass unit)
variable {n : ℕ}

theorem unit_transform (v : Blocks 2 (EuclideanResidual.Space n)) :
    unit (hadamard v) = (Real.sqrt 2)⁻¹ • hadamard (CyclicThreshold.unitBlocks v) := by
  rw [unit,show mass (hadamard v) = 2*blockEnergy v from split_mass _,Real.sqrt_mul (by norm_num),
    CyclicThreshold.unitBlocks,map_smul,smul_smul]
  rw [_root_.mul_inv_rev,mul_comm]

theorem convert_run (s : ℕ) (B : HermitianContract.Mat n) (r : ℕ → Blocks 2 (EuclideanResidual.Space n)) :
    OppositeContract.run s (B ^ ((2:ℝ)⁻¹)) (fun k ↦ hadamard (r k)) ↔
      CyclicThreshold.blockRun B 2 s r := by
  have h (k) := cycle_iff (EuclideanResidual.op (CyclicThreshold.root B 2)) (r k) (r (k+1)) s
  constructor
  · intro hr k
    apply (h k).mp
    exact ⟨(attainable_iff ..).mpr (hr k).1,fun z hz ↦ (hr k).2 z ((attainable_iff ..).mp hz)⟩
  · intro hr k
    have hk := (h k).mpr (hr k)
    exact ⟨(attainable_iff ..).mp hk.1,fun z hz ↦ hk.2 z ((attainable_iff ..).mpr hz)⟩

theorem single (u : E) : hadamard (singleBlock (0 : ZMod 2) u) = (u,u) := by
  ext <;> simp [singleBlock,hadamard]

private theorem continuous_forward :
    Continuous (hadamard : Blocks 2 (EuclideanResidual.Space n) →ₗ[ℝ] OppositeContract.Pair n) :=
  LinearMap.continuous_of_finiteDimensional _

private theorem continuous_inverse : Continuous (inverse : OppositeContract.Pair n → Blocks 2 (EuclideanResidual.Space n)) := by
  apply continuous_pi; intro i
  by_cases hi : i=0 <;> simp only [inverse,hi,ite_true,ite_false] <;> fun_prop

theorem oppositeClassification : OppositeContract.Classification := by
  classical
  constructor
  · intro n s hs hs7 B hB u r h0 hr
    let v := fun k ↦ inverse (r k)
    have he k : hadamard (v k) = r k := right_inverse _
    have hv0 : v 0 = singleBlock 0 u := injective (by rw [he,h0,single])
    have hv : CyclicThreshold.blockRun B 2 s v := (convert_run s B v).mp (by simpa only [he] using hr)
    obtain ⟨hshape,_,hstationary⟩ := Cyclic.run (EuclideanResidual.op (CyclicThreshold.root B 2)) u s v hv0 hv
    have hpaired k : r k = (v k 0,v k 0) :=
      (he k).symm.trans ((congrArg hadamard (hshape k)).trans (single _))
    refine ⟨fun k ↦ by rw [hpaired],?_,?_⟩
    · intro hs k; rw [←he k,hstationary (by omega),single]
    · rcases CyclicThreshold.small B hB s (by omega : s < 4*2) u v hv0 hv with ⟨k,hk⟩ | par
      · exact Or.inl ⟨k,by rw [←he k,hk,map_zero]⟩
      · refine Or.inr fun j ↦ ?_
        obtain ⟨w,hw⟩ := par j
        refine ⟨(Real.sqrt 2)⁻¹ • hadamard w,?_⟩
        simpa only [←he,unit_transform,Function.comp_def] using
          (continuous_forward.continuousAt.tendsto.comp hw).const_smul (Real.sqrt 2)⁻¹
  · intro s hs n
    obtain ⟨B,u,v,hB,hv0,hv,hne,hn⟩ := CyclicThreshold.large (d := 2) s hs
    obtain ⟨shape,_,_⟩ := Cyclic.run (EuclideanResidual.op (CyclicThreshold.root B 2)) u s v hv0 hv
    refine ⟨B,u,fun k ↦ hadamard (v k),hB,(congrArg hadamard hv0).trans (single _),(convert_run s B v).mpr hv,
      fun k ↦ ?_,fun k hk ↦ hne k (injective (hk.trans (map_zero hadamard).symm)),?_⟩
    · dsimp only; rw [shape k,single]
    · rintro ⟨z,hz⟩; apply hn
      refine ⟨inverse ((Real.sqrt 2) • z),?_⟩
      have ht := continuous_inverse.continuousAt.tendsto.comp (hz.const_smul (Real.sqrt 2))
      simpa only [Function.comp_def,unit_transform,smul_smul,
        mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),one_smul,left_inverse] using ht

end ForsytheKrylov.Opposite
