module

public import ProofProject.SpectralCompression
public import ProofProject.ThreeStepDynamics

@[expose] public section


/-!
# Compression of restart-three spectral blocks

The restart-independent fiber machinery in `SpectralCompression` also
descends cubic blocks to the finite type of distinct spectral values.  This
file only supplies the degree-three structural layer.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Every weighted scalar sum is preserved by lifting a supported compressed
state.  This is the common aggregation identity used below for the Gram
matrix, cubic orthogonality, and cubic energy. -/
theorem sum_spectralWeight_liftSpectralFibers_mul
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) (g : ℝ → ℝ) :
    (∑ i, spectralWeight
        (liftSpectralFibers lam (spectralFiberDirection lam y) z) i *
          g (lam i)) =
      ∑ t, spectralWeight z t * g (spectralNodeValue t) := by
  rw [← aggregateSpectralWeight_lift hz]
  exact (sum_aggregateSpectralWeight_mul lam
    (spectralWeight
      (liftSpectralFibers lam (spectralFiberDirection lam y) z)) g).symm

/-- The whole finite moment Gram matrix, in any degree, is unchanged by a
supported lift. -/
theorem finiteMomentGram_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) (r : ℕ) :
    finiteMomentGram r lam
        (spectralWeight
          (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      finiteMomentGram r spectralNodeValue (spectralWeight z) := by
  ext j k
  unfold finiteMomentGram
  exact sum_spectralWeight_liftSpectralFibers_mul hz
    (fun x ↦ x ^ ((j : ℕ) + (k : ℕ)))

/-- The weighted norm of any displayed monic polynomial is unchanged by a
supported lift. -/
theorem generalMonicEnergy_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z)
    (r : ℕ) (a : Fin r → ℝ) :
    generalMonicEnergy r lam
        (spectralWeight
          (liftSpectralFibers lam (spectralFiberDirection lam y) z)) a =
      generalMonicEnergy r spectralNodeValue (spectralWeight z) a := by
  unfold generalMonicEnergy
  exact sum_spectralWeight_liftSpectralFibers_mul hz
    (fun x ↦ generalMonicEval r a x ^ 2)

/-- Cubic-energy spelling of the general lift identity. -/
theorem cubicMonicEnergy_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z)
    (a : Fin 3 → ℝ) :
    cubicMonicEnergy lam
        (spectralWeight
          (liftSpectralFibers lam (spectralFiberDirection lam y) z)) a =
      cubicMonicEnergy spectralNodeValue (spectralWeight z) a := by
  simpa [cubicMonicEnergy, generalMonicEnergy] using
    generalMonicEnergy_liftSpectralFibers hz 3 a

/-- Exact restart-three blocks are invariant under a finite reindexing. -/
theorem isThreeStepSpectralBlock_reindex
    {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    {lam y y' : ι → ℝ} (hblock : IsThreeStepSpectralBlock lam y y') :
    IsThreeStepSpectralBlock (lam ∘ e) (y ∘ e) (y' ∘ e) := by
  dsimp [IsThreeStepSpectralBlock] at hblock ⊢
  obtain ⟨a, hyUnit, hGram, ha0, horth, hEnergy, hnext⟩ := hblock
  have hGramEq :
      finiteMomentGram 3 (lam ∘ e) (spectralWeight (y ∘ e)) =
        finiteMomentGram 3 lam (spectralWeight y) := by
    ext j k
    unfold finiteMomentGram
    simpa [spectralWeight, Function.comp_apply] using
      e.sum_comp (fun i ↦
        spectralWeight y i * lam i ^ ((j : ℕ) + (k : ℕ)))
  have hEnergyEq :
      cubicMonicEnergy (lam ∘ e) (spectralWeight (y ∘ e)) a =
        cubicMonicEnergy lam (spectralWeight y) a := by
    unfold cubicMonicEnergy
    simpa [spectralWeight, Function.comp_apply] using
      e.sum_comp (fun i ↦
        spectralWeight y i * generalMonicEval 3 a (lam i) ^ 2)
  refine ⟨a, ?_, ?_, ha0, ?_, ?_, ?_⟩
  · simpa [Function.comp_apply] using e.sum_comp (fun i ↦ y i ^ 2) |>.trans hyUnit
  · rw [hGramEq]
    exact hGram
  · intro j
    have hj := e.sum_comp (fun i ↦
      spectralWeight y i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ))
    simpa [spectralWeight, Function.comp_apply] using hj.trans (horth j)
  · rw [hEnergyEq]
    exact hEnergy
  · intro j
    rw [hEnergyEq]
    simpa [Function.comp_apply] using hnext (e j)

/-- Reindex every block of an exact restart-three orbit. -/
theorem threeStepSpectralOrbit_reindex
    {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∀ k, IsThreeStepSpectralBlock (lam ∘ e)
      (y k ∘ e) (y (k + 1) ∘ e) := by
  intro k
  exact isThreeStepSpectralBlock_reindex e (hblock k)

/-- Nonzero original coordinates give a nonzero signed compressed coordinate
on every distinct spectral node. -/
theorem compressSignedSpectral_ne_zero
    {lam y₀ y : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y)
    (hy₀ : ∀ i, y₀ i ≠ 0) (hynonzero : ∀ i, y i ≠ 0) :
    ∀ t, compressSignedSpectral lam y₀ y t ≠ 0 := by
  obtain ⟨m, hm, hcomp⟩ := compressSignedSpectral_eq_mul_amplitude hy
  intro t
  rcases t.property with ⟨i, hi⟩
  have hnode : spectralNodeOf lam i = t := Subtype.ext hi
  rw [hcomp t]
  apply mul_ne_zero
  · intro hmt
    apply hynonzero i
    rw [hm i, hnode, hmt, zero_mul]
  · intro hamp
    apply hy₀ i
    apply coordinate_eq_zero_of_fiberSqMass_eq_zero
    rw [hnode, ← compressedSpectralAmplitude_sq]
    simp [hamp]

/-- An exact restart-three block descends to the same cubic block on distinct
spectral nodes and preserves the fixed line in every original eigenspace. -/
theorem compressSignedSpectral_threeStepBlock
    {lam y₀ y y' : ι → ℝ}
    (hy : IsFiberwiseMultiple lam y₀ y)
    (hblock : IsThreeStepSpectralBlock lam y y') :
    IsThreeStepSpectralBlock spectralNodeValue
        (compressSignedSpectral lam y₀ y)
        (compressSignedSpectral lam y₀ y') ∧
      IsFiberwiseMultiple lam y₀ y' := by
  let z := compressSignedSpectral lam y₀ y
  let z' := compressSignedSpectral lam y₀ y'
  let direction := spectralFiberDirection lam y₀
  have hzSupport : SupportedOnInitialSpectralFibers lam y₀ z :=
    compressSignedSpectral_supported hy
  have hyLift : liftSpectralFibers lam direction z = y :=
    lift_compressSignedSpectral hy
  dsimp [IsThreeStepSpectralBlock] at hblock
  obtain ⟨a, hyUnit, hGram, ha0, horth, hEnergy, hnext⟩ := hblock
  let H := cubicMonicEnergy lam (spectralWeight y) a
  let g : SpectralNode lam → ℝ := fun t ↦
    -(generalMonicEval 3 a (spectralNodeValue t)) / Real.sqrt H
  have hnextMul : ∀ i, y' i = g (spectralNodeOf lam i) * y i := by
    intro i
    rw [hnext i]
    dsimp [g, H]
    ring
  have hcompressedMul := compressSignedSpectral_mul hy g hnextMul
  have hGramEq :
      finiteMomentGram 3 lam (spectralWeight y) =
        finiteMomentGram 3 spectralNodeValue (spectralWeight z) := by
    rw [← hyLift]
    exact finiteMomentGram_liftSpectralFibers hzSupport 3
  have horthEq (j : Fin 3) :
      (∑ i, spectralWeight y i * generalMonicEval 3 a (lam i) *
          lam i ^ (j : ℕ)) =
        ∑ t, spectralWeight z t *
          generalMonicEval 3 a (spectralNodeValue t) *
          spectralNodeValue t ^ (j : ℕ) := by
    rw [← hyLift]
    simpa [direction, mul_assoc] using
      (sum_spectralWeight_liftSpectralFibers_mul hzSupport
        (fun x ↦ generalMonicEval 3 a x * x ^ (j : ℕ)))
  have hEnergyEq :
      cubicMonicEnergy lam (spectralWeight y) a =
        cubicMonicEnergy spectralNodeValue (spectralWeight z) a := by
    rw [← hyLift]
    exact cubicMonicEnergy_liftSpectralFibers hzSupport a
  refine ⟨?_, hcompressedMul.1⟩
  dsimp [IsThreeStepSpectralBlock]
  refine ⟨a, ?_, ?_, ha0, ?_, ?_, ?_⟩
  · rw [← sum_sq_liftSpectralFibers hzSupport, hyLift]
    exact hyUnit
  · rw [← hGramEq]
    exact hGram
  · intro j
    rw [← horthEq j]
    exact horth j
  · rw [← hEnergyEq]
    exact hEnergy
  · intro t
    change z' t =
      -(generalMonicEval 3 a (spectralNodeValue t) * z t) /
        Real.sqrt (cubicMonicEnergy spectralNodeValue (spectralWeight z) a)
    rw [show z' t = g t * z t by
      simpa [z, z'] using hcompressedMul.2 t]
    dsimp [g, H]
    rw [hEnergyEq]
    ring

/-- Compress an entire restart-three signed spectral orbit to distinct nodes.
The last conjunct is the exact lift identity at every time. -/
theorem threeStepSpectralOrbit_compression
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    let z : ℕ → SpectralNode lam → ℝ :=
      fun k ↦ compressSignedSpectral lam (y 0) (y k)
    (∀ k, IsFiberwiseMultiple lam (y 0) (y k)) ∧
      (∀ k, IsThreeStepSpectralBlock spectralNodeValue (z k) (z (k + 1))) ∧
      ∀ k, liftSpectralFibers lam (spectralFiberDirection lam (y 0)) (z k) =
        y k := by
  dsimp only
  have hmultiple : ∀ k, IsFiberwiseMultiple lam (y 0) (y k) := by
    intro k
    induction k with
    | zero => exact isFiberwiseMultiple_self lam (y 0)
    | succ k ih =>
        have hstep := compressSignedSpectral_threeStepBlock ih (hblock k)
        simpa [Nat.succ_eq_add_one] using hstep.2
  refine ⟨hmultiple, ?_, ?_⟩
  · intro k
    exact (compressSignedSpectral_threeStepBlock (hmultiple k) (hblock k)).1
  · intro k
    exact lift_compressSignedSpectral (hmultiple k)

end

end ProofProject
