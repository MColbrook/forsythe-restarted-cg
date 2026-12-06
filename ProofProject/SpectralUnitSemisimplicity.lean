module

public import ProofProject.SpectralLeadingCharacteristicIdentification
public import ProofProject.SpectralHopfBaseFactorization
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section


/-!
# Semisimplicity of the repeated unit block

The arbitrary-restart source Jacobian has a repeated factor at eigenvalue
one. Its explicit block form contains a visibly large eigenspace: the
factor-normal vectors killed by the two external rows. Rank-nullity gives
dimension at least `r-3`, exactly the algebraic multiplicity forced by the
characteristic factorization. Hence the full unit primary space is already
the ordinary eigenspace.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fixed coordinate permutation, regarded as a linear
equivalence from block coordinates to the source's flat coordinates. -/
def spectralBlockFlattenLinearEquiv
    {r : ℕ} (hr : 1 ≤ r) :
    ((((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) ≃ₗ[ℝ]
      (Fin (r + 3) → ℝ)) :=
  LinearEquiv.funCongrLeft ℝ ℝ (spectralBlockStateEquiv hr).symm

@[simp] theorem spectralBlockFlattenLinearEquiv_apply
    {r : ℕ} (hr : 1 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    spectralBlockFlattenLinearEquiv hr x =
      spectralBlockFlatten hr x := rfl

/-- Flattening intertwines a flat matrix with its fixed reindexing. -/
theorem spectralBlockFlattenLinearEquiv_toLin_reindex
    {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    M.toLin' (spectralBlockFlattenLinearEquiv hr x) =
      spectralBlockFlattenLinearEquiv hr
        ((spectralBlockReindexMatrix hr M).toLin' x) := by
  let e := spectralBlockFlattenLinearEquiv hr
  have h := congrArg (fun L : Module.End ℝ
      (((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) ↦ L x)
    (Matrix.toLin'_reindex
      (spectralBlockStateEquiv hr).symm
      (spectralBlockStateEquiv hr).symm M)
  change M.toLin' (e x) = e
    ((spectralBlockReindexMatrix hr M).toLin' x)
  calc
    M.toLin' (e x) = e (e.symm (M.toLin' (e x))) := by simp
    _ = e ((spectralBlockReindexMatrix hr M).toLin' x) := by
      apply congrArg e
      simpa [e, spectralBlockReindexMatrix,
        spectralBlockFlattenLinearEquiv,
        LinearMap.comp_apply] using h.symm

/-- The two-row map controlling the neutral factor-normal directions. -/
def spectralGenericNeutralConstraint (D : Fin 2 → ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun B h := ∑ i, D h i * B i
  map_add' := by
    intro B C
    funext h
    simp only [Pi.add_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  map_smul' := by
    intro c B
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

/-- Insert a factor-normal vector into the full generic block state. -/
def spectralGenericNeutralEmbed :
    (ι → ℝ) →ₗ[ℝ] (((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) where
  toFun B
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr i) => B i
    | Sum.inr _ => 0
  map_add' := by
    intro B C
    funext i
    rcases i with (i | i) | i <;> simp
  map_smul' := by
    intro c B
    funext i
    rcases i with (i | i) | i <;> simp

theorem spectralGenericNeutralEmbed_injective :
    Function.Injective (spectralGenericNeutralEmbed (ι := ι)) := by
  intro B C h
  funext i
  have hi := congrFun h (Sum.inl (Sum.inr i))
  exact hi

/-- Every factor-normal vector satisfying the two external constraints is
an eigenvector with eigenvalue one. -/
theorem spectralGenericNeutralEmbed_mem_oneEigenspace
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (B : ι → ℝ)
    (hB : spectralGenericNeutralConstraint D B = 0) :
    spectralGenericNeutralEmbed B ∈ Module.End.eigenspace
      (spectralGenericBlockJacobian k p q ac W ell D).toLin' 1 := by
  rw [Module.End.mem_eigenspace_iff]
  funext i
  rcases i with (i | i) | i
  · fin_cases i
    simp [spectralGenericBlockJacobian,
      spectralGenericJ11, spectralGenericJ12,
      spectralGenericNeutralEmbed, Matrix.mulVec, dotProduct]
  · simp [spectralGenericBlockJacobian,
      spectralGenericJ11, spectralGenericJ12,
      spectralGenericNeutralEmbed, Matrix.mulVec, dotProduct]
  · have hB0 := congrFun hB 0
    have hB1 := congrFun hB 1
    have hentry (j : Fin 3) (x : ι) :
        spectralGenericBlockJacobian k p q ac W ell D
            (Sum.inr j) (Sum.inl (Sum.inr x)) =
          spectralGenericJ21 p D j (Sum.inr x) := by
      rw [spectralGenericBlockJacobian, Matrix.fromBlocks_apply₂₁]
    fin_cases i <;>
      simp [Matrix.toLin'_apply, hentry,
        spectralGenericJ21,
        spectralGenericNeutralEmbed,
        spectralGenericNeutralConstraint,
        Matrix.mulVec, dotProduct] at hB0 hB1 ⊢
    · exact hB0
    · exact hB1

/-- The neutral kernel embeds linearly in the ordinary unit eigenspace. -/
def spectralGenericNeutralEigenspaceMap
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) :
    LinearMap.ker (spectralGenericNeutralConstraint D) →ₗ[ℝ]
      Module.End.eigenspace
        (spectralGenericBlockJacobian k p q ac W ell D).toLin' 1 where
  toFun B := ⟨spectralGenericNeutralEmbed B.1,
    spectralGenericNeutralEmbed_mem_oneEigenspace
      k p q ac W ell D B.1 B.2⟩
  map_add' B C := by
    apply Subtype.ext
    exact (spectralGenericNeutralEmbed (ι := ι)).map_add B.1 C.1
  map_smul' c B := by
    apply Subtype.ext
    exact (spectralGenericNeutralEmbed (ι := ι)).map_smul c B.1

theorem spectralGenericNeutralEigenspaceMap_injective
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) :
    Function.Injective
      (spectralGenericNeutralEigenspaceMap k p q ac W ell D) := by
  intro B C h
  apply Subtype.ext
  apply spectralGenericNeutralEmbed_injective
  exact congrArg Subtype.val h

/-- The visible neutral block supplies at least `card ι - 2` independent
ordinary eigenvectors at eigenvalue one. -/
theorem spectralGeneric_oneEigenspace_finrank_lower
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) :
    Fintype.card ι - 2 ≤ Module.finrank ℝ
      (Module.End.eigenspace
        (spectralGenericBlockJacobian k p q ac W ell D).toLin' 1) := by
  let constraint := spectralGenericNeutralConstraint D
  have hrange : Module.finrank ℝ (LinearMap.range constraint) ≤ 2 := by
    calc
      Module.finrank ℝ (LinearMap.range constraint) ≤
          Module.finrank ℝ (Fin 2 → ℝ) := (LinearMap.range constraint).finrank_le
      _ = 2 := by simp
  have hrank := LinearMap.finrank_range_add_finrank_ker constraint
  have hker : Fintype.card ι - 2 ≤
      Module.finrank ℝ (LinearMap.ker constraint) := by
    have hdim : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
    omega
  exact hker.trans
    (LinearMap.finrank_le_finrank_of_injective
      (spectralGenericNeutralEigenspaceMap_injective k p q ac W ell D))

/-- At the retained Hopf point the explicit block is exactly the
fixed permutation Jacobian. -/
theorem SpectralElevatableHopfConfiguration.blockReindex_hopfBase_eq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralBlockReindexMatrix
        (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
        source.hopfFamily.linearData.linearization =
      spectralLeadingBlockJacobian source source.parameter := by
  have h :=
    (spectralBlockReindex_hopfLinearization_eventuallyEq_leading source).self_of_nhds
  simpa [source.hopfCharacteristic.linearization_zero] using h

/-- The visible neutral vectors, flattened back to the source ordering,
embed Jacobian's ordinary unit eigenspace. -/
def SpectralElevatableHopfConfiguration.oneEigenspaceMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    LinearMap.ker (spectralGenericNeutralConstraint
      (spectralLeadingD source source.parameter)) →ₗ[ℝ]
      Module.End.eigenspace
        source.hopfFamily.linearData.linearization.toLin' 1 where
  toFun B := ⟨spectralBlockFlattenLinearEquiv
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (spectralGenericNeutralEmbed B.1), by
    let hr := Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two
    let v := spectralGenericNeutralEmbed B.1
    have hv : v ∈ Module.End.eigenspace
        (spectralLeadingBlockJacobian source source.parameter).toLin' 1 :=
      spectralGenericNeutralEmbed_mem_oneEigenspace
        (spectralLeadingKappa source source.parameter)
        (spectralLeadingP source source.parameter)
        (spectralLeadingQ source source.parameter)
        (spectralLeadingWeightedNormal source source.parameter)
        (spectralLeadingWeightedTangent source source.parameter)
        (spectralLeadingEll source source.parameter)
        (spectralLeadingD source source.parameter) B.1 B.2
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [spectralBlockFlattenLinearEquiv_toLin_reindex]
    rw [source.blockReindex_hopfBase_eq_leading]
    exact congrArg (spectralBlockFlattenLinearEquiv hr) hv⟩
  map_add' B C := by
    apply Subtype.ext
    change spectralBlockFlattenLinearEquiv
        (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
        (spectralGenericNeutralEmbed (B.1 + C.1)) = _
    rw [(spectralGenericNeutralEmbed (ι := Fin (r - 1))).map_add]
    exact (spectralBlockFlattenLinearEquiv
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)).map_add _ _
  map_smul' c B := by
    apply Subtype.ext
    change spectralBlockFlattenLinearEquiv
        (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
        (spectralGenericNeutralEmbed (c • B.1)) = _
    rw [(spectralGenericNeutralEmbed (ι := Fin (r - 1))).map_smul]
    exact (spectralBlockFlattenLinearEquiv
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)).map_smul _ _

theorem SpectralElevatableHopfConfiguration.oneEigenspaceMap_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Function.Injective source.oneEigenspaceMap := by
  intro B C h
  apply Subtype.ext
  apply spectralGenericNeutralEmbed_injective
  apply (spectralBlockFlattenLinearEquiv
    (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)).injective
  exact congrArg Subtype.val h

/-- The source Jacobian therefore has at least `r-3` independent ordinary
unit eigenvectors. -/
theorem SpectralElevatableHopfConfiguration.oneEigenspace_finrank_lower
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    r - 3 ≤ Module.finrank ℝ
      (Module.End.eigenspace
        source.hopfFamily.linearData.linearization.toLin' 1) := by
  let constraint := spectralGenericNeutralConstraint
    (spectralLeadingD source source.parameter)
  have hrange : Module.finrank ℝ (LinearMap.range constraint) ≤ 2 := by
    calc
      Module.finrank ℝ (LinearMap.range constraint) ≤
          Module.finrank ℝ (Fin 2 → ℝ) := (LinearMap.range constraint).finrank_le
      _ = 2 := by simp
  have hrank := LinearMap.finrank_range_add_finrank_ker constraint
  have hcard : Fintype.card (Fin (r - 1)) = r - 1 := by simp
  have hker : r - 3 ≤ Module.finrank ℝ (LinearMap.ker constraint) := by
    have hdim : Module.finrank ℝ (Fin (r - 1) → ℝ) = r - 1 := by simp
    omega
  exact hker.trans
    (LinearMap.finrank_le_finrank_of_injective source.oneEigenspaceMap_injective)

/-- The algebraic multiplicity of the source's unit eigenvalue is exactly
the exponent displayed by the source characteristic factorization. -/
theorem SpectralElevatableHopfConfiguration.one_rootMultiplicity
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.hopfFamily.linearData.linearization.toLin'.charpoly.rootMultiplicity 1 =
      r - 3 := by
  let A := source.hopfFamily.linearData.linearization.toLin'
  let omega := source.hopfFamily.linearData.frequency
  let Q : ℝ[X] := (X + C 1) * (X - C 2) *
    ((X ^ 2 + C (omega ^ 2)) * ((X - C 1) ^ 2 + C (omega ^ 2)))
  have hchar : A.charpoly = (X - C 1) ^ (r - 3) * Q := by
    rw [Matrix.charpoly_toLin', source.hopfBase_charpoly_factorization]
    dsimp [Q, omega]
    ring
  have hQeval : Q.eval 1 ≠ 0 := by
    have homega : omega ≠ 0 := source.hopfFamily.linearData.frequency_pos.ne'
    have heq : Q.eval 1 = -2 * (1 + omega ^ 2) * omega ^ 2 := by
      simp [Q]
      ring
    rw [heq]
    exact mul_ne_zero (by positivity) (pow_ne_zero 2 homega)
  have hQroot : Q.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      simpa [Polynomial.IsRoot.def] using hQeval)
  have hprod : (X - C 1 : ℝ[X]) ^ (r - 3) * Q ≠ 0 := by
    rw [← hchar]
    exact (LinearMap.charpoly_monic A).ne_zero
  rw [hchar, Polynomial.rootMultiplicity_mul hprod,
    Polynomial.rootMultiplicity_X_sub_C_pow, hQroot, add_zero]

/-- Geometric and algebraic multiplicity agree at the repeated unit
factor. -/
theorem SpectralElevatableHopfConfiguration.oneEigenspace_finrank
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Module.finrank ℝ (Module.End.eigenspace
      source.hopfFamily.linearData.linearization.toLin' 1) = r - 3 := by
  apply Nat.le_antisymm
  · have h := source.hopfFamily.linearData.linearization.toLin'.finrank_eigenspace_le 1
    rw [source.one_rootMultiplicity] at h
    exact h
  · exact source.oneEigenspace_finrank_lower

/-- The repeated unit primary component is semisimple: its entire
generalized eigenspace is already the ordinary eigenspace. -/
theorem SpectralElevatableHopfConfiguration.oneEigenspace_eq_genEigenspace
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Module.End.eigenspace source.hopfFamily.linearData.linearization.toLin' 1 =
      Module.End.genEigenspace source.hopfFamily.linearData.linearization.toLin'
        1 (r - 3 : ℕ) := by
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  have hpos : 0 < r - 3 := by
    have hr := source.restart_ge_four
    omega
  apply Submodule.eq_of_le_of_finrank_eq (Module.End.eigenspace_le_genEigenspace hpos)
  apply Nat.le_antisymm
  · exact Submodule.finrank_mono (Module.End.eigenspace_le_genEigenspace hpos)
  · calc
      Module.finrank ℝ (Module.End.genEigenspace A 1 (r - 3 : ℕ)) ≤
          A.charpoly.rootMultiplicity 1 := A.finrank_genEigenspace_le 1 (r - 3)
      _ = r - 3 := source.one_rootMultiplicity
      _ = Module.finrank ℝ (Module.End.eigenspace A 1) :=
        source.oneEigenspace_finrank.symm

/-- Operational form of unit semisimplicity used by the source spectral
projection: annihilation by the repeated primary factor already forces
the exact unit-eigenvector equation. -/
theorem SpectralElevatableHopfConfiguration.eq_self_of_onePrimaryFactor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : Fin (r + 3) → ℝ)
    (hx : aeval source.hopfFamily.linearData.linearization.toLin'
      ((X - C (1 : ℝ)) ^ (r - 3)) x = 0) :
    source.hopfFamily.linearData.linearization.toLin' x = x := by
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  have hxgen : x ∈ Module.End.genEigenspace A 1 (r - 3 : ℕ) := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    simpa only [map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using hx
  rw [← source.oneEigenspace_eq_genEigenspace] at hxgen
  exact (Module.End.mem_eigenspace_iff.mp hxgen).trans (one_smul ℝ x)

end

end ProofProject
