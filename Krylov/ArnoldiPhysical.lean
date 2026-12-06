module
public import Krylov.ArnoldiCompress
public import Krylov.ArnoldiSymmetricContract
public import ProofProject.Spectral

/-! # Symmetric Arnoldi in the original matrix coordinates -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject
open scoped Topology BigOperators
namespace ForsytheKrylov.Arnoldi
open ArnoldiSymmetricContract (act length)
open Hermitian (energy)
variable {n s : ℕ}

theorem norm_real (v : RealVector n) : length v = euclideanNorm v := by
  simp [length,euclideanNorm,dotProduct,pow_two]

theorem spectral_action {A : RealMatrix n} (hA : A.IsHermitian) (P : ℝ[X]) (v : RealVector n)
    (i : Fin n) : spectralCoords hA (act A P v) i = P.eval (hA.eigenvalues i)*spectralCoords hA v i := by
  change spectralCoordsLinear hA (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j • (A^j).mulVec v) i = _
  rw [map_sum,P.eval_eq_sum_range' (Nat.lt_succ_self _) _,Finset.sum_mul,Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [map_smul]; change _ * spectralCoords hA ((A^j).mulVec v) i = _
  rw [spectralCoords_pow_mulVec]; ring

theorem length_action {A : RealMatrix n} (hA : A.IsHermitian) (P : ℝ[X]) (v : RealVector n) :
    length (act A P v) = Real.sqrt (energy hA.eigenvalues (fun i ↦ spectralCoords hA v i^2) P) := by
  rw [norm_real,←euclideanNorm_spectralCoords hA]
  unfold euclideanNorm dotProduct energy
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [spectral_action]; ring

theorem from_matrix {A : RealMatrix n} {v : ℕ → RealVector n} {P : ℕ → ℝ[X]} {cross : Bool}
    (hA : A.IsSymm) (hr : ArnoldiSymmetricContract.run s cross A v P) (hn : ∀ k, v k ≠ 0) :
    let hH : A.IsHermitian := by simpa [Matrix.IsHermitian,Matrix.IsSymm] using hA
    MonicRun s hH.eigenvalues (fun k ↦ spectralCoords hH (v k)) P := by
  intro hH
  have htran : A.transpose=A := hA
  have hk k := hr.2 k (hn k)
  simp only [htran,ite_self] at hk
  have hact k : act A (P k) (v k) ≠ 0 := by
    intro he; apply hn (k+1); rw [(hk k).2.2.2,he,smul_zero]
  have hlen k : 0 < length (act A (P k) (v k)) :=
    (norm_real _).symm ▸ (euclideanNorm_pos_iff _).mpr (hact k)
  have hu (k) : length (v k) = 1 := by
    cases k with
    | zero => exact hr.1
    | succ k =>
      rw [(hk k).2.2.2,norm_real,euclideanNorm_smul,abs_inv,abs_of_pos (hlen k),
        ←norm_real,inv_mul_cancel₀ (hlen k).ne']
  have hs k : (∑ i, spectralCoords hH (v k) i^2)=1 := by
    have he := congrArg (·^2) ((euclideanNorm_spectralCoords hH (v k)).trans
      ((norm_real _).symm.trans (hu k)))
    simpa only [euclideanNorm_sq,dotProduct,←pow_two,one_pow] using he
  refine ⟨hs,fun k ↦ ⟨(hk k).1,(hk k).2.1,?_⟩,?_,?_⟩
  · intro q hq hd
    have h := (hk k).2.2.1 q hq hd
    rw [length_action hH,length_action hH] at h
    exact (Real.sqrt_le_sqrt_iff (Hermitian.energy_nonneg (fun _ ↦ sq_nonneg _) q)).mp h
  · intro k
    apply Real.sqrt_pos.mp; rw [←length_action hH]; exact hlen k
  · intro k i
    rw [(hk k).2.2.2,spectralCoords_smul,length_action hH]
    change _ * spectralCoords hH (act A (P k) (v k)) i = _
    rw [spectral_action]; ring

theorem matrix_good {A : RealMatrix n} {v : ℕ → RealVector n} {P : ℕ → ℝ[X]} {cross : Bool}
    (hs : 1 ≤ s) (hA : A.IsSymm) (hr : ArnoldiSymmetricContract.run s cross A v P)
    (hcase : s ≤ 3 ∨ ArnoldiSymmetricContract.gradeLE A (v 0) (s+3) ∨ n ≤ s+3) :
    (∃ k, v k = 0) ∨ ∀ j : Fin 2, ∃ y, Tendsto (fun k ↦ v (2*k+j.val)) atTop (𝓝 y) := by
  by_cases ht : ∃ k, v k = 0
  · exact Or.inl ht
  have hH : A.IsHermitian := by simpa [Matrix.IsHermitian,Matrix.IsSymm] using hA
  let y k := spectralCoords hH (v k)
  have r : MonicRun s hH.eigenvalues y P := from_matrix hA hr (not_exists.mp ht)
  have hpar : ∀ j : Fin 2, ∃ u, Tendsto (fun k ↦ y (2*k+j.val)) atTop (𝓝 u) := by
    rcases hcase with h | ⟨q,hq,hd,hann⟩ | h
    · apply finite_parity hs _ r; rw [Fintype.card_fin]; omega
    · apply active_parity hs r q.roots.toFinset
      · intro i hi
        have e := spectral_action hH q (v 0) i
        rw [hann,spectralCoords_zero] at e
        exact Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr ((mul_eq_zero.mp e.symm).resolve_right hi))
      · have hle := (Multiset.toFinset_card_le q.roots).trans ((Polynomial.card_roots' q).trans hd)
        omega
    · apply finite_parity hs _ r; rw [Fintype.card_fin]; omega
  refine Or.inr fun j ↦ ?_
  obtain ⟨u,hu⟩ := hpar j
  refine ⟨spectralReconstruct hH u,RealSystems.converges.mp ?_⟩
  change ConvergesInEuclideanNorm _ _
  rw [convergesInEuclideanNorm_spectralCoords_iff hH,spectralCoords_spectralReconstruct]
  exact convergesInEuclideanNorm_of_tendsto_pi hu

end ForsytheKrylov.Arnoldi
