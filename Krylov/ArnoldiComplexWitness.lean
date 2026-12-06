module
public import Krylov.ArnoldiComplexContract
public import Krylov.ArnoldiComplexReal
public import Krylov.ArnoldiWitness
public import Krylov.NormalReal

/-! Real Arnoldi examples also minimize over all complex monic competitors. -/
@[expose] public section
noncomputable section
open Filter Matrix Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.ArnoldiComplex
open ClassificationTarget NormalReal


private theorem realAct {n : ℕ} (A : ArnoldiSymmetricContract.Mat n) (p : ℝ[X]) (v : ArnoldiSymmetricContract.Vec n) :
    ArnoldiSymmetricContract.act A p v = (aeval A p).mulVec v := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
  simp only [ArnoldiSymmetricContract.act, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mulVec,
    Matrix.smul_mulVec]

private theorem castLength {n : ℕ} (v : ArnoldiSymmetricContract.Vec n) :
    length (embed v) = ArnoldiSymmetricContract.length v := by
  simp [length,ArnoldiSymmetricContract.length,embed,Complex.normSq_apply,pow_two]

private theorem realLength {n : ℕ} (v : CVec n) :
    ArnoldiSymmetricContract.length (fun i ↦ (v i).re) ≤ length v := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (v i).im]

theorem lift_run {s n : ℕ} {cross : Bool} {A : ArnoldiSymmetricContract.Mat n} {v : ℕ → ArnoldiSymmetricContract.Vec n}
    {P : ℕ → ℝ[X]} (hA : A.IsSymm) (hr : ArnoldiSymmetricContract.run s cross A v P) :
    (A.map Complex.ofRealHom).IsHermitian ∧ ArnoldiComplexContract.run s cross
      (A.map Complex.ofRealHom) (fun k ↦ embed (v k)) (fun k ↦ (P k).map Complex.ofRealHom) := by
  have hH : (A.map Complex.ofRealHom).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal (congrFun (congrFun hA i) j)
  refine ⟨hH,(castLength _).trans hr.1,?_⟩
  intro k hk
  have hn : v k ≠ 0 := fun h ↦ hk (show embed (v k) = 0 from by rw [h]; rfl)
  obtain ⟨hp,hd,hm,hs⟩ := hr.2 k hn
  have hT : A.transpose = A := hA
  simp only [hT,ite_self] at hp hd hm hs
  simp only [hH.eq,ite_self]
  refine ⟨hp.map _, (natDegree_map_eq_of_injective Complex.ofReal_injective (P k)).trans hd,?_,?_⟩
  · intro q hq hqd
    obtain ⟨hqR,hqD⟩ := coeffRe_monic hq hqd
    have hmin := hm _ hqR hqD
    rw [realAct,realAct] at hmin
    rw [cast_action,castLength]
    apply hmin.trans
    have hreal := realLength ((aeval (A.map Complex.ofRealHom) q).mulVec (embed (v k)))
    simpa only [NormalReal.action_re] using hreal
  · rw [cast_action,ClassificationTarget.direction,castLength,hs,realAct]
    funext i
    simp [embed,Algebra.smul_def]

theorem witness {n s : ℕ} (hs : 4 ≤ s) (hn : s+4 ≤ n) (cross : Bool) :
    ∃ (A : CMat n) (v : ℕ → CVec n) (p : ℕ → ℂ[X]),
      A.IsHermitian ∧ ArnoldiComplexContract.run s cross A v p ∧ ArnoldiComplexContract.Bad v := by
  obtain ⟨A,v,p,hA,hr,hnz,hbad⟩ := Arnoldi.witness hs hn cross
  obtain ⟨hH,hc⟩ := lift_run hA hr
  refine ⟨A.map Complex.ofRealHom, fun k ↦ embed (v k),fun k ↦ (p k).map Complex.ofRealHom,
     hH,hc,fun k he ↦ hnz k (funext fun i ↦ ?_),?_⟩
  · exact congrArg Complex.re (congrFun he i)
  · rintro ⟨z,hz⟩
    exact hbad ⟨fun i ↦ (z i).re,tendsto_pi_nhds.mpr fun i ↦
      Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hz i)⟩

end ForsytheKrylov.ArnoldiComplex
