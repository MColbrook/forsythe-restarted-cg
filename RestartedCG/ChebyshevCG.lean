module

public import RestartedCG.ChebyshevCGStatement
public import RestartedCG.ChebyshevLift
public import ProofProject.SquaredWeightCounterexampleRealization

@[expose] public section


/-! The signed CG realization uses the formalisation by Colbrook, Stepaniants
and Townsend at commit 8d1b0c0545a77b40245e84705aa7d273e6c81e62. -/

namespace RestartedCG

open Polynomial ProofProject Filter Set
open scoped BigOperators Topology

/-- Lifting an eight-node degree-four residual orbit gives a signed,
nonterminating CG trajectory on the prescribed Chebyshev preimages.
The source orbit is supplied by the eight-dimensional construction. -/
theorem chebyshevLiftExactCG (d : ℕ) (hd : 0 < d)
    (lam : Fin 8 → ℝ) (hlamInjective : Function.Injective lam)
    (hinterval : ∀ i, lam i ∈ Ioo (1 : ℝ) 10)
    (r : ℕ → RealVector 8) (p : ℕ → ℝ[X])
    (hp0 : ∀ k, (p k).eval 0 = 1) (hpdeg : ∀ k, (p k).natDegree = 4)
    (hactive : ∀ k i, r k i ≠ 0)
    (hstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i)
    (hmom : ∀ k (q : ℝ[X]), q.natDegree < 4 →
        ∑ i, r k i ^ 2 * (p k).eval (lam i) * q.eval (lam i) = 0)
    (hnonconvergent : ¬ ∃ w : RealVector 8,
      Tendsto (fun k ↦ normalizedSquaredWeight (r (2 * k))) atTop (𝓝 w)) :
    ∃ x : Fin 8 → Fin d → ℝ, ∃ e : Fin 8 × Fin d ≃ Fin (8 * d),
      (∀ i a, x i a ∈ Ioo (0 : ℝ) 2) ∧
      (∀ i a, (chebyshevMap d).eval (x i a) = lam i) ∧
      Function.Injective (fun ia : Fin 8 × Fin d ↦ x ia.1 ia.2) ∧
      let nodes : Fin (8 * d) → ℝ := fun j ↦ x (e.symm j).1 (e.symm j).2
      ∃ (b : RealVector (8 * d)) (iterates : ℕ → RealVector (8 * d)),
        (Matrix.diagonal nodes).PosDef ∧
        (∀ i a, b (e (i, a)) = r 0 i / Real.sqrt d) ∧
        iterates 0 = 0 ∧
        IsRestartedCGTrajectory (4 * d) (Matrix.diagonal nodes) b (iterates 0) iterates ∧
        (∀ k i a, residual (Matrix.diagonal nodes) b (iterates k) (e (i, a)) =
          r k i / Real.sqrt d) ∧
        (∀ k j, residual (Matrix.diagonal nodes) b (iterates k) j ≠ 0) ∧
        NeverTerminates (Matrix.diagonal nodes) b iterates ∧
        ¬ ∃ y : RealVector (8 * d),
          ConvergesInEuclideanNorm
            (fun k ↦ normalizedResidual (Matrix.diagonal nodes) b (iterates (2 * k))) y := by
  classical
  choose x hx hix hpre using fun i ↦ chebyshevMap_fibre d hd (lam i) (hinterval i)
  let e : Fin 8 × Fin d ≃ Fin (8 * d) := finProdFinEquiv
  refine ⟨x, e, hix, hpre, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hab
    have hij : i = j := hlamInjective <| by
      simpa only [hpre] using congrArg (fun u ↦ (chebyshevMap d).eval u) hab
    subst j
    exact Prod.ext rfl (hx i hab)
  dsimp only
  let nodes : Fin (8 * d) → ℝ := fun j ↦ x (e.symm j).1 (e.symm j).2
  let lifted : ℕ → RealVector (8 * d) := fun k j ↦ duplicateCoordinates d (r k) (e.symm j)
  let P : ℕ → ℝ[X] := fun k ↦ (p k).comp (chebyshevMap d)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hpos : ∀ j, 0 < nodes j := fun j ↦ (hix _ _).1
  have hlactive (k j) : lifted k j ≠ 0 := by
    exact div_ne_zero (hactive k (e.symm j).1) hsqrt.ne'
  have hL0 (k : ℕ) : (P k).eval 0 = 1 := by
    simp only [P, eval_comp, chebyshevMap_eval_zero, hp0]
  have hLdeg (k : ℕ) : (P k).natDegree ≤ 4 * d := by
    rw [show P k = (p k).comp (chebyshevMap d) from rfl, natDegree_comp, hpdeg,
      chebyshevMap_natDegree d hd]
  have hLstep (k : ℕ) (j : Fin (8 * d)) :
      lifted (k + 1) j = (P k).eval (nodes j) * lifted k j := by
    simp [lifted, duplicateCoordinates, nodes, P, hpre, hstep, mul_div_assoc]
  have hfactor := fun i ↦ chebyshevMap_fibreFactor d hd (lam i) (x i) (hx i) (hpre i)
  choose moment hdegree heval using affineConstantFibre_powerSums d hd lam x
    (C ((chebyshevMap d).leadingCoeff⁻¹) * chebyshevMap d) ((chebyshevMap d).leadingCoeff)⁻¹ hfactor
  have hLmom (k : ℕ) (j : Fin (4 * d)) :
      ∑ i : Fin (8 * d), lifted (k + 1) i * lifted k i * nodes i ^ (j : ℕ) = 0 := by
    have htransfer := (polynomialLift_moments 4 d (p k) (chebyshevMap d) lam (fun i ↦ r k i ^ 2) x
      moment (hpdeg k) (chebyshevMap_natDegree d hd) (hp0 k) (chebyshevMap_eval_zero d)
      hpre (fun j _ ↦ heval j) (fun j _ ↦ hdegree j) (hmom k)).2.2 j j.isLt
    calc
      _ = ∑ ia : Fin 8 × Fin d, lifted (k + 1) (e ia) * lifted k (e ia) * nodes (e ia) ^ (j : ℕ) :=
        (e.sum_comp (fun i ↦ lifted (k + 1) i * lifted k i * nodes i ^ (j : ℕ))).symm
      _ = 0 := by
        rw [← htransfer]
        apply Finset.sum_congr rfl
        intro ia _
        rw [hLstep]
        simp only [P, lifted, nodes, duplicateCoordinates, Equiv.symm_apply_apply]
        have hs : (r k ia.1 / Real.sqrt d) * (r k ia.1 / Real.sqrt d) =
            r k ia.1 ^ 2 / d := by
          rw [← sq, div_pow, Real.sq_sqrt hdR.le]
        rw [mul_assoc (eval _ _), hs]
        ring
  have hnormsq (k : ℕ) :
      (∑ i : Fin (8 * d), lifted k i ^ 2) = ∑ i : Fin 8, r k i ^ 2 := by
    calc
      _ = ∑ ia : Fin 8 × Fin d, lifted k (e ia) ^ 2 := (e.sum_comp (fun i ↦ lifted k i ^ 2)).symm
      _ = _ := by
        simpa only [lifted, Equiv.symm_apply_apply] using duplicateCoordinates_normSq d hd (r k)
  let b := lifted 0
  obtain ⟨iterates, hres, hCG, hnever⟩ :=
    exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
      hpos b lifted P hL0 hLdeg hLstep hLmom (fun k ↦ ⟨e (0, ⟨0, hd⟩), hlactive _ _⟩)
  have hx₀ : iterates 0 = 0 := by
    funext i
    have hi := congrFun (hres 0) i
    change b i-(Matrix.diagonal nodes).mulVec (iterates 0) i = b i at hi
    rw [Matrix.mulVec_diagonal] at hi
    exact (mul_eq_zero.mp (sub_eq_self.mp hi)).resolve_left (hpos i).ne'
  refine ⟨b, iterates, posDef_diagonal_of_pos hpos, ?_, hx₀, hCG, ?_, ?_, hnever, ?_⟩
  · intro i a
    simp only [b,lifted,duplicateCoordinates,Equiv.symm_apply_apply]
  · intro k i a
    rw [hres]
    simp only [lifted, duplicateCoordinates, Equiv.symm_apply_apply]
  · intro k j
    rw [hres]
    exact hlactive k j
  · rintro ⟨y, hy⟩
    apply hnonconvergent
    let a : Fin d := ⟨0, hd⟩
    refine ⟨fun i ↦ d * spectralWeight y (e (i, a)), ?_⟩
    have ht := spectralWeight_tendsto_of_convergesInEuclideanNorm hy
    apply tendsto_pi_nhds.2
    intro i
    have ht' := (tendsto_pi_nhds.1 ht) (e (i, a))
    have ht'' := (tendsto_const_nhds (x := (d : ℝ))).mul ht'
    convert ht'' using 1
    funext k
    have hsum : 0 < ∑ j : Fin (8 * d), lifted (2 * k) j ^ 2 :=
      Finset.sum_pos (fun j _ ↦ sq_pos_of_ne_zero (hlactive _ j))
        ⟨e (i, a), Finset.mem_univ _⟩
    change normalizedSquaredWeight (r (2 * k)) i =
      d * spectralWeight (normalizedResidual (Matrix.diagonal nodes) b (iterates (2 * k))) (e (i, a))
    rw [normalizedResidual, hres, spectralWeight_normalized_eq_normalizedSquaredWeight _ hsum]
    simp only [normalizedSquaredWeight]
    rw [hnormsq]
    simp only [lifted, Equiv.symm_apply_apply, duplicateCoordinates, div_pow, Real.sq_sqrt hdR.le]
    have hD : (∑ i : Fin 8, r (2 * k) i ^ 2) ≠ 0 :=
      (lt_of_lt_of_eq hsum (hnormsq (2 * k))).ne'
    field_simp [hdR.ne', hD]

/-- Exact CG realization with the separately stated Chebyshev lift type. -/
theorem chebyshevCG : chebyshevCGStatement := by
  intro d hd lam hInjective hInterval r p h0 hdeg hActive hStep hMoment hNC
  obtain ⟨x,e,hBox,hPre,hInj,b,y,hSPD,_,_,hCG,hRes,hAct,hNever,hNonconv⟩ :=
    chebyshevLiftExactCG d hd lam hInjective hInterval r p h0 hdeg hActive hStep hMoment hNC
  exact ⟨x,e,hBox,hPre,hInj,b,y,hSPD,hCG,hRes,hAct,hNever,hNonconv⟩

end RestartedCG

#print axioms RestartedCG.chebyshevCG
