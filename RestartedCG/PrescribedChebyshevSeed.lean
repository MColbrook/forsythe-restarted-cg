module

public import RestartedCG.PrescribedChebyshevSeedStatement
public import RestartedCG.PrescribedChebyshevInput
public import RestartedCG.ChebyshevCG
public import RestartedCG.SignedResidualLimits

@[expose] public section


open ProofProject Filter Set
open scoped Topology

namespace ForsytheCG

theorem prescribedChebyshevSeed : PrescribedChebyshevSeed := by
  intro q even d hd lam W p r hInj hBox hReg hAct hWeights hNC
  have hp k := prescribedChebyshevInput q (W k) (hReg k).1 (hReg k).2
  have hOrth (k : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree < 4) :
      ∑ i, (r k i)^2 * (p k).eval (lam i) * Q.eval (lam i) = 0 := by
    let D := ∑ i, (r k i)^2
    have hD : 0 < D := Finset.sum_pos (fun i _ ↦ sq_pos_of_ne_zero (hAct k i)) ⟨0,Finset.mem_univ _⟩
    have hSq (i : Fin 8) : (r k i)^2 = W k i * D :=
      (div_eq_iff hD.ne').mp (congrFun (hWeights k) i)
    calc
      _ = D * ∑ i, W k i * (p k).eval (lam i) * Q.eval (lam i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hSq]
        ring
      _ = 0 := by rw [(hp k).2.2 Q hQ,mul_zero]
  have hRNC : ¬ ∃ limit, Tendsto (fun k ↦ normalizedSquaredWeight (r (2*k))) atTop (𝓝 limit) := by
    rintro ⟨limit,hlim⟩
    exact hNC ⟨limit,by simpa only [hWeights,W,interleaveSequences_even] using hlim⟩
  obtain ⟨x,e,hx,hpre,hix,b,u,hSPD,hb,h0,hCG,hRes,hActive,hNever,hNonconv⟩ :=
    RestartedCG.chebyshevLiftExactCG d hd lam hInj hBox r p (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.1)
      hAct (fun _ _ ↦ rfl) hOrth hRNC
  let A := Matrix.diagonal (fun j ↦ x (e.symm j).1 (e.symm j).2)
  let i : Fin (8*d) := e (0,⟨0,hd⟩)
  have hUnit (k : ℕ) : euclideanNorm (normalizedResidual A b (u (2*k))) = 1 :=
    normalizedResidual_unit (fun h ↦ hActive (2*k) i (congrFun h i))
  obtain ⟨y,z,hy,j₁,j₂,hj₁,hj₂,hy₁,hy₂⟩ :=
    RestartedCG.signedResidualLimits (8*d) (fun k ↦ normalizedResidual A b (u (2*k))) hUnit hNonconv
  exact ⟨x,e,hx,hpre,hix,b,u,hSPD,hb,h0,h0 ▸ hCG,hNever,hRes,hActive,y,z,hy,j₁,j₂,hj₁,hj₂,hy₁,hy₂⟩

end ForsytheCG
