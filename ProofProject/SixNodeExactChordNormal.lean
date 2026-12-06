module

public import ProofProject.SixNodeTwoBlockFactorState

@[expose] public section


/-!
# Exact six-node chord coordinates from one factor normal

For one factor-normal step, the two adjacent cubic factors are precisely the
two block polynomials in a same-parity signed update.  Evaluating the exact
factor identity at a spectral node eliminates the nodal sextic.  Combining
this with the exact second-kind update expresses the signed chord component
as a rational evaluation of `rem_K (D U)`.

This identity is valid before any Taylor expansion.  It is the starting
point for a weighted-variance proof of endpoint coercivity which may avoid
constructing analytic quotients in signed boundary charts.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- At a spectral node, the product of the two adjacent cubics transports
the current second-kind value to the next one. -/
theorem IsSixNodeFactorNormalStep.secondKind_mul_cubicProduct_eval_node
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (i : Fin 6) :
    current.secondKind.eval (lam i) *
          (current.cubic.eval (lam i) * next.cubic.eval (lam i)) =
      next.energy * next.secondKind.eval (lam i) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i)) hstep.2
  simp only [eval_mul, eval_add, eval_C,
    sixNodeNodalPolynomial_eval_node, zero_mul, zero_add] at h
  simpa [mul_assoc] using h

/-- Cleared exact multiplier defect.  The left side is `sqrt(H₀ H₁) K_i`
times the signed two-block multiplier minus one; the right side is a scalar
multiple of `K_i` minus `rem_K(DU)(lambda_i)`.

The cleared form remains meaningful on a support face where `K_i = 0`. -/
theorem IsSixNodeFactorNormalStep.cleared_signedMultiplier_defect
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (hcurrentEnergy : 0 < current.energy)
    (hnextEnergy : 0 < next.energy)
    (i : Fin 6) :
    let s := Real.sqrt (current.energy * next.energy)
    s * current.secondKind.eval (lam i) *
        (current.cubic.eval (lam i) * next.cubic.eval (lam i) / s - 1) =
      (next.energy - s) * current.secondKind.eval (lam i) -
        (sixNodeFactorRemainder current.secondKind
          (sixNodeNodalPolynomial lam * U)).eval (lam i) := by
  dsimp only
  let s := Real.sqrt (current.energy * next.energy)
  let K0 := current.secondKind.eval (lam i)
  let K1 := next.secondKind.eval (lam i)
  let product := current.cubic.eval (lam i) * next.cubic.eval (lam i)
  let remainder := (sixNodeFactorRemainder current.secondKind
    (sixNodeNodalPolynomial lam * U)).eval (lam i)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hcurrentEnergy hnextEnergy)
  have hproduct : K0 * product = next.energy * K1 := by
    simpa [K0, K1, product] using
      hstep.secondKind_mul_cubicProduct_eval_node i
  have hupdatePolynomial := hstep.secondKind_update
  have hupdate := congrArg
    (fun p : Polynomial ℝ ↦ p.eval (lam i)) hupdatePolynomial
  simp only [eval_sub, eval_mul, eval_C] at hupdate
  have hupdate' : next.energy * (K1 - K0) = -remainder := by
    have hne := hnextEnergy.ne'
    dsimp [K0, K1, remainder]
    rw [hupdate]
    field_simp [hne]
  calc
    s * K0 * (product / s - 1) = K0 * product - s * K0 := by
      field_simp [hs.ne']
    _ = next.energy * K1 - s * K0 := by rw [hproduct]
    _ = (next.energy - s) * K0 + next.energy * (K1 - K0) := by ring
    _ = (next.energy - s) * K0 - remainder := by rw [hupdate']; ring

/-- Endpoint-safe signed-coordinate version of the cleared identity. -/
theorem IsSixNodeFactorNormalStep.cleared_signedChord_component
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (hcurrentEnergy : 0 < current.energy)
    (hnextEnergy : 0 < next.energy)
    (i : Fin 6) {y yPlus : ℝ}
    (hreturn : yPlus =
      (current.cubic.eval (lam i) * next.cubic.eval (lam i) /
        Real.sqrt (current.energy * next.energy)) * y) :
    Real.sqrt (current.energy * next.energy) *
          current.secondKind.eval (lam i) * (yPlus - y) =
      y * ((next.energy - Real.sqrt (current.energy * next.energy)) *
          current.secondKind.eval (lam i) -
        (sixNodeFactorRemainder current.secondKind
          (sixNodeNodalPolynomial lam * U)).eval (lam i)) := by
  have hdefect := hstep.cleared_signedMultiplier_defect
    hcurrentEnergy hnextEnergy i
  rw [hreturn]
  dsimp only at hdefect
  calc
    Real.sqrt (current.energy * next.energy) *
          current.secondKind.eval (lam i) *
          ((current.cubic.eval (lam i) * next.cubic.eval (lam i) /
              Real.sqrt (current.energy * next.energy)) * y - y) =
        y * (Real.sqrt (current.energy * next.energy) *
          current.secondKind.eval (lam i) *
          (current.cubic.eval (lam i) * next.cubic.eval (lam i) /
              Real.sqrt (current.energy * next.energy) - 1)) := by ring
    _ = _ := by rw [hdefect]

/-- Away from the support face, one squared signed chord component is
exactly a weighted square of a rational remainder evaluation. -/
theorem IsSixNodeFactorNormalStep.signedChord_component_sq
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hstep : IsSixNodeFactorNormalStep current next U)
    (hcurrentEnergy : 0 < current.energy)
    (hnextEnergy : 0 < next.energy)
    (i : Fin 6) {y yPlus : ℝ}
    (hK : current.secondKind.eval (lam i) ≠ 0)
    (hreturn : yPlus =
      (current.cubic.eval (lam i) * next.cubic.eval (lam i) /
        Real.sqrt (current.energy * next.energy)) * y) :
    (yPlus - y) ^ 2 =
      y ^ 2 / (current.energy * next.energy) *
        ((next.energy - Real.sqrt (current.energy * next.energy)) -
          (sixNodeFactorRemainder current.secondKind
              (sixNodeNodalPolynomial lam * U)).eval (lam i) /
            current.secondKind.eval (lam i)) ^ 2 := by
  have hcleared := hstep.cleared_signedChord_component
    hcurrentEnergy hnextEnergy i hreturn
  have hsqrt : Real.sqrt (current.energy * next.energy) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos hcurrentEnergy hnextEnergy)).ne'
  have hsqrtSq :
      Real.sqrt (current.energy * next.energy) ^ 2 =
        current.energy * next.energy :=
    Real.sq_sqrt (mul_pos hcurrentEnergy hnextEnergy).le
  have hplain : yPlus - y =
      y / Real.sqrt (current.energy * next.energy) *
        ((next.energy - Real.sqrt (current.energy * next.energy)) -
          (sixNodeFactorRemainder current.secondKind
              (sixNodeNodalPolynomial lam * U)).eval (lam i) /
            current.secondKind.eval (lam i)) := by
    apply (mul_left_cancel₀ (mul_ne_zero hsqrt hK))
    rw [hcleared]
    field_simp [hsqrt, hK]
  rw [hplain]
  rw [mul_pow, div_pow, hsqrtSq]

end

end ProofProject
