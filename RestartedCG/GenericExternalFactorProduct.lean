module

public import RestartedCG.GenericExternalFactorProductStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericExternalFactorProduct : GenericExternalFactorProduct := by
  intro Δ P Q a g c KP KQ S Cg A fP fQ dP dQ hga hPa hQa hPg hQg hc hKP hKQ
  let Pg := P.eval g
  let Qg := Q.eval g
  let Aa : ℝ[X] := X - C a
  let Ag : ℝ[X] := X - C g
  let D : ℝ[X] := Aa * Ag
  let LP : ℝ[X] := C (fP a) + Aa * C dP
  let LQ : ℝ[X] := C (fQ a) + Aa * C dQ
  let Jnum : ℝ[X] := C Pg * Q - C Qg * P
  let J : ℝ[X] := Jnum /ₘ Ag
  let f₀ : ℝ := Δ.eval a * J.eval a / (P.eval a * Q.eval a)
  have hJzero : Jnum.eval g = 0 := by
    simp only [Jnum, Pg, Qg, eval_sub, eval_mul, eval_C]
    ring
  have hJ : Ag * J = Jnum := by
    have h := modByMonic_add_div Jnum Ag
    have hmod : Jnum %ₘ Ag = 0 := by
      dsimp only [Ag]
      rw [modByMonic_X_sub_C_eq_C_eval, hJzero, C_0]
    rw [hmod, zero_add] at h
    exact h
  have hJ_a : (a-g) * J.eval a = Pg * Q.eval a - Qg * P.eval a := by
    have hh := congrArg (fun F : ℝ[X] ↦ F.eval a) hJ
    simpa only [Ag, Jnum, eval_sub, eval_X, eval_C, eval_mul] using hh
  have hFa : Pg * fP a - Qg * fQ a = (a-g) * f₀ := by
    calc
      _ = Δ.eval a / (P.eval a * Q.eval a) * (Pg * Q.eval a - Qg * P.eval a) := by
        dsimp only [fP, fQ]
        field_simp [hPa, hQa]
      _ = _ := by rw [← hJ_a]; dsimp only [f₀]; ring
  have hFg : Pg * fP g - Qg * fQ g = 0 := by
    dsimp only [Pg, Qg, fP, fQ]
    field_simp [hPg, hQg]
    ring
  have hSlope : Pg * dP - Qg * dQ = f₀ := by
    calc
      _ = ((Pg * fP g - Qg * fQ g) - (Pg * fP a - Qg * fQ a)) / (g-a) := by
        dsimp only [dP, dQ]
        ring
      _ = _ := by
        rw [hFg, hFa]
        field_simp [sub_ne_zero.mpr hga]
        ring
  have hL : C Pg * LP - C Qg * LQ = C f₀ * Ag := by
    calc
      _ = C (Pg * fP a - Qg * fQ a) + Aa * C (Pg*dP - Qg*dQ) := by
        simp only [LP, LQ, C_sub, C_mul]
        ring
      _ = _ := by
        rw [hFa, hSlope, C_mul, C_sub]
        dsimp only [Aa, Ag]
        ring
  have hpK : D * KP = C (Pg/c) * (Δ - P * (LP+D)) := by
    apply Polynomial.funext
    intro t
    simpa only [D, Aa, Ag, LP, Pg, eval_add, eval_sub, eval_mul, eval_X, eval_C] using hKP t
  have hqK : D * KQ = C (Qg/c) * (Δ - Q * (LQ+D)) := by
    apply Polynomial.funext
    intro t
    simpa only [D, Aa, Ag, LQ, Qg, eval_add, eval_sub, eval_mul, eval_X, eval_C] using hKQ t
  have hProduct :
      Aa * S = C (4*Pg/c) * (-Δ * J + P*Q*C f₀ + C (Pg-Qg) * (P*Q) * Aa) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero g)
    change Ag * (Aa * S) = _
    calc
      _ = Q * (C (-4*Pg) * (D * KP)) + P * (C (4*Pg) * (D * KQ)) := by
        dsimp only [D, S, Pg]
        ring
      _ = C (4*Pg/c) * (-Δ * Jnum + P*Q*(C Pg * LP - C Qg * LQ) + C (Pg-Qg) * (P*Q)*D) := by
        rw [hpK, hqK]
        dsimp only [Jnum]
        simp only [div_eq_mul_inv, C_mul, C_sub, C_neg]
        ring
      _ = _ := by
        rw [hL, ← hJ]
        dsimp only [D]
        ring
  intro t ht hPt hQt
  have hh := congrArg (fun F : ℝ[X] ↦ F.eval t) hProduct
  simp only [Aa, eval_add, eval_sub, eval_mul, eval_neg, eval_X, eval_C] at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [hh]
  change _ = (t-a) * (P.eval t * Q.eval t / c *
    (4*Pg*(Pg-Qg) + (Δ.eval t * (-4*Pg*J.eval t/(P.eval t*Q.eval t)) -
      Δ.eval a * (-4*Pg*J.eval a/(P.eval a*Q.eval a))) / (t-a)))
  dsimp only [f₀]
  field_simp [hPa, hQa, hPt, hQt, hc, sub_ne_zero.mpr ht]
  ring

end RestartedCG
