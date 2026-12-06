module

public import ProofProject.SixNodeCurvature

@[expose] public section


/-!
# Exact algebra for the clean six-node curvature response

This module isolates the polynomial identities used in the two scalar
second-jet evaluations.  The analytic identification with the actual local
coordinate Hessian is added below once the phase-jet equations have been
extracted from the exact factor identities.
-/

namespace ProofProject

noncomputable section

/-- The polynomial divided difference based at `a`. -/
def sixNodeDividedDifference (F : Polynomial ℝ) (a : ℝ) : Polynomial ℝ :=
  F /ₘ (Polynomial.X - Polynomial.C a)

/-- Exact factorization defining the divided difference. -/
theorem sixNodeDividedDifference_factor
    (F : Polynomial ℝ) (a : ℝ) :
    (Polynomial.X - Polynomial.C a) * sixNodeDividedDifference F a +
        Polynomial.C (F.eval a) = F := by
  have h := Polynomial.modByMonic_add_div F
    (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  simpa [sixNodeDividedDifference, add_comm, mul_comm] using h

/-- Evaluation form of the exact divided-difference factorization. -/
theorem sixNodeDividedDifference_eval
    (F : Polynomial ℝ) (a t : ℝ) :
    (t - a) * (sixNodeDividedDifference F a).eval t + F.eval a = F.eval t := by
  have h := congrArg (fun G : Polynomial ℝ ↦ G.eval t)
    (sixNodeDividedDifference_factor F a)
  simpa using h

/-- A divided difference of a cubic has degree at most two. -/
theorem sixNodeDividedDifference_natDegree_le_two
    {F : Polynomial ℝ}
    (hF : F.natDegree ≤ 3) (a : ℝ) :
    (sixNodeDividedDifference F a).natDegree ≤ 2 := by
  rw [sixNodeDividedDifference,
    Polynomial.natDegree_divByMonic F (Polynomial.monic_X_sub_C a),
    Polynomial.natDegree_X_sub_C]
  omega

/-- The pure root-normal remainder identity for
`K=(X-rho)(X-sigma)` and `u=X-rho`. -/
theorem sixNode_pureRootNormal_division
    (D : Polynomial ℝ) (rho sigma : ℝ) :
    D * (Polynomial.X - Polynomial.C rho) =
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) *
        sixNodeDividedDifference D sigma +
      Polynomial.C (D.eval sigma) *
        (Polynomial.X - Polynomial.C rho) := by
  have h := sixNodeDividedDifference_factor D sigma
  calc
    D * (Polynomial.X - Polynomial.C rho) =
        ((Polynomial.X - Polynomial.C sigma) *
            sixNodeDividedDifference D sigma +
          Polynomial.C (D.eval sigma)) *
            (Polynomial.X - Polynomial.C rho) := by rw [h]
    _ = _ := by ring

/-- The remainder modulo the root quadratic of the critical normal is
exactly `D(sigma) (X-rho)`. -/
theorem sixNodeFactorRemainder_pureRootNormal
    (D : Polynomial ℝ) (rho sigma : ℝ) :
    sixNodeFactorRemainder
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma))
        (D * (Polynomial.X - Polynomial.C rho)) =
      Polynomial.C (D.eval sigma) *
        (Polynomial.X - Polynomial.C rho) := by
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let u := Polynomial.X - Polynomial.C rho
  have hK : K.Monic :=
    (Polynomial.monic_X_sub_C rho).mul (Polynomial.monic_X_sub_C sigma)
  have hKdegree : K.natDegree = 2 := by
    dsimp [K]
    exact ((Polynomial.isMonicOfDegree_X_sub_one rho).mul
      (Polynomial.isMonicOfDegree_X_sub_one sigma)).natDegree_eq
  have hdivision : D * u =
      K * sixNodeDividedDifference D sigma +
        Polynomial.C (D.eval sigma) * u := by
    simpa [K, u] using sixNode_pureRootNormal_division D rho sigma
  have hremDegree :
      (Polynomial.C (D.eval sigma) * u).degree < K.degree := by
    by_cases hrem : Polynomial.C (D.eval sigma) * u = 0
    · rw [hrem, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree hK.ne_zero, hKdegree]
      exact WithBot.bot_lt_coe 2
    · rw [Polynomial.degree_eq_natDegree hrem,
        Polynomial.degree_eq_natDegree hK.ne_zero, hKdegree]
      exact_mod_cast (Polynomial.natDegree_C_mul_le (D.eval sigma) u).trans_lt
        (by simp [u])
  unfold sixNodeFactorRemainder
  exact (Polynomial.div_modByMonic_unique
    (sixNodeDividedDifference D sigma)
    (Polynomial.C (D.eval sigma) * u) hK
    ⟨(add_comm _ _).trans hdivision.symm, hremDegree⟩).2

/-- Divided-difference form of the fixed-sheet identity
`P Q = D + C`. -/
theorem sixNode_fixedSheet_dividedDifference
    {P Q D : Polynomial ℝ} {C sigma : ℝ}
    (hfixed : P * Q = D + Polynomial.C C) :
    sixNodeDividedDifference D sigma =
      sixNodeDividedDifference P sigma * Q +
        Polynomial.C (P.eval sigma) *
          sixNodeDividedDifference Q sigma := by
  let v := Polynomial.X - Polynomial.C sigma
  let JD := sixNodeDividedDifference D sigma
  let JP := sixNodeDividedDifference P sigma
  let JQ := sixNodeDividedDifference Q sigma
  have hv : v ≠ 0 := (Polynomial.monic_X_sub_C sigma).ne_zero
  have hD : v * JD + Polynomial.C (D.eval sigma) = D := by
    simpa [v, JD] using sixNodeDividedDifference_factor D sigma
  have hP : v * JP + Polynomial.C (P.eval sigma) = P := by
    simpa [v, JP] using sixNodeDividedDifference_factor P sigma
  have hQ : v * JQ + Polynomial.C (Q.eval sigma) = Q := by
    simpa [v, JQ] using sixNodeDividedDifference_factor Q sigma
  have heval : P.eval sigma * Q.eval sigma = D.eval sigma + C :=
    sixNode_fixedSheet_eval hfixed
  apply mul_left_cancel₀ hv
  calc
    v * JD = D - Polynomial.C (D.eval sigma) := by
      linear_combination hD
    _ = P * Q - Polynomial.C C - Polynomial.C (D.eval sigma) := by
      rw [hfixed]
      ring
    _ = P * Q - Polynomial.C (P.eval sigma * Q.eval sigma) := by
      rw [heval, map_add]
      ring
    _ = v * (JP * Q + Polynomial.C (P.eval sigma) * JQ) := by
      have hPdiff : P - Polynomial.C (P.eval sigma) = v * JP := by
        calc
          P - Polynomial.C (P.eval sigma) =
              (v * JP + Polynomial.C (P.eval sigma)) -
                Polynomial.C (P.eval sigma) := by rw [hP]
          _ = v * JP := by ring
      have hQdiff : Q - Polynomial.C (Q.eval sigma) = v * JQ := by
        calc
          Q - Polynomial.C (Q.eval sigma) =
              (v * JQ + Polynomial.C (Q.eval sigma)) -
                Polynomial.C (Q.eval sigma) := by rw [hQ]
          _ = v * JQ := by ring
      calc
        P * Q - Polynomial.C (P.eval sigma * Q.eval sigma) =
            (P - Polynomial.C (P.eval sigma)) * Q +
              Polynomial.C (P.eval sigma) *
                (Q - Polynomial.C (Q.eval sigma)) := by
          rw [map_mul]
          ring
        _ = (v * JP) * Q + Polynomial.C (P.eval sigma) * (v * JQ) := by
          rw [hPdiff, hQdiff]
        _ = _ := by ring

/-- Exact low-degree representative modulo `Q` of the normalized
pure-root-normal forcing. -/
theorem sixNode_pureRootNormal_forcing_decomposition
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hfixed : P * Q = D + Polynomial.C C) :
    let u := Polynomial.X - Polynomial.C rho
    let JP := sixNodeDividedDifference P sigma
    let JQ := sixNodeDividedDifference Q sigma
    let JD := sixNodeDividedDifference D sigma
    let g := sigma - rho
    u * JD =
      Q * (u * JP + Polynomial.C (P.eval sigma)) +
        Polynomial.C (P.eval sigma) *
          (Polynomial.C g * JQ - Polynomial.C (Q.eval sigma)) := by
  dsimp only
  have hsplit := sixNode_fixedSheet_dividedDifference
    (sigma := sigma) hfixed
  have hQ := sixNodeDividedDifference_factor Q sigma
  have hQdiff :
      Q - Polynomial.C (Q.eval sigma) =
        (Polynomial.X - Polynomial.C sigma) *
          sixNodeDividedDifference Q sigma := by
    calc
      Q - Polynomial.C (Q.eval sigma) =
          ((Polynomial.X - Polynomial.C sigma) *
              sixNodeDividedDifference Q sigma +
            Polynomial.C (Q.eval sigma)) -
              Polynomial.C (Q.eval sigma) := by rw [hQ]
      _ = _ := by ring
  have huJQ :
      (Polynomial.X - Polynomial.C rho) *
          sixNodeDividedDifference Q sigma =
        Q + Polynomial.C (sigma - rho) *
            sixNodeDividedDifference Q sigma -
          Polynomial.C (Q.eval sigma) := by
    calc
      (Polynomial.X - Polynomial.C rho) *
          sixNodeDividedDifference Q sigma =
        (Polynomial.X - Polynomial.C sigma) *
            sixNodeDividedDifference Q sigma +
          Polynomial.C (sigma - rho) *
            sixNodeDividedDifference Q sigma := by
        rw [map_sub]
        ring
      _ = (Q - Polynomial.C (Q.eval sigma)) +
          Polynomial.C (sigma - rho) *
            sixNodeDividedDifference Q sigma := by rw [hQdiff]
      _ = _ := by ring
  rw [hsplit]
  calc
    (Polynomial.X - Polynomial.C rho) *
          (sixNodeDividedDifference P sigma * Q +
            Polynomial.C (P.eval sigma) *
              sixNodeDividedDifference Q sigma) =
        Q * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference P sigma) +
          Polynomial.C (P.eval sigma) *
            ((Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference Q sigma) := by ring
    _ = Q * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference P sigma) +
          Polynomial.C (P.eval sigma) *
            (Q + Polynomial.C (sigma - rho) *
                sixNodeDividedDifference Q sigma -
              Polynomial.C (Q.eval sigma)) := by rw [huJQ]
    _ =
        Q * ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference P sigma +
          Polynomial.C (P.eval sigma)) +
        Polynomial.C (P.eval sigma) *
          (Polynomial.C (sigma - rho) *
              sixNodeDividedDifference Q sigma -
            Polynomial.C (Q.eval sigma)) := by
      ring
    _ = _ := rfl

/-- Evaluation at the first root of the low-degree `Q`-remainder from the
preceding decomposition. -/
theorem sixNode_pureRootNormal_forcing_representative_eval_first
    (P Q : Polynomial ℝ) (rho sigma : ℝ) :
    (Polynomial.C (P.eval sigma) *
        (Polynomial.C (sigma - rho) *
            sixNodeDividedDifference Q sigma -
          Polynomial.C (Q.eval sigma))).eval rho =
      -P.eval sigma * Q.eval rho := by
  have hQ := sixNodeDividedDifference_eval Q sigma rho
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
  linear_combination -(P.eval sigma) * hQ

/-- A polynomial of degree at most two which is divisible by a monic cubic
vanishes.  This packages the degree argument used after reducing each
curvature-response equation modulo the active cubic. -/
theorem polynomial_eq_of_sub_dvd_monicCubic
    {Q A B : Polynomial ℝ}
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2)
    (hdiv : Q ∣ A - B) :
    A = B := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hdiv
  exact (Polynomial.natDegree_sub_le A B).trans_lt <|
    (max_le hA hB).trans_lt (by rw [hQ.natDegree_eq]; omega)

/-- The two scalar equations obtained from the phase-one quadratic response.

This is the polynomial counterpart of the linearized factor identity, before the
two-by-two scalar system is solved. -/
theorem sixNode_phaseOne_curvatureResponse_rootEquations
    {P Q D a k r : Polynomial ℝ} {C eta rho sigma : ℝ}
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hresponse :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * r +
          (Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma =
        D * a +
          Polynomial.C eta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k) :
    D.eval rho * a.eval rho + C * k.eval rho = 0 ∧
      -P.eval sigma * Q.eval rho =
        -C * a.eval rho + C * k.eval rho := by
  let u := Polynomial.X - Polynomial.C rho
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let JP := sixNodeDividedDifference P sigma
  let JQ := sixNodeDividedDifference Q sigma
  let JD := sixNodeDividedDifference D sigma
  let g := sigma - rho
  let S := u * JP + Polynomial.C (P.eval sigma)
  let RQ := Polynomial.C (P.eval sigma) *
    (Polynomial.C g * JQ - Polynomial.C (Q.eval sigma))
  let B := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * k
  have hresponse' : K * Q * r + u * JD =
      D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    simpa [K, u, JD] using hresponse
  have hfirstEval := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hresponse'
  have hfirst : D.eval rho * a.eval rho + C * k.eval rho = 0 := by
    have := hfirstEval.symm
    simpa [K, u] using this
  have hforce : u * JD = Q * S + RQ := by
    simpa [u, JP, JQ, JD, g, S, RQ] using
      (sixNode_pureRootNormal_forcing_decomposition
        (rho := rho) (sigma := sigma) hfixed)
  have hD : D = P * Q - Polynomial.C C := by
    calc
      D = (D + Polynomial.C C) - Polynomial.C C := by ring
      _ = P * Q - Polynomial.C C := by rw [← hfixed]
  have hu : u * JD =
      D * a + Polynomial.C eta * K + Polynomial.C C * k -
        K * Q * r := by
    calc
      u * JD = (K * Q * r + u * JD) - K * Q * r := by ring
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) -
          K * Q * r := by rw [hresponse']
  have hRQ : RQ = Q * (P * a - K * r - S) + B := by
    calc
      RQ = (Q * S + RQ) - Q * S := by ring
      _ = u * JD - Q * S := by rw [hforce]
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k -
          K * Q * r) - Q * S := by rw [hu]
      _ = Q * (P * a - K * r - S) + B := by
        rw [hD]
        dsimp [B]
        ring
  have hJQdeg : JQ.natDegree ≤ 2 := by
    dsimp [JQ]
    exact sixNodeDividedDifference_natDegree_le_two
      hQ.natDegree_eq.le sigma
  have hinnerDeg :
      (Polynomial.C g * JQ - Polynomial.C (Q.eval sigma)).natDegree ≤ 2 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le g JQ).trans hJQdeg
    · simp
  have hRQdeg : RQ.natDegree ≤ 2 := by
    dsimp [RQ]
    exact (Polynomial.natDegree_C_mul_le (P.eval sigma)
      (Polynomial.C g * JQ - Polynomial.C (Q.eval sigma))).trans hinnerDeg
  have hKdeg : K.natDegree = 2 := by
    dsimp [K]
    exact ((Polynomial.isMonicOfDegree_X_sub_one rho).mul
      (Polynomial.isMonicOfDegree_X_sub_one sigma)).natDegree_eq
  have hBdeg : B.natDegree ≤ 2 := by
    dsimp [B]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simpa using
          (Polynomial.natDegree_C_mul_le (-C) a).trans (ha.trans (by omega))
      · exact (Polynomial.natDegree_C_mul_le eta K).trans hKdeg.le
    · exact (Polynomial.natDegree_C_mul_le C k).trans (hk.trans (by omega))
  have hdiv : Q ∣ RQ - B := by
    refine ⟨P * a - K * r - S, ?_⟩
    rw [hRQ]
    ring
  have hlow : RQ = B :=
    polynomial_eq_of_sub_dvd_monicCubic hQ hRQdeg hBdeg hdiv
  refine ⟨hfirst, ?_⟩
  calc
    -P.eval sigma * Q.eval rho = RQ.eval rho := by
      dsimp [RQ, JQ, g]
      exact (sixNode_pureRootNormal_forcing_representative_eval_first
        P Q rho sigma).symm
    _ = B.eval rho := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hlow
    _ = -C * a.eval rho + C * k.eval rho := by
      simp [B, K]

/-- The two scalar equations obtained from the following phase of the
quadratic response.  Together with
`sixNode_phaseOne_curvatureResponse_rootEquations`, these are exactly the
four equations consumed by `sixNode_phaseTwo_response_evaluation`. -/
theorem sixNode_phaseTwo_curvatureResponse_rootEquations
    {P Q D a k b ell r s : Polynomial ℝ}
    {C eta zeta rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hphaseOne :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * r +
          (Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma =
        D * a +
          Polynomial.C eta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * r * Q +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * s +
          ((Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma +
            (Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma) =
        D * b +
          Polynomial.C zeta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell) :
    C * k.eval rho = D.eval rho * b.eval rho + C * ell.eval rho ∧
      -C * a.eval rho + 2 * C * k.eval rho -
          Q.eval sigma * P.eval rho =
        -C * b.eval rho + C * ell.eval rho := by
  let u := Polynomial.X - Polynomial.C rho
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let JP := sixNodeDividedDifference P sigma
  let JQ := sixNodeDividedDifference Q sigma
  let JD := sixNodeDividedDifference D sigma
  let g := sigma - rho
  let SP := u * JQ + Polynomial.C (Q.eval sigma)
  let RP := Polynomial.C (Q.eval sigma) *
    (Polynomial.C g * JP - Polynomial.C (P.eval sigma))
  let A := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * (k + k) + RP
  let B := -Polynomial.C C * b + Polynomial.C zeta * K +
    Polynomial.C C * ell
  let L := Q * a + K * s + SP
  have hphaseOne' : K * Q * r + u * JD =
      D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    simpa [K, u, JD] using hphaseOne
  have hphaseTwo' :
      Polynomial.C C * k + K * r * Q + K * P * s +
          (u * JD + u * JD) =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell := by
    simpa [K, u, JD] using hphaseTwo
  have hfactorEval := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hphaseTwo'
  have hfactor :
      C * k.eval rho = D.eval rho * b.eval rho + C * ell.eval rho := by
    simpa [K, u] using hfactorEval
  have hfixedSwap : Q * P = D + Polynomial.C C := by
    simpa [mul_comm] using hfixed
  have hforceP : u * JD = P * SP + RP := by
    simpa [u, JP, JQ, JD, g, SP, RP] using
      (sixNode_pureRootNormal_forcing_decomposition
        (P := Q) (Q := P) (rho := rho) (sigma := sigma) hfixedSwap)
  have hD : D = P * Q - Polynomial.C C := by
    calc
      D = (D + Polynomial.C C) - Polynomial.C C := by ring
      _ = P * Q - Polynomial.C C := by rw [← hfixed]
  have hleft :
      Polynomial.C C * k + K * r * Q + K * P * s +
          (u * JD + u * JD) = P * L + A := by
    calc
      Polynomial.C C * k + K * r * Q + K * P * s +
            (u * JD + u * JD) =
          (K * Q * r + u * JD) + K * P * s +
            u * JD + Polynomial.C C * k := by ring
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + u * JD + Polynomial.C C * k := by
        rw [hphaseOne']
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + (P * SP + RP) + Polynomial.C C * k := by
        rw [hforceP]
      _ = P * L + A := by
        rw [hD]
        dsimp [L, A]
        ring
  have hright :
      D * b + Polynomial.C zeta * K + Polynomial.C C * ell =
        P * (Q * b) + B := by
    rw [hD]
    dsimp [B]
    ring
  have heq : P * L + A = P * (Q * b) + B := by
    calc
      P * L + A =
          Polynomial.C C * k + K * r * Q + K * P * s +
            (u * JD + u * JD) := hleft.symm
      _ = D * b + Polynomial.C zeta * K + Polynomial.C C * ell := hphaseTwo'
      _ = P * (Q * b) + B := hright
  have hA : A = P * (Q * b - L) + B := by
    calc
      A = (P * L + A) - P * L := by ring
      _ = (P * (Q * b) + B) - P * L := by rw [heq]
      _ = P * (Q * b - L) + B := by ring
  have hJPdeg : JP.natDegree ≤ 2 := by
    dsimp [JP]
    exact sixNodeDividedDifference_natDegree_le_two
      hP.natDegree_eq.le sigma
  have hRPinnerDeg :
      (Polynomial.C g * JP - Polynomial.C (P.eval sigma)).natDegree ≤ 2 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le g JP).trans hJPdeg
    · simp
  have hRPdeg : RP.natDegree ≤ 2 := by
    dsimp [RP]
    exact (Polynomial.natDegree_C_mul_le (Q.eval sigma)
      (Polynomial.C g * JP - Polynomial.C (P.eval sigma))).trans hRPinnerDeg
  have hKdeg : K.natDegree = 2 := by
    dsimp [K]
    exact ((Polynomial.isMonicOfDegree_X_sub_one rho).mul
      (Polynomial.isMonicOfDegree_X_sub_one sigma)).natDegree_eq
  have hAdeg : A.natDegree ≤ 2 := by
    dsimp [A]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · simpa using
            (Polynomial.natDegree_C_mul_le (-C) a).trans (ha.trans (by omega))
        · exact (Polynomial.natDegree_C_mul_le eta K).trans hKdeg.le
      · exact (Polynomial.natDegree_C_mul_le C (k + k)).trans
          ((Polynomial.natDegree_add_le k k).trans
            ((max_le hk hk).trans (by omega)))
    · exact hRPdeg
  have hBdeg : B.natDegree ≤ 2 := by
    dsimp [B]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simpa using
          (Polynomial.natDegree_C_mul_le (-C) b).trans (hb.trans (by omega))
      · exact (Polynomial.natDegree_C_mul_le zeta K).trans hKdeg.le
    · exact (Polynomial.natDegree_C_mul_le C ell).trans (hell.trans (by omega))
  have hdiv : P ∣ A - B := by
    refine ⟨Q * b - L, ?_⟩
    rw [hA]
    ring
  have hlow : A = B :=
    polynomial_eq_of_sub_dvd_monicCubic hP hAdeg hBdeg hdiv
  refine ⟨hfactor, ?_⟩
  have hRP_eval : RP.eval rho = -Q.eval sigma * P.eval rho := by
    dsimp [RP, JP, g]
    exact sixNode_pureRootNormal_forcing_representative_eval_first
      Q P rho sigma
  have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hlow
  rw [show A.eval rho =
      -C * a.eval rho + 2 * C * k.eval rho -
        Q.eval sigma * P.eval rho by
    simp only [A, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C]
    rw [hRP_eval]
    simp [K]
    ring] at heval
  simpa [B, K] using heval

/-- Solving the two response phases gives the exact ratio bracket in the linearized factor identity, at arbitrary separated root coordinates. -/
theorem sixNode_twoPhase_curvatureResponse_eval_first
    {P Q D a k b ell r s : Polynomial ℝ}
    {C eta zeta rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hphaseOne :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * r +
          (Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma =
        D * a +
          Polynomial.C eta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * r * Q +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * s +
          ((Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma +
            (Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma) =
        D * b +
          Polynomial.C zeta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell) :
    b.eval rho = P.eval sigma / P.eval rho + Q.eval sigma / Q.eval rho := by
  obtain ⟨hphaseOneFactor, hphaseOneReduced⟩ :=
    sixNode_phaseOne_curvatureResponse_rootEquations hQ hfixed ha hk hphaseOne
  obtain ⟨hphaseTwoFactor, hphaseTwoReduced⟩ :=
    sixNode_phaseTwo_curvatureResponse_rootEquations hP hfixed ha hk hb hell
      hphaseOne hphaseTwo
  have hfixedEval := sixNode_fixedSheet_eval (t := rho) hfixed
  exact sixNode_phaseTwo_response_evaluation
    hPrho hQrho hfixedEval hphaseOneReduced hphaseTwoReduced hphaseTwoFactor

/-- After the first-order root shear contributes the factor
`-D(sigma)/C`, the two-phase response is precisely the first root-curvature
coefficient. -/
theorem sixNode_twoPhase_curvatureResponse_scaled_eval_first
    {P Q D a k b ell r s : Polynomial ℝ}
    {C eta zeta rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hphaseOne :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * r +
          (Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma =
        D * a +
          Polynomial.C eta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * r * Q +
          ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * P * s +
          ((Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma +
            (Polynomial.X - Polynomial.C rho) *
              sixNodeDividedDifference D sigma) =
        D * b +
          Polynomial.C zeta *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * ell) :
    (-D.eval sigma / C) * b.eval rho =
      sixNodeFirstRootCurvature P Q D C rho sigma := by
  rw [sixNode_twoPhase_curvatureResponse_eval_first hP hQ hPrho hQrho
    hfixed ha hk hb hell hphaseOne hphaseTwo]
  rfl

end

end ProofProject
