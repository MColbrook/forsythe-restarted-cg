module

public import ProofProject.RestartFourCriticalReduction

@[expose] public section


namespace ProofProject

noncomputable section

open Matrix Polynomial Set

def restartFourGenericJ11 (q0 q1 q2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0],
    ![q0, 1, 0, 0],
    ![q1, 0, 1, 0],
    ![q2, 0, 0, 1]]

def restartFourGenericJ12
    (k w00 w01 w10 w11 w20 w21 : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  ![![k, 0, 0],
    ![0, w00, w01],
    ![0, w10, w11],
    ![0, w20, w21]]

def restartFourGenericJ21
    (p d00 d01 d02 d10 d11 d12 : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![p, 0, 0, 0],
    ![0, d00, d01, d02],
    ![0, d10, d11, d12]]

def restartFourGenericJ22
    (ac0 ac1 ell0 ell1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, ac0, ac1],
    ![ell0, 0, 0],
    ![ell1, 0, 0]]

def restartFourGenericBlockJacobian
    (k p q0 q1 q2 ac0 ac1
      w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12 : ℝ) :
    Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks
    (restartFourGenericJ11 q0 q1 q2)
    (restartFourGenericJ12 k w00 w01 w10 w11 w20 w21)
    (restartFourGenericJ21 p d00 d01 d02 d10 d11 d12)
    (restartFourGenericJ22 ac0 ac1 ell0 ell1)

def restartFourGenericThetaMatrix
    (theta k p ac0 ac1 ell0 ell1 g0 g1 t00 t01 t10 t11 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![theta - k * p, -ac0, -ac1],
    ![-(theta * ell0 + k * g0), theta - t00, -t01],
    ![-(theta * ell1 + k * g1), -t10, theta - t11]]

lemma restartFourGenericThetaMatrix_det
    (theta k p ac0 ac1 ell0 ell1 g0 g1 t00 t01 t10 t11 : ℝ)
    (hnormal : ac0 + ac1 = 0)
    (hrow0 : t00 + t01 = 2)
    (hrow1 : t10 + t11 = 2) :
    (restartFourGenericThetaMatrix theta k p ac0 ac1 ell0 ell1
      g0 g1 t00 t01 t10 t11).det =
      (theta - 2) *
        (theta ^ 2 -
          (k * p + ac0 * (ell0 - ell1) + (2 - (t01 + t10))) * theta +
          k * ((2 - (t01 + t10)) * p - ac0 * (g0 - g1))) := by
  have hac1 : ac1 = -ac0 := by linarith
  have ht00 : t00 = 2 - t01 := by linarith
  have ht11 : t11 = 2 - t10 := by linarith
  rw [hac1, ht00, ht11, Matrix.det_fin_three]
  simp [restartFourGenericThetaMatrix]
  ring

def restartFourGenericExpectedCharpoly
    (k p ac0 ell0 ell1
      q0 q1 q2
      d00 d01 d02 d10 d11 d12
      w00 w01 w10 w11 w20 w21 : ℝ) : Polynomial ℝ :=
  let t01 := d00 * w01 + d01 * w11 + d02 * w21
  let t10 := d10 * w00 + d11 * w10 + d12 * w20
  let d := 2 - (t01 + t10)
  let g0 := d00 * q0 + d01 * q1 + d02 * q2
  let g1 := d10 * q0 + d11 * q1 + d12 * q2
  let tau := k * p + ac0 * (ell0 - ell1) + d
  let kth := k * (d * p - ac0 * (g0 - g1))
  let theta := X * (X - C 1)
  (X + C 1) * (X - C 1) * (X - C 2) *
    (theta ^ 2 - C tau * theta + C kth)

lemma restartFourGenericBlockJacobian_eval_charpoly
    (k p q0 q1 q2 ac0 ac1
      w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12 t : ℝ)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    (restartFourGenericBlockJacobian
      k p q0 q1 q2 ac0 ac1 w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12).charpoly.eval t =
      (t - 1) *
        (restartFourGenericThetaMatrix (t * (t - 1)) k p ac0 ac1 ell0 ell1
          (d00 * q0 + d01 * q1 + d02 * q2)
          (d10 * q0 + d11 * q1 + d12 * q2)
          (d00 * w00 + d01 * w10 + d02 * w20)
          (d00 * w01 + d01 * w11 + d02 * w21)
          (d10 * w00 + d11 * w10 + d12 * w20)
          (d10 * w01 + d11 * w11 + d12 * w21)).det := by
  let s := t - 1
  have hs : s ≠ 0 := sub_ne_zero.mpr ht1
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![t, 0, 0, 0],
      ![-q0, s, 0, 0],
      ![-q1, 0, s, 0],
      ![-q2, 0, 0, s]]
  let B : Matrix (Fin 4) (Fin 3) ℝ :=
    ![![-k, 0, 0],
      ![0, -w00, -w01],
      ![0, -w10, -w11],
      ![0, -w20, -w21]]
  let Cb : Matrix (Fin 3) (Fin 4) ℝ :=
    ![![-p, 0, 0, 0],
      ![0, -d00, -d01, -d02],
      ![0, -d10, -d11, -d12]]
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![s, -ac0, -ac1],
      ![-ell0, t, 0],
      ![-ell1, 0, t]]
  let Ainv : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1 / t, 0, 0, 0],
      ![q0 / (t * s), 1 / s, 0, 0],
      ![q1 / (t * s), 0, 1 / s, 0],
      ![q2 / (t * s), 0, 0, 1 / s]]
  have hAinv : Ainv * A = 1 := by
    ext i j
    change (∑ x, Ainv i x * A x j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    fin_cases i <;> fin_cases j <;>
      simp [Ainv, A, Fin.sum_univ_succ, ht0, hs] <;>
      field_simp <;> ring
  letI : Invertible A := invertibleOfLeftInverse A Ainv hAinv
  have hinv : ⅟A = Ainv := invOf_eq_left_inv hAinv
  have hscalar :
      Matrix.scalar (Fin 4 ⊕ Fin 3) t =
        Matrix.fromBlocks (Matrix.scalar (Fin 4) t) 0 0
          (Matrix.scalar (Fin 3) t) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hA :
      Matrix.scalar (Fin 4) t - restartFourGenericJ11 q0 q1 q2 = A := by
    ext i j
    rw [Matrix.sub_apply, Matrix.scalar_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A, s, restartFourGenericJ11]
  have hB :
      -restartFourGenericJ12 k w00 w01 w10 w11 w20 w21 = B := by
    ext i j
    rw [Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;>
      simp [B, restartFourGenericJ12]
  have hCb :
      -restartFourGenericJ21 p d00 d01 d02 d10 d11 d12 = Cb := by
    ext i j
    rw [Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Cb, restartFourGenericJ21]
  have hD :
      Matrix.scalar (Fin 3) t -
          restartFourGenericJ22 ac0 ac1 ell0 ell1 = D := by
    ext i j
    rw [Matrix.sub_apply, Matrix.scalar_apply]
    fin_cases i <;> fin_cases j <;>
      simp [D, s, restartFourGenericJ22]
  have hblocks :
      Matrix.scalar (Fin 4 ⊕ Fin 3) t -
          restartFourGenericBlockJacobian
            k p q0 q1 q2 ac0 ac1 w00 w01 w10 w11 w20 w21
            ell0 ell1 d00 d01 d02 d10 d11 d12 =
        Matrix.fromBlocks A B Cb D := by
    have hA' :
        Matrix.scalar (Fin 4) t + -restartFourGenericJ11 q0 q1 q2 = A := by
      simpa [sub_eq_add_neg] using hA
    have hD' :
        Matrix.scalar (Fin 3) t +
          -restartFourGenericJ22 ac0 ac1 ell0 ell1 = D := by
      simpa [sub_eq_add_neg] using hD
    rw [hscalar, restartFourGenericBlockJacobian, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    rw [hA', hB, hCb, hD']
    simp
  rw [Matrix.eval_charpoly, hblocks, Matrix.det_fromBlocks₁₁, hinv]
  have hAdet : A.det = t * s ^ 3 := by
    have hminor : A.submatrix Fin.succ Fin.succ =
        ![![s, 0, 0], ![0, s, 0], ![0, 0, s]] := by
      ext i j
      rw [Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [A, s]
    have hrow (j : Fin 4) : A 0 j = if j = 0 then t else 0 := by
      fin_cases j <;> simp [A]
    rw [Matrix.det_succ_row_zero]
    simp [hrow]
    left
    rw [Matrix.det_fin_three]
    rw [hminor]
    simp
    ring
  rw [hAdet]
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![s - p * k / t, -ac0, -ac1],
          ![-ell0 - k * (d00 * q0 + d01 * q1 + d02 * q2) / (t * s),
            t - (d00 * w00 + d01 * w10 + d02 * w20) / s,
            -(d00 * w01 + d01 * w11 + d02 * w21) / s],
          ![-ell1 - k * (d10 * q0 + d11 * q1 + d12 * q2) / (t * s),
            -(d10 * w00 + d11 * w10 + d12 * w20) / s,
            t - (d10 * w01 + d11 * w11 + d12 * w21) / s]]
  have hschur : D - Cb * Ainv * B = S := by
    ext i j
    change D i j -
      (∑ x, (∑ y, Cb i y * Ainv y x) * B x j) = _
    fin_cases i <;> fin_cases j <;>
      simp [S, D, Cb, Ainv, B, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  rw [hschur]
  rw [Matrix.det_fin_three S,
    Matrix.det_fin_three
      (restartFourGenericThetaMatrix (t * (t - 1)) k p ac0 ac1 ell0 ell1
        (d00 * q0 + d01 * q1 + d02 * q2)
        (d10 * q0 + d11 * q1 + d12 * q2)
        (d00 * w00 + d01 * w10 + d02 * w20)
        (d00 * w01 + d01 * w11 + d02 * w21)
        (d10 * w00 + d11 * w10 + d12 * w20)
        (d10 * w01 + d11 * w11 + d12 * w21))]
  simp [S, restartFourGenericThetaMatrix, s]
  field_simp [ht0, hs]
  ring

theorem restartFourGenericBlockJacobian_charpoly
    (k p q0 q1 q2 ac0 ac1
      w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12 : ℝ)
    (hnormal : ac0 + ac1 = 0)
    (hrow0 :
      (d00 * w00 + d01 * w10 + d02 * w20) +
        (d00 * w01 + d01 * w11 + d02 * w21) = 2)
    (hrow1 :
      (d10 * w00 + d11 * w10 + d12 * w20) +
        (d10 * w01 + d11 * w11 + d12 * w21) = 2) :
    (restartFourGenericBlockJacobian
      k p q0 q1 q2 ac0 ac1 w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12).charpoly =
      restartFourGenericExpectedCharpoly
        k p ac0 ell0 ell1 q0 q1 q2 d00 d01 d02 d10 d11 d12
        w00 w01 w10 w11 w20 w21 := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinfinite : Set.Infinite ({0, 1} : Set ℝ)ᶜ :=
    (Set.toFinite ({0, 1} : Set ℝ)).infinite_compl
  apply hinfinite.mono
  intro t ht
  have ht' : t ≠ 0 ∧ t ≠ 1 := by simpa using ht
  have ht0 : t ≠ 0 := ht'.1
  have ht1 : t ≠ 1 := ht'.2
  simp only [Set.mem_ofPred_eq]
  rw [restartFourGenericBlockJacobian_eval_charpoly _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ ht0 ht1]
  rw [restartFourGenericThetaMatrix_det _ _ _ _ _ _ _ _ _ _ _ _ _
    hnormal hrow0 hrow1]
  simp [restartFourGenericExpectedCharpoly, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow]
  ring

end

end ProofProject
