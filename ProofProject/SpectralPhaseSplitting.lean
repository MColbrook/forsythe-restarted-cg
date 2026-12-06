module

public import ProofProject.SpectralCanonicalFixedSheet
public import ProofProject.RestartFourPhaseCoprime
public import ProofProject.RestartFourCertifiedFixedSheet

@[expose] public section


/-!
# Arbitrary-degree coprime phase splitting

This is the dimension-independent algebraic core of the coprime splitting. For two
coprime monic degree-`r` phase polynomials, every polynomial of degree below
`2*r` has a unique representation `Q*p + P*q` with both variations of
degree below `r`.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The generic phase-splitting map from the coprime splitting. -/
def scalarPhaseSplittingLinearMap {r : ℕ} (P Q : ℝ[X])
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r) :
    (Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r) →ₗ[ℝ]
      Polynomial.degreeLT ℝ (2 * r) where
  toFun pq := ⟨Q * pq.1.1 + P * pq.2.1, by
    by_cases hr : r = 0
    · subst r
      have hpzero : pq.1.1 = 0 := by
        apply Polynomial.degree_eq_bot.mp
        exact Nat.WithBot.lt_zero_iff.mp
          (Polynomial.mem_degreeLT.mp pq.1.2)
      have hqzero : pq.2.1 = 0 := by
        apply Polynomial.degree_eq_bot.mp
        exact Nat.WithBot.lt_zero_iff.mp
          (Polynomial.mem_degreeLT.mp pq.2.2)
      simp [hpzero, hqzero]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [Polynomial.mem_degreeLT]
    by_cases hzero : Q * pq.1.1 + P * pq.2.1 = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    apply (Polynomial.natDegree_lt_iff_degree_lt hzero).1
    have hp : pq.1.1.natDegree < r := by
      by_cases hz : pq.1.1 = 0
      · simp [hz, hrpos]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp pq.1.2)
    have hq : pq.2.1.natDegree < r := by
      by_cases hz : pq.2.1 = 0
      · simp [hz, hrpos]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp pq.2.2)
    calc
      (Q * pq.1.1 + P * pq.2.1).natDegree ≤
          max (Q * pq.1.1).natDegree (P * pq.2.1).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ max (Q.natDegree + pq.1.1.natDegree)
          (P.natDegree + pq.2.1.natDegree) :=
        max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le
      _ < 2 * r := by
        rw [hP.natDegree_eq, hQ.natDegree_eq]
        omega⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    ring
  map_smul' c x := by
    apply Subtype.ext
    change Q * (c • x.1.1) + P * (c • x.2.1) =
      c • (Q * x.1.1 + P * x.2.1)
    simp only [Polynomial.smul_eq_C_mul]
    ring

/-- Coprimality and strict degree bounds make the generic phase splitting
injective. -/
theorem scalarPhaseSplittingLinearMap_injective
    {r : ℕ} {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (hcoprime : IsCoprime P Q) :
    Function.Injective (scalarPhaseSplittingLinearMap P Q hP hQ) := by
  intro x y hxy
  let d := x - y
  have hdmap : scalarPhaseSplittingLinearMap P Q hP hQ d = 0 := by
    dsimp [d]
    rw [map_sub, hxy, sub_self]
  have hpoly : Q * d.1.1 + P * d.2.1 = 0 :=
    congrArg Subtype.val hdmap
  have hPdvd : P ∣ d.1.1 := by
    apply hcoprime.dvd_of_dvd_mul_left
    refine ⟨-d.2.1, ?_⟩
    linear_combination hpoly
  have hpzero : d.1.1 = 0 := by
    by_cases hp : d.1.1 = 0
    · exact hp
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hPdvd
    rw [hP.natDegree_eq]
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).2
      (Polynomial.mem_degreeLT.mp d.1.2)
  have hQdvd : Q ∣ d.2.1 := by
    apply hcoprime.symm.dvd_of_dvd_mul_left
    refine ⟨-d.1.1, ?_⟩
    linear_combination hpoly
  have hqzero : d.2.1 = 0 := by
    by_cases hq : d.2.1 = 0
    · exact hq
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hQdvd
    rw [hQ.natDegree_eq]
    exact (Polynomial.natDegree_lt_iff_degree_lt hq).2
      (Polynomial.mem_degreeLT.mp d.2.2)
  apply sub_eq_zero.mp
  change d = 0
  exact Prod.ext (Subtype.ext hpzero) (Subtype.ext hqzero)

/-- Exact bijectivity of coprime splitting in arbitrary degree. -/
theorem existsUnique_scalarPhaseSplitting
    {r : ℕ} {P Q R : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (hcoprime : IsCoprime P Q) (hR : R.degree < 2 * r) :
    ∃! pq : Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r,
      Q * pq.1.1 + P * pq.2.1 = R := by
  let L := scalarPhaseSplittingLinearMap P Q hP hQ
  have hinj : Function.Injective L :=
    scalarPhaseSplittingLinearMap_injective hP hQ hcoprime
  have hfinrank :
      Module.finrank ℝ
          (Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r) =
        Module.finrank ℝ (Polynomial.degreeLT ℝ (2 * r)) := by
    rw [Module.finrank_prod]
    have hr := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ r)
    have h2r :=
      LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ (2 * r))
    rw [hr, h2r]
    simp [Module.finrank_pi, two_mul]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  let target : Polynomial.degreeLT ℝ (2 * r) :=
    ⟨R, by simpa [Polynomial.mem_degreeLT] using hR⟩
  obtain ⟨pq, hpq⟩ := hsurj target
  refine ⟨pq, congrArg Subtype.val hpq, ?_⟩
  intro ab hab
  apply hinj
  apply Subtype.ext
  exact hab.trans (congrArg Subtype.val hpq).symm

/-! ## Coprimality under one-step elevation -/

/-- The two elevated phase polynomials remain coprime as soon as the old
pair is coprime and neither newly adjoined root hits the opposite old
factor. This is the exact algebra behind the last sentence of the degree elevation. -/
theorem oneStepElevatedP_coprime_oneStepElevatedQ
    {P Q : ℝ[X]} {R : ℝ}
    (hcoprime : IsCoprime P Q)
    (hPnew : P.eval (R + 1) ≠ 0)
    (hQnew : Q.eval R ≠ 0) :
    IsCoprime (oneStepElevatedP R P) (oneStepElevatedQ R Q) := by
  have hlinear : IsCoprime (X - C R) (X - C (R + 1)) := by
    apply isCoprime_X_sub_C_of_eval_ne_zero
    simp
  have hleftQ : IsCoprime (X - C R) Q :=
    isCoprime_X_sub_C_of_eval_ne_zero R Q hQnew
  have hPright : IsCoprime P (X - C (R + 1)) :=
    (isCoprime_X_sub_C_of_eval_ne_zero (R + 1) P hPnew).symm
  unfold oneStepElevatedP oneStepElevatedQ
  exact (hlinear.mul_right hleftQ).mul_left
    (hPright.mul_right hcoprime)

/-- Nonvanishing at the normalization origin is preserved by the elevated
`P` factor away from zero distance. -/
theorem oneStepElevatedP_eval_zero_ne
    {P : ℝ[X]} {R : ℝ} (hR : R ≠ 0) (hP : P.eval 0 ≠ 0) :
    (oneStepElevatedP R P).eval 0 ≠ 0 := by
  simp [oneStepElevatedP, hR, hP]

/-- Nonvanishing at the normalization origin is preserved by the elevated
`Q` factor away from distance `-1`. -/
theorem oneStepElevatedQ_eval_zero_ne
    {Q : ℝ[X]} {R : ℝ} (hR : R + 1 ≠ 0) (hQ : Q.eval 0 ≠ 0) :
    (oneStepElevatedQ R Q).eval 0 ≠ 0 := by
  have hfactor : -1 + -R ≠ 0 := by
    intro hzero
    apply hR
    linarith
  simp [oneStepElevatedQ, hfactor, hQ]

/-! ## Certified restart-four base facts -/

/-- The specified restart-four phases satisfy the coprimality hypothesis needed
by the generic phase-splitting theorem. -/
theorem restartFourCertifiedPhase_coprime
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    IsCoprime restartFourP (restartFourQ d.qStar) :=
  restartFourP_coprime_restartFourQ_of_mem hd.2.2.2.2.2.2.1

/-- Both specified restart-four phases are regular at the residual
normalization origin. -/
theorem restartFourCertifiedPhase_eval_zero_ne
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourP.eval 0 ≠ 0 ∧ (restartFourQ d.qStar).eval 0 ≠ 0 :=
  ⟨restartFourP_eval_zero_ne,
    restartFourQ_eval_zero_ne_of_mem hd.2.2.2.2.2.2.1⟩

end

end ProofProject
