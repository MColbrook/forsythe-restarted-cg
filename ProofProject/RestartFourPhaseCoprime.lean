module

public import ProofProject.RestartFourPhaseCoprimeArithmetic

@[expose] public section


/-!
# Coprime phase-coordinate splitting for restart four

This is the exact finite-dimensional algebra in the coprime splitting. On the specified
parameter interval the two displayed quartics have no common root, so
`(p,q) ↦ Q*p + P*q` is an isomorphism from two cubic-variation spaces to
the space of polynomials of degree below eight.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The linear map in the coprime splitting, with the degree bounds built into its type. -/
def restartFourPhaseSplittingLinearMap (q : ℝ) :
    (Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4) →ₗ[ℝ]
      Polynomial.degreeLT ℝ 8 where
  toFun pq := ⟨restartFourQ q * pq.1.1 + restartFourP * pq.2.1, by
    rw [Polynomial.mem_degreeLT]
    by_cases hzero :
        restartFourQ q * pq.1.1 + restartFourP * pq.2.1 = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    apply (Polynomial.natDegree_lt_iff_degree_lt hzero).1
    have hp : pq.1.1.natDegree < 4 := by
      by_cases hz : pq.1.1 = 0
      · simp [hz]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp pq.1.2)
    have hq : pq.2.1.natDegree < 4 := by
      by_cases hz : pq.2.1 = 0
      · simp [hz]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp pq.2.2)
    calc
      (restartFourQ q * pq.1.1 + restartFourP * pq.2.1).natDegree ≤
          max (restartFourQ q * pq.1.1).natDegree
            (restartFourP * pq.2.1).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ max ((restartFourQ q).natDegree + pq.1.1.natDegree)
          (restartFourP.natDegree + pq.2.1.natDegree) :=
        max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le
      _ < 8 := by
        rw [(restartFourQ_isMonicOfDegree q).natDegree_eq,
          restartFourP_isMonicOfDegree.natDegree_eq]
        omega⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    ring
  map_smul' c x := by
    apply Subtype.ext
    change restartFourQ q * (c • x.1.1) + restartFourP * (c • x.2.1) =
      c • (restartFourQ q * x.1.1 + restartFourP * x.2.1)
    simp only [Polynomial.smul_eq_C_mul]
    ring

/-- Coprimality and the strict degree bounds make the map in injective. -/
theorem restartFourPhaseSplittingLinearMap_injective
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    Function.Injective (restartFourPhaseSplittingLinearMap q) := by
  intro x y hxy
  let d := x - y
  have hdmap : restartFourPhaseSplittingLinearMap q d = 0 := by
    dsimp [d]
    rw [map_sub, hxy, sub_self]
  have hpoly : restartFourQ q * d.1.1 + restartFourP * d.2.1 = 0 :=
    congrArg Subtype.val hdmap
  have hcoprime := restartFourP_coprime_restartFourQ_of_mem hq
  have hPdvd : restartFourP ∣ d.1.1 := by
    apply hcoprime.dvd_of_dvd_mul_left
    refine ⟨-d.2.1, ?_⟩
    linear_combination hpoly
  have hpzero : d.1.1 = 0 := by
    by_cases hp : d.1.1 = 0
    · exact hp
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hPdvd
    rw [restartFourP_isMonicOfDegree.natDegree_eq]
    exact (Polynomial.natDegree_lt_iff_degree_lt hp).2
      (Polynomial.mem_degreeLT.mp d.1.2)
  have hQdvd : restartFourQ q ∣ d.2.1 := by
    apply hcoprime.symm.dvd_of_dvd_mul_left
    refine ⟨-d.1.1, ?_⟩
    linear_combination hpoly
  have hqzero : d.2.1 = 0 := by
    by_cases hqzero : d.2.1 = 0
    · exact hqzero
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hQdvd
    rw [(restartFourQ_isMonicOfDegree q).natDegree_eq]
    exact (Polynomial.natDegree_lt_iff_degree_lt hqzero).2
      (Polynomial.mem_degreeLT.mp d.2.2)
  apply sub_eq_zero.mp
  change d = 0
  apply Prod.ext
  · exact Subtype.ext hpzero
  · exact Subtype.ext hqzero

/-- Exact bijectivity of the coprime splitting: every polynomial of degree below eight
has a unique split `Q_q * p + P * q₁` with both variations of degree below
four. -/
theorem restartFour_existsUnique_phaseSplitting
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    {R : Polynomial ℝ} (hR : R.degree < 8) :
    ∃! pq : Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4,
      restartFourQ q * pq.1.1 + restartFourP * pq.2.1 = R := by
  let L := restartFourPhaseSplittingLinearMap q
  have hinj : Function.Injective L :=
    restartFourPhaseSplittingLinearMap_injective hq
  have hfinrank :
      Module.finrank ℝ
          (Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4) =
        Module.finrank ℝ (Polynomial.degreeLT ℝ 8) := by
    rw [Module.finrank_prod]
    have h4 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 4)
    have h8 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 8)
    rw [h4, h8]
    simp
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  let r8 : Polynomial.degreeLT ℝ 8 := ⟨R, by
    simpa [Polynomial.mem_degreeLT] using hR⟩
  obtain ⟨pq, hpq⟩ := hsurj r8
  refine ⟨pq, congrArg Subtype.val hpq, ?_⟩
  intro ab hab
  apply hinj
  apply Subtype.ext
  exact hab.trans (congrArg Subtype.val hpq).symm

end

end ProofProject
