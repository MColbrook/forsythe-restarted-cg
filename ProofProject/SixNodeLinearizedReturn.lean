module

public import ProofProject.SixNodeRootNormal

@[expose] public section


/-!
# The clean six-node linearized return

This file formalizes the exact coefficient calculation.
It is a statement about first variations satisfying the
linearized factor equations. Connecting those equations to the derivative
of the actual finite-moment return map is a separate analytic step.
-/

namespace ProofProject

noncomputable section

/-- On a clean coprime cubic sheet, multiplication by the two cubics maps a
pair of quadratic variations to a polynomial of degree below six. -/
def sixNodeCubicSplittingLinearMap
    (P Q : Polynomial ℝ)
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3) :
    (Polynomial.degreeLT ℝ 3 × Polynomial.degreeLT ℝ 3) →ₗ[ℝ]
      Polynomial.degreeLT ℝ 6 where
  toFun x := ⟨Q * x.1.1 + P * x.2.1, by
    rw [Polynomial.mem_degreeLT]
    by_cases hzero : Q * x.1.1 + P * x.2.1 = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    apply (Polynomial.natDegree_lt_iff_degree_lt hzero).1
    have hx1 : x.1.1.natDegree < 3 := by
      by_cases hz : x.1.1 = 0
      · simp [hz]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp x.1.2)
    have hx2 : x.2.1.natDegree < 3 := by
      by_cases hz : x.2.1 = 0
      · simp [hz]
      exact (Polynomial.natDegree_lt_iff_degree_lt hz).2
        (Polynomial.mem_degreeLT.mp x.2.2)
    calc
      (Q * x.1.1 + P * x.2.1).natDegree ≤
          max (Q * x.1.1).natDegree (P * x.2.1).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ max (Q.natDegree + x.1.1.natDegree)
          (P.natDegree + x.2.1.natDegree) :=
        max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le
      _ < 6 := by rw [hQ.natDegree_eq, hP.natDegree_eq]; omega⟩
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

/-- The clean cubic-splitting map is injective. -/
theorem sixNodeCubicSplittingLinearMap_injective
    {P Q : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q) :
    Function.Injective (sixNodeCubicSplittingLinearMap P Q hP hQ) := by
  intro x y hxy
  let d := x - y
  have hdmap : sixNodeCubicSplittingLinearMap P Q hP hQ d = 0 := by
    dsimp [d]
    rw [map_sub, hxy, sub_self]
  have hpoly : Q * d.1.1 + P * d.2.1 = 0 := by
    exact congrArg Subtype.val hdmap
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
  apply Prod.ext
  · exact Subtype.ext hpzero
  · exact Subtype.ext hqzero

/-- A polynomial of degree below six splits uniquely as `Q*p + P*q` with
quadratic `p,q` on a clean coprime sheet. This is the linearized factor identity. -/
theorem sixNode_existsUnique_cubicSplitting
    {P Q R : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q)
    (hR : R.degree < 6) :
    ∃! pq : Polynomial.degreeLT ℝ 3 × Polynomial.degreeLT ℝ 3,
      Q * pq.1.1 + P * pq.2.1 = R := by
  let L := sixNodeCubicSplittingLinearMap P Q hP hQ
  have hinj : Function.Injective L :=
    sixNodeCubicSplittingLinearMap_injective hP hQ hcoprime
  have hfinrank :
      Module.finrank ℝ
          (Polynomial.degreeLT ℝ 3 × Polynomial.degreeLT ℝ 3) =
        Module.finrank ℝ (Polynomial.degreeLT ℝ 6) := by
    rw [Module.finrank_prod]
    have h3 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 3)
    have h6 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 6)
    rw [h3, h6]
    simp
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  let r6 : Polynomial.degreeLT ℝ 6 := ⟨R, by
    simpa [Polynomial.mem_degreeLT] using hR⟩
  obtain ⟨pq, hpq⟩ := hsurj r6
  refine ⟨pq, ?_, ?_⟩
  · exact congrArg Subtype.val hpq
  · intro ab hab
    apply hinj
    apply Subtype.ext
    exact hab.trans (congrArg Subtype.val hpq).symm

/-- The affine monic-factor variation at phase `j` in the linearized chain. -/
def sixNodeLinearizedFactorVariation
    (c : ℝ) (j : ℕ) (r : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (-(j : ℝ) / c) * r

/-- The division identity used in the clean first-jet calculation. -/
theorem sixNode_factorQuotient_remainder_identity
    (K D u : Polynomial ℝ) :
    D * u = K * ((D * u) /ₘ K) + sixNodeFactorRemainder K (D * u) := by
  have h := Polynomial.modByMonic_add_div (D * u) K
  simpa [sixNodeFactorRemainder, add_comm] using h.symm

/-- Every phase of the formal chain satisfies the same linearized factor
identity. Taking `j=0,1,2` is exactly. -/
theorem sixNode_linearized_phase_identity
    {K D u R r P Q p q : Polynomial ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdivision : D * u = K * R + r)
    (hcubic : Q * p + P * q = R)
    (j : ℕ) :
    Polynomial.C c * sixNodeLinearizedFactorVariation c j r +
        K * (p * Q + P * q) =
      D * u +
        Polynomial.C c * sixNodeLinearizedFactorVariation c (j + 1) r := by
  have hKR : K * R = D * u - r := by
    linear_combination -hdivision
  rw [show p * Q + P * q = R by
    calc
      p * Q + P * q = Q * p + P * q := by ring
      _ = R := hcubic]
  rw [hKR]
  unfold sixNodeLinearizedFactorVariation
  have hscale (n : ℕ) :
      Polynomial.C c * Polynomial.C (-(n : ℝ) / c) =
        Polynomial.C (-(n : ℝ)) := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [hc]
  rw [← mul_assoc, hscale j, ← mul_assoc, hscale (j + 1)]
  simp only [Nat.cast_add, Nat.cast_one, map_neg, map_add, map_one]
  ring

/-- The three instances of the phase identity used by the two-block return. -/
theorem sixNode_linearized_three_phase_chain
    {K D u R r P Q p q : Polynomial ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdivision : D * u = K * R + r)
    (hcubic : Q * p + P * q = R) :
    (Polynomial.C c * sixNodeLinearizedFactorVariation c 0 r +
          K * (p * Q + P * q) =
        D * u + Polynomial.C c * sixNodeLinearizedFactorVariation c 1 r) ∧
    (Polynomial.C c * sixNodeLinearizedFactorVariation c 1 r +
          K * (q * P + Q * p) =
        D * u + Polynomial.C c * sixNodeLinearizedFactorVariation c 2 r) ∧
    (Polynomial.C c * sixNodeLinearizedFactorVariation c 2 r +
          K * (p * Q + P * q) =
        D * u + Polynomial.C c * sixNodeLinearizedFactorVariation c 3 r) := by
  refine ⟨sixNode_linearized_phase_identity hc hdivision hcubic 0, ?_,
    sixNode_linearized_phase_identity hc hdivision hcubic 2⟩
  simpa [add_comm, mul_comm] using
    sixNode_linearized_phase_identity hc hdivision hcubic 1

/-- After two blocks the cubic and affine normal first variations return,
whereas the monic quadratic acquires the exact shear
`-(2/c) * rem_K(D*u)`. -/
theorem sixNode_linearized_twoBlock_output
    {K D u P Q p q : Polynomial ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hcubic :
      Q * p + P * q = (D * u) /ₘ K) :
    let r := sixNodeFactorRemainder K (D * u)
    p = p ∧ u = u ∧
      sixNodeLinearizedFactorVariation c 2 r -
          sixNodeLinearizedFactorVariation c 0 r =
        Polynomial.C (-(2 : ℝ) / c) * r ∧
      (Polynomial.C c * sixNodeLinearizedFactorVariation c 0 r +
            K * (p * Q + P * q) =
          D * u + Polynomial.C c * sixNodeLinearizedFactorVariation c 1 r) ∧
      (Polynomial.C c * sixNodeLinearizedFactorVariation c 1 r +
            K * (q * P + Q * p) =
          D * u + Polynomial.C c * sixNodeLinearizedFactorVariation c 2 r) := by
  dsimp only
  let r := sixNodeFactorRemainder K (D * u)
  have hdivision : D * u = K * ((D * u) /ₘ K) + r := by
    exact sixNode_factorQuotient_remainder_identity K D u
  have hchain := sixNode_linearized_three_phase_chain hc hdivision hcubic
  refine ⟨rfl, rfl, ?_, hchain.1, hchain.2.1⟩
  unfold sixNodeLinearizedFactorVariation
  simp only [Nat.cast_ofNat, Nat.cast_zero, neg_zero, zero_div,
    Polynomial.C_0, zero_mul, sub_zero]

end

end ProofProject
