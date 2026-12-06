module

public import ProofProject.RestartFourPhaseExplicitCoordinates

@[expose] public section


/-!
# The coefficient-to-factor coordinate map at restart four

The incoming state is the recovery root together with the four lower
coefficients of its monic quartic. The outgoing quartic is the actual
canonical squared-phase partner, and the target is the recovery root
together with the four exact factor coordinates `(U,C,H₀,H₁)`.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- A monic polynomial is reconstructed exactly from its lower
coefficients. -/
theorem generalMonicPolynomial_lowerCoefficients_eq
    {r : ℕ} {P : ℝ[X]} (hr : 0 < r)
    (hP : IsMonicOfDegree P r) :
    generalMonicPolynomial r (fun j : Fin r ↦ P.coeff (j : ℕ)) = P := by
  have hG := generalMonicPolynomial_isMonicOfDegree hr
    (fun j : Fin r ↦ P.coeff (j : ℕ))
  apply Polynomial.ext
  intro n
  by_cases hn : n < r
  · let j : Fin r := ⟨n, hn⟩
    change (generalMonicPolynomial r
      (fun j : Fin r ↦ P.coeff (j : ℕ))).coeff (j : ℕ) = P.coeff (j : ℕ)
    exact generalMonicPolynomial_coeff_fin _ _
  by_cases heq : n = r
  · subst n
    exact ((isMonicOfDegree_iff _ r).mp hG).2.trans
      ((isMonicOfDegree_iff _ r).mp hP).2.symm
  · have hrn : r < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq.trans_lt hrn),
      coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hrn)]

/-- The coefficient state representing the displayed fixed-sheet phase
`P` at recovery root `a`. -/
def restartFourPhaseCoefficientBase (a : ℝ) :
    RestartFourPhaseCoefficientState :=
  (a, fun j : Fin 4 ↦ restartFourP.coeff (j : ℕ))

@[simp] theorem restartFourPhaseCoefficientBase_polynomial (a : ℝ) :
    generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2 =
      restartFourP := by
  exact generalMonicPolynomial_lowerCoefficients_eq
    (by norm_num) restartFourP_isMonicOfDegree

/-- The actual canonical partner of the incoming coefficient state. -/
def restartFourPhaseCoefficientPartner
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : ℝ[X] :=
  restartFourPhasePartnerPolynomial d q c.1
    (generalMonicPolynomial 4 c.2)

/-- The phase-coordinate map `(a,A) ↦ (a,U,C,H₀,H₁)`. -/
def restartFourPhaseCoordinateMap
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) :
    RestartFourPhaseCoefficientState :=
  (c.1, restartFourPhaseExplicitCoordinates d q c.1
    (generalMonicPolynomial 4 c.2)
    (restartFourPhaseCoefficientPartner d q c))

/-- At the displayed fixed sheet, the actual partner is exactly `Q`. -/
theorem restartFourPhaseCoefficientPartner_base_eq_Q
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseCoefficientPartner d q
        (restartFourPhaseCoefficientBase a) = restartFourQ q := by
  change restartFourPhasePartnerPolynomial d q a
    (generalMonicPolynomial 4
      (fun j : Fin 4 ↦ restartFourP.coeff (j : ℕ))) = restartFourQ q
  rw [generalMonicPolynomial_lowerCoefficients_eq
    (by norm_num) restartFourP_isMonicOfDegree]
  exact restartFourPhasePartnerPolynomial_P_eq_Q hfactor hcore hdetQ

/-- The coordinate map has the exact advertised fixed-sheet value. -/
theorem restartFourPhaseCoordinateMap_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseCoordinateMap d q
        (restartFourPhaseCoefficientBase a) =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
  have hB := restartFourPhaseCoefficientPartner_base_eq_Q
    hfactor hcore hdetQ
  have hqr := restartFourPhaseFactor_fixedSheet_quotient_remainder
    (d := d) (q := q) (a := a) hfactor
  have hrem :
      (restartFourPhaseFactorRemainder d q a restartFourP
        (restartFourQ q)).natDegree ≤ 1 := by
    rw [hqr.2]
    exact (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_C restartFourC).le
        (natDegree_X_sub_C_le a))).trans (by omega)
  have hexp := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    restartFourP_isMonicOfDegree (restartFourQ_isMonicOfDegree q) hrem
  have hfixed := restartFourPhaseFactor_fixedSheet_coordinates
    (d := d) (q := q) (a := a) hfactor
  apply Prod.ext
  · rfl
  · rw [restartFourPhaseCoordinateMap]
    simp only [restartFourPhaseCoefficientBase]
    have hB' : restartFourPhaseCoefficientPartner d q
        (a, fun j : Fin 4 ↦ restartFourP.coeff (j : ℕ)) =
        restartFourQ q := by
      simpa [restartFourPhaseCoefficientBase] using hB
    rw [generalMonicPolynomial_lowerCoefficients_eq
        (by norm_num) restartFourP_isMonicOfDegree,
      hB', hexp]
    funext j
    fin_cases j <;> simp [hfixed.1, hfixed.2.1, hfixed.2.2.1]

end

end ProofProject
