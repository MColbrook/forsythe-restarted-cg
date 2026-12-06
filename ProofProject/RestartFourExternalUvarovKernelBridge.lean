module

public import ProofProject.RestartFourExternalKernelMoments
public import ProofProject.RestartFourExternalUvarovReturnJet

@[expose] public section


/-!
# Exact restart-four Uvarov kernel bridge

The normalization-free Uvarov calculation determines the lower-degree
quartic coefficient variation by four moments.  This file discharges the
remaining uniqueness step and identifies the actual coefficient variation
with the displayed quotient kernels `restartFourKP` and `restartFourKQ`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι]

/-- Four nonsingular moments determine a degree-at-most-three polynomial.
This is the degree-four counterpart of the uniqueness bridge used for the
restart-three Uvarov calculation. -/
theorem degreeFourPolynomial_eq_smul_kernel_of_moments
    (lam w : ι → ℝ) (R K : ℝ[X]) (h scalar : ℝ)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hRdegree : R.natDegree ≤ 3)
    (hKdegree : K.natDegree ≤ 3)
    (hRmoment : ∀ j : Fin 4,
      ∑ i, w i * R.eval (lam i) * lam i ^ (j : ℕ) =
        scalar * h ^ (j : ℕ))
    (hKmoment : ∀ j : Fin 4,
      ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
        h ^ (j : ℕ)) :
    R = C scalar * K := by
  let a : Fin 4 → ℝ := fun j ↦ R.coeff (j : ℕ)
  let k : Fin 4 → ℝ := fun j ↦ K.coeff (j : ℕ)
  let G := finiteMomentGram 4 lam w
  have hRlt : R.natDegree < 4 := lt_of_le_of_lt hRdegree (by omega)
  have hKlt : K.natDegree < 4 := lt_of_le_of_lt hKdegree (by omega)
  have hReval (t : ℝ) : lowerPolynomialEval a t = R.eval t := by
    unfold lowerPolynomialEval a
    rw [R.eval_eq_sum_range' hRlt]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ R.coeff n * t ^ n) 4
  have hKeval (t : ℝ) : lowerPolynomialEval k t = K.eval t := by
    unfold lowerPolynomialEval k
    rw [K.eval_eq_sum_range' hKlt]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ K.coeff n * t ^ n) 4
  have hGa : G.mulVec a = fun j : Fin 4 ↦ scalar * h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec a j =
        ∑ i, w i * lowerPolynomialEval a (lam i) *
          lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec 4 lam w a j]
    simpa only [hReval] using hRmoment j
  have hGk : G.mulVec k = fun j : Fin 4 ↦ h ^ (j : ℕ) := by
    funext j
    rw [show G.mulVec k j =
        ∑ i, w i * lowerPolynomialEval k (lam i) *
          lam i ^ (j : ℕ) by
      exact finiteMomentGram_mulVec 4 lam w k j]
    simpa only [hKeval] using hKmoment j
  have hGscaled : G.mulVec (fun j ↦ scalar * k j) =
      fun j : Fin 4 ↦ scalar * h ^ (j : ℕ) := by
    funext j
    change (∑ m, G j m * (scalar * k m)) = scalar * h ^ (j : ℕ)
    calc
      (∑ m, G j m * (scalar * k m)) =
          scalar * ∑ m, G j m * k m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = scalar * h ^ (j : ℕ) := by
        rw [show (∑ m, G j m * k m) = h ^ (j : ℕ) by
          exact congrFun hGk j]
  have hak : a = fun j ↦ scalar * k j :=
    Matrix.mulVec_injective_of_det_ne_zero hdet (hGa.trans hGscaled.symm)
  apply Polynomial.funext
  intro t
  calc
    R.eval t = lowerPolynomialEval a t := (hReval t).symm
    _ = lowerPolynomialEval (fun j ↦ scalar * k j) t := by rw [hak]
    _ = scalar * lowerPolynomialEval k t := by
      unfold lowerPolynomialEval
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = scalar * K.eval t := by rw [hKeval]
    _ = (C scalar * K).eval t := by simp

/-- The returned core quartic variation is the displayed reproducing kernel
once its four moments have been identified. -/
theorem degreeFourMonicVariation_returnedCore_externalInsertion_eq_kernel
    [DecidableEq ι]
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ} (K : ℝ[X])
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) = -C0)
    (hKdegree : K.natDegree ≤ 3)
    (hKmoment : ∀ j : Fin 4,
      ∑ i, w i * K.eval (lam i) * lam i ^ (j : ℕ) =
        lam h ^ (j : ℕ)) :
    degreeFourMonicVariation lam w
        (degreeFourExternalReturnedCoreDirection lam w
          (degreeFourExternalInsertionDirection w h) C0) =
      C (-4 * (canonicalMonicPolynomial 4 lam w).eval (lam h)) * K := by
  apply degreeFourPolynomial_eq_smul_kernel_of_moments
    lam w _ K (lam h)
      (-4 * (canonicalMonicPolynomial 4 lam w).eval (lam h)) hdetP
    (degreeFourMonicVariation_natDegree_le_three _ _ _) hKdegree
  · exact degreeFourMonicVariation_returnedCore_externalInsertion
      h hC0 hdetP hdetQ hwh hcore hneutral
  · exact hKmoment

/-- The returned partner variation has the corresponding kernel identity.
Here `K` is normalized for the unnormalized intermediate measure. -/
theorem degreeFourMonicVariation_returnedPartner_externalInsertion_eq_kernel
    [DecidableEq ι]
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ} (K : ℝ[X])
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) = -C0)
    (hKdegree : K.natDegree ≤ 3)
    (hKmoment : ∀ j : Fin 4,
      ∑ i, degreeFourUnnormalizedNextWeight lam w i *
          K.eval (lam i) * lam i ^ (j : ℕ) =
        lam h ^ (j : ℕ)) :
    degreeFourMonicVariation lam
        (degreeFourUnnormalizedNextWeight lam w)
        (degreeFourExternalReturnedPartnerDirection lam w
          (degreeFourExternalInsertionDirection w h) C0) =
      C (4 * C0 * (canonicalMonicPolynomial 4 lam w).eval (lam h)) * K := by
  apply degreeFourPolynomial_eq_smul_kernel_of_moments
    lam (degreeFourUnnormalizedNextWeight lam w) _ K (lam h)
      (4 * C0 * (canonicalMonicPolynomial 4 lam w).eval (lam h)) hdetQ
    (degreeFourMonicVariation_natDegree_le_three _ _ _) hKdegree
  · exact degreeFourMonicVariation_returnedPartner_externalInsertion
      h hC0 hdetP hdetQ hwh hcore hneutral
  · exact hKmoment

/-- The selected external coordinate corresponding to one of the two
specified plus-sheet roots. -/
def restartFourSelectedExternalIndex (g : Fin 2) : Fin 8 :=
  ![(6 : Fin 8), (7 : Fin 8)] g

@[simp]
theorem restartFourSelectedSpectrum_externalIndex
    (d : RestartFourAlgebraicData) (q : ℝ) (g : Fin 2) :
    restartFourSelectedSpectrum d q (restartFourSelectedExternalIndex g) =
      restartFourExternalRoot d q g := by
  fin_cases g <;> rfl

@[simp]
theorem restartFourEmbeddedWeightP_externalIndex
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    restartFourEmbeddedWeightP d q a (restartFourSelectedExternalIndex g) = 0 := by
  fin_cases g <;> rfl

@[simp]
theorem restartFourEmbeddedWeightQ_externalIndex
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    restartFourEmbeddedWeightQ d q a (restartFourSelectedExternalIndex g) = 0 := by
  fin_cases g <;> rfl

/-- The unnormalized intermediate `P`-sheet measure is exactly `C` times
the normalized `Q` fixed-sheet measure. -/
theorem restartFourUnnormalizedNextWeightP_eq_C_mul_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0) :
    degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a) =
      fun i ↦ restartFourC * restartFourEmbeddedWeightQ d q a i := by
  have hcanonical :=
    restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  funext i
  unfold degreeFourUnnormalizedNextWeight
  rw [← hcanonical]
  fin_cases i
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (0 : Fin 6)
    change restartFourWeightP d q a 0 *
        restartFourP.eval (restartFourCoreRoot d q 0) ^ 2 =
      restartFourC * restartFourWeightQ d q a 0
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (1 : Fin 6)
    change restartFourWeightP d q a 1 *
        restartFourP.eval (restartFourCoreRoot d q 1) ^ 2 =
      restartFourC * restartFourWeightQ d q a 1
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (2 : Fin 6)
    change restartFourWeightP d q a 2 *
        restartFourP.eval (restartFourCoreRoot d q 2) ^ 2 =
      restartFourC * restartFourWeightQ d q a 2
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (3 : Fin 6)
    change restartFourWeightP d q a 3 *
        restartFourP.eval (restartFourCoreRoot d q 3) ^ 2 =
      restartFourC * restartFourWeightQ d q a 3
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (4 : Fin 6)
    change restartFourWeightP d q a 4 *
        restartFourP.eval (restartFourCoreRoot d q 4) ^ 2 =
      restartFourC * restartFourWeightQ d q a 4
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · have h := restartFourWeightP_residualNumerator_eq_weightQ
      (a := a) hfactor (5 : Fin 6)
    change restartFourWeightP d q a 5 *
        restartFourP.eval (restartFourCoreRoot d q 5) ^ 2 =
      restartFourC * restartFourWeightQ d q a 5
    exact ((div_eq_iff hC).mp h).trans (mul_comm _ _)
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]

/-- The specified certificate also makes the unnormalized intermediate
`P`-sheet moment Gram matrix nonsingular.  This removes the last extra
regularity hypothesis from the two-block Uvarov first-jet formulas. -/
theorem
    restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q (d.alpha q)))).det ≠ 0 := by
  let node : Fin 4 → Fin 8 := Fin.castAdd 4
  let coreNode : Fin 4 → Fin 6 := Fin.castAdd 2
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hscale := restartFourUnnormalizedNextWeightP_eq_C_mul_weightQ
    hfactor hcore
      (restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq)
  rw [hscale]
  have hselected :
      restartFourSelectedSpectrum d q ∘ node =
        restartFourCoreRoot d q ∘ coreNode := by
    funext j
    fin_cases j <;> rfl
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (restartFourSelectedSpectrum d q)
    (fun i ↦ restartFourC *
      restartFourEmbeddedWeightQ d q (d.alpha q) i) node
  · rw [hselected]
    exact hcore.comp (Fin.castAdd_injective 4 2)
  · intro i
    exact mul_nonneg (by norm_num [restartFourC])
      (restartFourEmbeddedWeightQ_nonneg_of_certificate hd hq i)
  · intro j
    have hCpos : 0 < restartFourC := by norm_num [restartFourC]
    have hbase : 0 < (1 / 2 ^ 19 : ℝ) := by positivity
    fin_cases j
    · simpa [node, restartFourEmbeddedWeightQ] using
        mul_pos hCpos (hbase.trans (hweights 0).2.1)
    · simpa [node, restartFourEmbeddedWeightQ] using
        mul_pos hCpos (hbase.trans (hweights 1).2.1)
    · simpa [node, restartFourEmbeddedWeightQ] using
        mul_pos hCpos (hbase.trans (hweights 2).2.1)
    · simpa [node, restartFourEmbeddedWeightQ] using
        mul_pos hCpos (hbase.trans (hweights 3).2.1)

/-- The specified positive weights keep the fixed critical parameter away from
every core node. This is the factor-coordinate denominator fact
needed by the quotient-kernel formulas. -/
theorem restartFourCoreRoot_ne_alpha_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    restartFourCoreRoot d q i ≠ d.alpha q := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  intro hi
  have hzero : restartFourWeightP d q (d.alpha q) i = 0 := by
    simp [restartFourWeightP, hi]
  have hbase : 0 < (1 / 2 ^ 19 : ℝ) := by positivity
  have hiweight := (hweights i).1
  rw [hzero] at hiweight
  linarith

/-- The existential polynomial data in a certified tangent construction are
unique.  Consequently the tangent vector stored in the certificate is the
named canonical factor-coordinate vector `restartFourConstructedTangent`.
This is the basis-identification step that cannot be inferred from an affine
fixed-sheet identity alone. -/
theorem restartFourTangent_eq_constructed_of_construction
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hconstruction : IsRestartFourTangentConstruction d q a g) :
    d.tangent q a g = restartFourConstructedTangent d q a g := by
  dsimp only [IsRestartFourTangentConstruction] at hconstruction
  rcases hconstruction with
    ⟨AP, BP, AQ, BQ, UP, UQ, KP, KQ, L,
      hPfactor, hBPdegree, hQfactor, hBQdegree,
      hUPidentity, hUQidentity, hKPidentity, hKQidentity,
      hLidentity, hVC, hfactor⟩
  have hP := restartFourP_isMonicOfDegree
  have hQ := restartFourQ_isMonicOfDegree q
  have hBPdegree' : BP.degree < restartFourP.degree := by
    by_cases hBPzero : BP = 0
    · rw [hBPzero, degree_zero,
        degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact WithBot.bot_lt_coe 4
    · rw [degree_eq_natDegree hBPzero,
        degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact_mod_cast hBPdegree
  have hBQdegree' : BQ.degree < (restartFourQ q).degree := by
    by_cases hBQzero : BQ = 0
    · rw [hBQzero, degree_zero,
        degree_eq_natDegree hQ.monic.ne_zero, hQ.natDegree_eq]
      exact WithBot.bot_lt_coe 4
    · rw [degree_eq_natDegree hBQzero,
        degree_eq_natDegree hQ.monic.ne_zero, hQ.natDegree_eq]
      exact_mod_cast hBQdegree
  have hPunique := Polynomial.div_modByMonic_unique AP BP hP.monic
    ⟨by
      calc
        BP + restartFourP * AP = AP * restartFourP + BP := by ring
        _ = restartFourDelta d q := hPfactor.symm,
      hBPdegree'⟩
  have hQunique := Polynomial.div_modByMonic_unique AQ BQ hQ.monic
    ⟨by
      calc
        BQ + restartFourQ q * AQ = AQ * restartFourQ q + BQ := by ring
        _ = restartFourDelta d q := hQfactor.symm,
      hBQdegree'⟩
  have hAP : AP = restartFourAP d q := by
    simpa [restartFourAP] using hPunique.1.symm
  have hBP : BP = restartFourBP d q := by
    simpa [restartFourBP] using hPunique.2.symm
  have hAQ : AQ = restartFourAQ d q := by
    simpa [restartFourAQ] using hQunique.1.symm
  have hBQ : BQ = restartFourBQ d q := by
    simpa [restartFourBQ] using hQunique.2.symm
  have hlinear : C restartFourC * (X - C a) ≠ (0 : ℝ[X]) := by
    exact mul_ne_zero (by norm_num [restartFourC])
      (monic_X_sub_C a).ne_zero
  have hUP : UP = restartFourUP d q a := by
    rw [hBP] at hUPidentity
    apply mul_left_cancel₀ hlinear
    exact hUPidentity.trans (restartFourUP_identity hPa).symm
  have hUQ : UQ = restartFourUQ d q a := by
    rw [hBQ] at hUQidentity
    apply mul_left_cancel₀ hlinear
    exact hUQidentity.trans (restartFourUQ_identity hQa).symm
  have hkernel : X - C (restartFourExternalRoot d q g) ≠ (0 : ℝ[X]) :=
    (monic_X_sub_C (restartFourExternalRoot d q g)).ne_zero
  have hKP : KP = restartFourKP d q a g := by
    rw [hUP] at hKPidentity
    apply mul_left_cancel₀ hkernel
    exact hKPidentity.trans (restartFourKP_identity d q a g).symm
  have hKQ : KQ = restartFourKQ d q a g := by
    rw [hUQ] at hKQidentity
    apply mul_left_cancel₀ hkernel
    exact hKQidentity.trans (restartFourKQ_identity d q a g).symm
  have hL : L = restartFourLPolynomial d q a := by
    apply mul_left_cancel₀ (monic_X_sub_C a).ne_zero
    exact hLidentity.trans (restartFourLPolynomial_identity d q a).symm
  rw [hKP, hKQ, hL, hVC] at hfactor
  have hfactor' : restartFourTangentNumerator d q a g =
      restartFourDelta d q *
        (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) := by
    simpa [restartFourTangentNumerator, restartFourPG, restartFourQG,
      restartFourVC] using hfactor
  have hVH : C (d.tangent q a g 1) + C (d.tangent q a g 2) * X =
      restartFourVH d q a g := by
    unfold restartFourVH
    rw [hfactor']
    exact (Polynomial.mul_divByMonic_cancel_left _
      (restartFourDelta_isMonicOfDegree d q).monic).symm
  funext j
  fin_cases j
  · simpa [restartFourConstructedTangent, restartFourVC] using hVC
  · have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hVH
    simpa [restartFourConstructedTangent] using this
  · have := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hVH
    simpa [restartFourConstructedTangent] using this

/-- At every certified fixed-sheet point, the certificate's three stored
tangent coordinates are the canonical `(delta C, delta H₀,
delta H₁)` factor coordinates. -/
theorem restartFourTangent_eq_constructed_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    d.tangent q (d.alpha q) g =
      restartFourConstructedTangent d q (d.alpha q) g := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hg := hdenom (d.alpha q) halphaMem g
  exact restartFourTangent_eq_constructed_of_construction
    hg.2.1 hg.2.2.1 hg.2.2.2

/-- Scaling the fixed-sheet measure by the nonzero monic energy does not
change its canonical monic quartic. -/
theorem restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    restartFourQ q = canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a)) := by
  let lam := restartFourSelectedSpectrum d q
  let wQ := restartFourEmbeddedWeightQ d q a
  have hscale := restartFourUnnormalizedNextWeightP_eq_C_mul_weightQ
    hfactor hcore hdetP
  have hQcanonical :=
    restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdetQ
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (by norm_num) hdetNext (restartFourQ_isMonicOfDegree q)
  intro j
  rw [hscale]
  calc
    (∑ i, (restartFourC * wQ i) *
        (restartFourQ q).eval (lam i) * lam i ^ (j : ℕ)) =
      restartFourC * ∑ i, wQ i *
        (restartFourQ q).eval (lam i) * lam i ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      have horth := generalMonicCoefficients_orthogonal
        4 lam wQ hdetQ j
      rw [hQcanonical]
      simpa [canonicalMonicPolynomial_eval] using
        congrArg (fun x : ℝ ↦ restartFourC * x) horth

/-- The actual two-block returned `P`-phase quartic variation is exactly the
source polynomial `p_g = -4 P(g) K_P(·,g)`. -/
theorem restartFourMonicVariation_returnedCore_externalInsertion_eq_KP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a)
        (degreeFourExternalReturnedCoreDirection
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a)
          (degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)) restartFourC) =
      C (-4 * restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKP d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let h := restartFourSelectedExternalIndex g
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPcanonical : restartFourP = canonicalMonicPolynomial 4 lam w := by
    exact restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hQcanonical : restartFourQ q = canonicalMonicPolynomial 4 lam
      (degreeFourUnnormalizedNextWeight lam w) := by
    exact restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
      hfactor hcore hdetP hdetQ hdetNext
  have hwh : w h = 0 := by
    simp [w, h]
  have hcoreProduct : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) =
        restartFourC := by
    intro i hi
    rw [← hPcanonical, ← hQcanonical]
    fin_cases i
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (0 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (1 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (2 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (3 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (4 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (5 : Fin 6)
    · exact (hi (by simp [w, restartFourEmbeddedWeightP])).elim
    · exact (hi (by simp [w, restartFourEmbeddedWeightP])).elim
  have hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) =
        -restartFourC := by
    rw [← hPcanonical, ← hQcanonical]
    simpa [lam, h] using restartFour_externalRoot_product_eq_neg_C hplus g
  have hraw :=
    degreeFourMonicVariation_returnedCore_externalInsertion_eq_kernel
      (lam := lam) (w := w) h (C0 := restartFourC)
      (restartFourKP d q a g) hC hdetP hdetNext hwh hcoreProduct hneutral
      (restartFourKP_natDegree_le_three d q a g)
      (by
        intro j
        simpa [lam, w, h] using
          restartFourKP_moment hfactor hcore hdetP hPa hxa hplus g j)
  rw [← hPcanonical] at hraw
  simpa [lam, w, h] using hraw

/-- The actual returned partner quartic variation is exactly the source
polynomial `q_g = 4 P(g) K_Q(·,g)`.  The proof accounts explicitly for the
factor `restartFourC` between the intermediate unnormalized measure and the
normalized `Q` sheet. -/
theorem restartFourMonicVariation_returnedPartner_externalInsertion_eq_KQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (degreeFourUnnormalizedNextWeight
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a))
        (degreeFourExternalReturnedPartnerDirection
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a)
          (degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)) restartFourC) =
      C (4 * restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKQ d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let wQ := restartFourEmbeddedWeightQ d q a
  let h := restartFourSelectedExternalIndex g
  let normalizedK := C restartFourC⁻¹ * restartFourKQ d q a g
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPcanonical : restartFourP = canonicalMonicPolynomial 4 lam w := by
    exact restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hQcanonical : restartFourQ q = canonicalMonicPolynomial 4 lam
      (degreeFourUnnormalizedNextWeight lam w) := by
    exact restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
      hfactor hcore hdetP hdetQ hdetNext
  have hscale : degreeFourUnnormalizedNextWeight lam w =
      fun i ↦ restartFourC * wQ i := by
    exact restartFourUnnormalizedNextWeightP_eq_C_mul_weightQ
      hfactor hcore hdetP
  have hwh : w h = 0 := by
    simp [w, h]
  have hcoreProduct : ∀ i, w i ≠ 0 →
      (canonicalMonicPolynomial 4 lam w).eval (lam i) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam i) =
        restartFourC := by
    intro i hi
    rw [← hPcanonical, ← hQcanonical]
    fin_cases i
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (0 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (1 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (2 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (3 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (4 : Fin 6)
    · simpa [lam, restartFourSelectedSpectrum] using
        restartFour_coreRoot_product_eq_C hfactor (5 : Fin 6)
    · exact (hi (by simp [w, restartFourEmbeddedWeightP])).elim
    · exact (hi (by simp [w, restartFourEmbeddedWeightP])).elim
  have hneutral :
      (canonicalMonicPolynomial 4 lam w).eval (lam h) *
        (canonicalMonicPolynomial 4 lam
          (degreeFourUnnormalizedNextWeight lam w)).eval (lam h) =
        -restartFourC := by
    rw [← hPcanonical, ← hQcanonical]
    simpa [lam, h] using restartFour_externalRoot_product_eq_neg_C hplus g
  have hKdegree : normalizedK.natDegree ≤ 3 := by
    exact natDegree_mul_le.trans (Nat.add_le_add (by simp)
      (restartFourKQ_natDegree_le_three d q a g))
  have hKmoment (j : Fin 4) :
      ∑ i, degreeFourUnnormalizedNextWeight lam w i *
          normalizedK.eval (lam i) * lam i ^ (j : ℕ) =
        lam h ^ (j : ℕ) := by
    have hmomentQ := restartFourKQ_moment
      hfactor hcore hdetQ hQa hxa hplus g j
    rw [hscale]
    change (∑ i, (restartFourC * wQ i) *
        (C restartFourC⁻¹ * restartFourKQ d q a g).eval (lam i) *
          lam i ^ (j : ℕ)) = lam h ^ (j : ℕ)
    simp only [eval_mul, eval_C]
    calc
      (∑ i, (restartFourC * wQ i) *
          (restartFourC⁻¹ * (restartFourKQ d q a g).eval (lam i)) *
            lam i ^ (j : ℕ)) =
        (restartFourC * restartFourC⁻¹) *
          ∑ i, wQ i * (restartFourKQ d q a g).eval (lam i) *
            lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = lam h ^ (j : ℕ) := by
        have hmomentQ' :
            ∑ i, wQ i * (restartFourKQ d q a g).eval (lam i) *
              lam i ^ (j : ℕ) =
            lam h ^ (j : ℕ) := by
          simpa [lam, wQ, h] using hmomentQ
        rw [hmomentQ']
        field_simp
  have hraw :=
    degreeFourMonicVariation_returnedPartner_externalInsertion_eq_kernel
      (lam := lam) (w := w) h (C0 := restartFourC) normalizedK
      hC hdetP hdetNext hwh hcoreProduct hneutral hKdegree hKmoment
  rw [← hPcanonical] at hraw
  calc
    degreeFourMonicVariation lam
        (degreeFourUnnormalizedNextWeight lam w)
        (degreeFourExternalReturnedPartnerDirection lam w
          (degreeFourExternalInsertionDirection w h) restartFourC) =
      C (4 * restartFourC * restartFourP.eval (lam h)) * normalizedK := hraw
    _ = C (4 * restartFourP.eval (lam h)) * restartFourKQ d q a g := by
      apply Polynomial.funext
      intro t
      simp [normalizedK]
      field_simp
    _ = C (4 * restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKQ d q a g := by simp [lam, h]

/-- Certificate-specialized actual two-block core variation.  All Gram and
denominator hypotheses are discharged by the specified algebraic certificate. -/
theorem
    restartFourMonicVariation_returnedCore_externalInsertion_eq_KP_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q (d.alpha q))
        (degreeFourExternalReturnedCoreDirection
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q (d.alpha q))
          (degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q (d.alpha q))
            (restartFourSelectedExternalIndex g)) restartFourC) =
      C (-4 * restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKP d q (d.alpha q) g := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, hplus, hfactor, halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  exact restartFourMonicVariation_returnedCore_externalInsertion_eq_KP
    hfactor hcore
    (restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq)
    (restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq)
    (restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
      hd hq)
    (hdenom (d.alpha q) halphaMem g).2.1
    (restartFourCoreRoot_ne_alpha_of_certificate hd hq) hplus g

/-- Certificate-specialized actual two-block partner variation. Together
with the preceding theorem this identifies the two returned quartic jets in
the canonical factor coordinates. -/
theorem
    restartFourMonicVariation_returnedPartner_externalInsertion_eq_KQ_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (degreeFourUnnormalizedNextWeight
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q (d.alpha q)))
        (degreeFourExternalReturnedPartnerDirection
          (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q (d.alpha q))
          (degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q (d.alpha q))
            (restartFourSelectedExternalIndex g)) restartFourC) =
      C (4 * restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKQ d q (d.alpha q) g := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, hplus, hfactor, halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  exact restartFourMonicVariation_returnedPartner_externalInsertion_eq_KQ
    hfactor hcore
    (restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq)
    (restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq)
    (restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
      hd hq)
    (hdenom (d.alpha q) halphaMem g).2.2.1
    (restartFourCoreRoot_ne_alpha_of_certificate hd hq) hplus g

/-- On the `P` fixed sheet, differentiating the canonical monic
quartic in a probability insertion at external node `g` gives exactly the
displayed `KP` quotient kernel. -/
theorem restartFourMonicVariation_externalPInsertion_eq_KP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a)
        (degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g)) =
      C (-restartFourP.eval (restartFourExternalRoot d q g)) *
        restartFourKP d q a g := by
  apply degreeFourPolynomial_eq_smul_kernel_of_moments
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightP d q a)
    _ _ (restartFourExternalRoot d q g)
    (-restartFourP.eval (restartFourExternalRoot d q g)) hdetP
    (degreeFourMonicVariation_natDegree_le_three _ _ _)
    (restartFourKP_natDegree_le_three d q a g)
  · intro j
    have hraw := degreeFourMonicVariation_externalInsertion
      (restartFourSelectedExternalIndex g) hdetP j
    have hcanonical :=
      restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
        hfactor hcore hdetP
    rw [← hcanonical] at hraw
    simpa using hraw
  · exact restartFourKP_moment hfactor hcore hdetP hPa hxa hplus g

/-- The analogous `Q`-sheet insertion gives the displayed `KQ`
quotient kernel. -/
theorem restartFourMonicVariation_externalQInsertion_eq_KQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) :
    degreeFourMonicVariation
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightQ d q a)
        (degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightQ d q a)
          (restartFourSelectedExternalIndex g)) =
      C (-(restartFourQ q).eval (restartFourExternalRoot d q g)) *
        restartFourKQ d q a g := by
  apply degreeFourPolynomial_eq_smul_kernel_of_moments
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightQ d q a)
    _ _ (restartFourExternalRoot d q g)
    (-(restartFourQ q).eval (restartFourExternalRoot d q g)) hdetQ
    (degreeFourMonicVariation_natDegree_le_three _ _ _)
    (restartFourKQ_natDegree_le_three d q a g)
  · intro j
    have hraw := degreeFourMonicVariation_externalInsertion
      (restartFourSelectedExternalIndex g) hdetQ j
    have hcanonical :=
      restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
        hfactor hcore hdetQ
    rw [← hcanonical] at hraw
    simpa using hraw
  · exact restartFourKQ_moment hfactor hcore hdetQ hQa hxa hplus g

end

end ProofProject
