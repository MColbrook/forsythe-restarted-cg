module

public import ProofProject.SpectralElevatedStateBoundary
public import ProofProject.RestartFourTangentAlgebra

@[expose] public section


/-!
# Generic tangent columns

This file separates the polynomial tangent construction used in Hopf crossing from
the restart-four numerical data. For arbitrary restart length, the same
monic-division formulas construct the two phase kernel polynomials and the
factor-normal column. The key theorem proves that the displayed numerator
is divisible by the selected core factor `Delta` using only the two sheet
identities and the recovery denominators.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ## Monic quotient/remainder data -/

def scalarTangentAP (Delta P : ℝ[X]) : ℝ[X] := Delta /ₘ P
def scalarTangentBP (Delta P : ℝ[X]) : ℝ[X] := Delta %ₘ P

theorem scalarTangentAP_isMonicOfDegree {n : ℕ} {Delta P : ℝ[X]}
    (hDelta : IsMonicOfDegree Delta (n + 2))
    (hP : IsMonicOfDegree P n) :
    IsMonicOfDegree (scalarTangentAP Delta P) 2 := by
  refine ⟨?_, ?_⟩
  · rw [scalarTangentAP, natDegree_divByMonic _ hP.monic,
      hDelta.natDegree_eq, hP.natDegree_eq]
    omega
  · rw [Monic.def, scalarTangentAP,
      leadingCoeff_divByMonic_of_monic hP.monic]
    · exact hDelta.leadingCoeff_eq
    · rw [degree_eq_natDegree hP.monic.ne_zero,
        degree_eq_natDegree hDelta.monic.ne_zero,
        hP.natDegree_eq, hDelta.natDegree_eq]
      exact_mod_cast (by omega : n ≤ n + 2)

theorem scalarTangent_delta_eq_AP_mul_add_BP
    (Delta P : ℝ[X]) :
    Delta = scalarTangentAP Delta P * P + scalarTangentBP Delta P := by
  rw [scalarTangentAP, scalarTangentBP]
  nth_rewrite 1 [← modByMonic_add_div Delta P]
  ring

theorem scalarTangentBP_natDegree_lt {n : ℕ} {Delta P : ℝ[X]}
    (hn : 1 ≤ n) (hP : IsMonicOfDegree P n) :
    (scalarTangentBP Delta P).natDegree < n := by
  rw [scalarTangentBP]
  have hPneOne : P ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [hP.natDegree_eq] at this
    have : n = 0 := by simpa using this
    omega
  exact (natDegree_modByMonic_lt Delta hP.monic hPneOne).trans_eq
    hP.natDegree_eq

/-! ## The two phase kernels -/

def scalarTangentUNumerator (R B : ℝ[X]) (a : ℝ) : ℝ[X] :=
  C (B.eval a / R.eval a) * R - B

def scalarTangentUPolynomial (C0 : ℝ) (R B : ℝ[X]) (a : ℝ) :
    ℝ[X] :=
  C C0⁻¹ * (scalarTangentUNumerator R B a /ₘ (X - C a))

theorem scalarTangentUPolynomial_identity {C0 : ℝ} {R B : ℝ[X]}
    {a : ℝ} (hC0 : C0 ≠ 0) (hR : R.eval a ≠ 0) :
    C C0 * (X - C a) * scalarTangentUPolynomial C0 R B a =
      C (B.eval a / R.eval a) * R - B := by
  have hroot : IsRoot (scalarTangentUNumerator R B a) a := by
    rw [IsRoot.def]
    simp only [scalarTangentUNumerator, eval_sub, eval_mul, eval_C]
    rw [div_mul_cancel₀ _ hR, sub_self]
  unfold scalarTangentUPolynomial
  calc
    C C0 * (X - C a) *
          (C C0⁻¹ * (scalarTangentUNumerator R B a /ₘ (X - C a))) =
        (C C0 * C C0⁻¹) *
          ((X - C a) *
            (scalarTangentUNumerator R B a /ₘ (X - C a))) := by
      ac_rfl
    _ = (X - C a) *
          (scalarTangentUNumerator R B a /ₘ (X - C a)) := by
      rw [← C_mul, mul_inv_cancel₀ hC0, C_1, one_mul]
    _ = scalarTangentUNumerator R B a :=
      mul_divByMonic_eq_iff_isRoot.2 hroot
    _ = C (B.eval a / R.eval a) * R - B := rfl

theorem scalarTangentUPolynomial_eval_eq {C0 : ℝ} {R B : ℝ[X]}
    {a z : ℝ} (hC0 : C0 ≠ 0) (hR : R.eval a ≠ 0)
    (hza : z ≠ a) :
    (scalarTangentUPolynomial C0 R B a).eval z =
      ((B.eval a / R.eval a) * R.eval z - B.eval z) /
        (C0 * (z - a)) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval z)
    (scalarTangentUPolynomial_identity (B := B) hC0 hR)
  simp only [eval_mul, eval_C, eval_sub, eval_X] at h
  apply (eq_div_iff (mul_ne_zero hC0 (sub_ne_zero.mpr hza))).2
  calc
    (scalarTangentUPolynomial C0 R B a).eval z * (C0 * (z - a)) =
        C0 * (z - a) *
          (scalarTangentUPolynomial C0 R B a).eval z := by ring
    _ = _ := h

def scalarTangentKernelNumerator (R U : ℝ[X]) (x : ℝ) : ℝ[X] :=
  C (U.eval x) * R - C (R.eval x) * U

def scalarTangentKernelPolynomial (R U : ℝ[X]) (x : ℝ) : ℝ[X] :=
  scalarTangentKernelNumerator R U x /ₘ (X - C x)

theorem scalarTangentKernelPolynomial_identity (R U : ℝ[X]) (x : ℝ) :
    (X - C x) * scalarTangentKernelPolynomial R U x =
      C (U.eval x) * R - C (R.eval x) * U := by
  apply mul_divByMonic_eq_iff_isRoot.2
  rw [IsRoot.def]
  simp only [scalarTangentKernelNumerator, eval_sub, eval_mul, eval_C]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem scalarTangentKernelPolynomial_eval_eq (R U : ℝ[X])
    (x : ℝ) {t : ℝ} (htx : t ≠ x) :
    (scalarTangentKernelPolynomial R U x).eval t =
      (U.eval t * R.eval x - U.eval x * R.eval t) / (x - t) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval t)
    (scalarTangentKernelPolynomial_identity R U x)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr htx.symm)).2
  linear_combination -h

def scalarTangentLPolynomial (Delta : ℝ[X]) (a : ℝ) : ℝ[X] :=
  (Delta - C (Delta.eval a)) /ₘ (X - C a)

theorem scalarTangentLPolynomial_identity (Delta : ℝ[X]) (a : ℝ) :
    (X - C a) * scalarTangentLPolynomial Delta a =
      Delta - C (Delta.eval a) := by
  apply mul_divByMonic_eq_iff_isRoot.2
  rw [IsRoot.def]
  simp

theorem scalarTangentLPolynomial_eval_eq (Delta : ℝ[X])
    (a : ℝ) {t : ℝ} (hta : t ≠ a) :
    (scalarTangentLPolynomial Delta a).eval t =
      (Delta.eval t - Delta.eval a) / (t - a) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval t)
    (scalarTangentLPolynomial_identity Delta a)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  apply (eq_div_iff (sub_ne_zero.mpr hta)).2
  simpa [mul_comm] using h

/-! ## The numerator -/

def scalarTangentNormal (P Q : ℝ[X]) (a x : ℝ) : ℝ :=
  4 * P.eval x / (x - a) *
    (P.eval x / P.eval a - Q.eval x / Q.eval a)

def scalarTangentVC (P : ℝ[X]) (C0 x : ℝ) : ℝ :=
  4 * (P.eval x ^ 2 + C0)

def scalarTangentNumerator
    (P Q : ℝ[X]) (C0 : ℝ) (Delta : ℝ[X]) (a x : ℝ) :
    ℝ[X] :=
  let BP := scalarTangentBP Delta P
  let BQ := scalarTangentBP Delta Q
  let UP := scalarTangentUPolynomial C0 P BP a
  let UQ := scalarTangentUPolynomial C0 Q BQ a
  let KP := scalarTangentKernelPolynomial P UP x
  let KQ := scalarTangentKernelPolynomial Q UQ x
  let pG := C (-4 * P.eval x) * KP
  let qG := C (4 * P.eval x) * KQ
  pG * Q + P * qG - C (scalarTangentVC P C0 x) -
    C (scalarTangentNormal P Q a x) * scalarTangentLPolynomial Delta a

def scalarTangentVH
    (P Q : ℝ[X]) (C0 : ℝ) (Delta : ℝ[X]) (a x : ℝ) :
    ℝ[X] :=
  scalarTangentNumerator P Q C0 Delta a x /ₘ Delta

/-! ## Pointwise cancellation and divisibility -/

theorem scalarTangentNumerator_eval_eq_zero
    {n : ℕ} {P Q Delta : ℝ[X]} {C0 a t x : ℝ}
    (hP : IsMonicOfDegree P n) (hQ : IsMonicOfDegree Q n)
    (hDelta : IsMonicOfDegree Delta (n + 2))
    (hC0 : C0 ≠ 0) (hPa : P.eval a ≠ 0) (hQa : Q.eval a ≠ 0)
    (hta : t ≠ a) (hxa : x ≠ a) (htx : t ≠ x)
    (hDt : Delta.eval t = 0)
    (hcore : P.eval t * Q.eval t = C0)
    (hext : P.eval x * Q.eval x = -C0) :
    (scalarTangentNumerator P Q C0 Delta a x).eval t = 0 := by
  let AP := scalarTangentAP Delta P
  let BP := scalarTangentBP Delta P
  let AQ := scalarTangentAP Delta Q
  let BQ := scalarTangentBP Delta Q
  let UP := scalarTangentUPolynomial C0 P BP a
  let UQ := scalarTangentUPolynomial C0 Q BQ a
  let KP := scalarTangentKernelPolynomial P UP x
  let KQ := scalarTangentKernelPolynomial Q UQ x
  have hPt : P.eval t ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcore
    exact hC0 hcore.symm
  have hPx : P.eval x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hext
    exact hC0 (neg_eq_zero.mp hext.symm)
  have hDP (z : ℝ) :
      Delta.eval z = AP.eval z * P.eval z + BP.eval z := by
    simpa only [eval_add, eval_mul] using
      congrArg (fun p : ℝ[X] ↦ p.eval z)
        (scalarTangent_delta_eq_AP_mul_add_BP Delta P)
  have hDQ (z : ℝ) :
      Delta.eval z = AQ.eval z * Q.eval z + BQ.eval z := by
    simpa only [eval_add, eval_mul] using
      congrArg (fun p : ℝ[X] ↦ p.eval z)
        (scalarTangent_delta_eq_AP_mul_add_BP Delta Q)
  have hBPa : BP.eval a = Delta.eval a - AP.eval a * P.eval a := by
    linarith [hDP a]
  have hBPt : BP.eval t = -AP.eval t * P.eval t := by
    linarith [hDP t]
  have hBPx : BP.eval x = Delta.eval x - AP.eval x * P.eval x := by
    linarith [hDP x]
  have hBQa : BQ.eval a = Delta.eval a - AQ.eval a * Q.eval a := by
    linarith [hDQ a]
  have hBQt : BQ.eval t = -AQ.eval t * Q.eval t := by
    linarith [hDQ t]
  have hBQx : BQ.eval x = Delta.eval x - AQ.eval x * Q.eval x := by
    linarith [hDQ x]
  have hUPt : UP.eval t = P.eval t *
      (Delta.eval a / P.eval a + AP.eval t - AP.eval a) /
        (C0 * (t - a)) := by
    rw [show UP = scalarTangentUPolynomial C0 P BP a by rfl,
      scalarTangentUPolynomial_eval_eq hC0 hPa hta, hBPa, hBPt]
    field_simp [hC0, hPa, hta]
    ring
  have hUPx : UP.eval x =
      (P.eval x * (Delta.eval a / P.eval a + AP.eval x - AP.eval a) -
        Delta.eval x) / (C0 * (x - a)) := by
    rw [show UP = scalarTangentUPolynomial C0 P BP a by rfl,
      scalarTangentUPolynomial_eval_eq hC0 hPa hxa, hBPa, hBPx]
    field_simp [hC0, hPa, hxa]
    ring
  have hUQt : UQ.eval t = Q.eval t *
      (Delta.eval a / Q.eval a + AQ.eval t - AQ.eval a) /
        (C0 * (t - a)) := by
    rw [show UQ = scalarTangentUPolynomial C0 Q BQ a by rfl,
      scalarTangentUPolynomial_eval_eq hC0 hQa hta, hBQa, hBQt]
    field_simp [hC0, hQa, hta]
    ring
  have hUQx : UQ.eval x =
      (Q.eval x * (Delta.eval a / Q.eval a + AQ.eval x - AQ.eval a) -
        Delta.eval x) / (C0 * (x - a)) := by
    rw [show UQ = scalarTangentUPolynomial C0 Q BQ a by rfl,
      scalarTangentUPolynomial_eval_eq hC0 hQa hxa, hBQa, hBQx]
    field_simp [hC0, hQa, hxa]
    ring
  have hKPt := scalarTangentKernelPolynomial_eval_eq P UP x htx
  have hKQt := scalarTangentKernelPolynomial_eval_eq Q UQ x htx
  have hLt := scalarTangentLPolynomial_eval_eq Delta a hta
  rw [hDt, zero_sub] at hLt
  have hAP := monicQuadratic_secondDividedDifference
    (scalarTangentAP_isMonicOfDegree hDelta hP) hta hxa
  have hAQ := monicQuadratic_secondDividedDifference
    (scalarTangentAP_isMonicOfDegree hDelta hQ) hta hxa
  have hcancel := restartFourTangentScalarCancellation
    (C := C0) (a := a) (t := t) (x := x)
    (pa := P.eval a) (qa := Q.eval a)
    (pt := P.eval t) (qt := Q.eval t)
    (px := P.eval x) (qx := Q.eval x)
    (Da := Delta.eval a) (Dx := Delta.eval x)
    (apa := AP.eval a) (apt := AP.eval t) (apx := AP.eval x)
    (aqa := AQ.eval a) (aqt := AQ.eval t) (aqx := AQ.eval x)
    hC0 hPa hQa hPt hPx hta hxa htx hcore hext hAP hAQ
  dsimp only at hcancel
  rw [← hUPt, ← hUQt, ← hUPx, ← hUQx, ← hKPt, ← hKQt,
    ← hLt] at hcancel
  simpa [scalarTangentNumerator, scalarTangentVC, scalarTangentNormal,
    BP, BQ, UP, UQ, KP, KQ, eval_sub, eval_add, eval_mul, eval_C]
    using hcancel

theorem scalarTangentNumerator_eq_Delta_mul_VH
    {n : ℕ} (hn : 2 ≤ n) {P Q : ℝ[X]} {C0 a x : ℝ}
    {coreRoot : Fin (n + 2) → ℝ}
    (hP : IsMonicOfDegree P n) (hQ : IsMonicOfDegree Q n)
    (hC0 : C0 ≠ 0) (hcoreInjective : Function.Injective coreRoot)
    (hcore : ∀ i, P.eval (coreRoot i) * Q.eval (coreRoot i) = C0)
    (hext : P.eval x * Q.eval x = -C0)
    (hPa : P.eval a ≠ 0) (hQa : Q.eval a ≠ 0)
    (hcoreA : ∀ i, coreRoot i ≠ a) (hxa : x ≠ a) :
    let Delta := scalarHopfDelta (fun _ : ℝ ↦ coreRoot) 0
    scalarTangentNumerator P Q C0 Delta a x =
      Delta * scalarTangentVH P Q C0 Delta a x := by
  let coreFamily : ℝ → Fin (n + 2) → ℝ := fun _ ↦ coreRoot
  let Delta := scalarHopfDelta coreFamily 0
  have hDelta : IsMonicOfDegree Delta (n + 2) := by
    exact isMonicOfDegree_finprod_X_sub_C _ _
  have hDeltaRoot (i : Fin (n + 2)) : Delta.eval (coreRoot i) = 0 := by
    classical
    unfold Delta coreFamily scalarHopfDelta
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hcoreX (i : Fin (n + 2)) : coreRoot i ≠ x := by
    intro heq
    have hc := hcore i
    rw [heq] at hc
    apply hC0
    linarith [hc, hext]
  have hmod : scalarTangentNumerator P Q C0 Delta a x %ₘ Delta = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (scalarTangentNumerator P Q C0 Delta a x %ₘ Delta)
      hcoreInjective
    · intro i
      have hdivision := congrArg
        (fun p : ℝ[X] ↦ p.eval (coreRoot i))
        (modByMonic_add_div
          (scalarTangentNumerator P Q C0 Delta a x) Delta)
      have hN := scalarTangentNumerator_eval_eq_zero hP hQ hDelta hC0
        hPa hQa (hcoreA i) hxa (hcoreX i) (hDeltaRoot i) (hcore i) hext
      simpa only [eval_add, eval_mul, hDeltaRoot, zero_mul, add_zero]
        using hdivision.trans hN
    · have hDeltaNeOne : Delta ≠ 1 := by
        intro h
        have := congrArg natDegree h
        rw [hDelta.natDegree_eq] at this
        simp at this
      simpa [hDelta.natDegree_eq] using
        (natDegree_modByMonic_lt
          (scalarTangentNumerator P Q C0 Delta a x)
          hDelta.monic hDeltaNeOne)
  change scalarTangentNumerator P Q C0 Delta a x =
    Delta * (scalarTangentNumerator P Q C0 Delta a x /ₘ Delta)
  nth_rewrite 1 [← modByMonic_add_div
    (scalarTangentNumerator P Q C0 Delta a x) Delta]
  rw [hmod, zero_add]

/-! ## Degree control and the factor-normal coordinate vector -/

theorem scalarTangentUPolynomial_natDegree_lt
    {n : ℕ} (hn : 2 ≤ n) {C0 : ℝ} {R B : ℝ[X]} {a : ℝ}
    (hR : IsMonicOfDegree R n) (hB : B.natDegree < n) :
    (scalarTangentUPolynomial C0 R B a).natDegree < n := by
  let N := scalarTangentUNumerator R B a
  have hN : N.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · calc
        (C (B.eval a / R.eval a) * R).natDegree ≤
            (C (B.eval a / R.eval a)).natDegree + R.natDegree :=
          natDegree_mul_le
        _ ≤ 0 + n := Nat.add_le_add (natDegree_C _).le
          hR.natDegree_eq.le
        _ = n := by omega
    · exact hB.le
  have hquot : (N /ₘ (X - C a)).natDegree < n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  unfold scalarTangentUPolynomial
  calc
    (C C0⁻¹ * (N /ₘ (X - C a))).natDegree ≤
        (C C0⁻¹).natDegree + (N /ₘ (X - C a)).natDegree :=
      natDegree_mul_le
    _ ≤ 0 + (N /ₘ (X - C a)).natDegree :=
      Nat.add_le_add (natDegree_C _).le le_rfl
    _ < n := by simpa using hquot

theorem scalarTangentKernelPolynomial_natDegree_lt
    {n : ℕ} (hn : 2 ≤ n) {R U : ℝ[X]} {x : ℝ}
    (hR : IsMonicOfDegree R n) (hU : U.natDegree < n) :
    (scalarTangentKernelPolynomial R U x).natDegree < n := by
  let N := scalarTangentKernelNumerator R U x
  have hN : N.natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · calc
        (C (U.eval x) * R).natDegree ≤
            (C (U.eval x)).natDegree + R.natDegree := natDegree_mul_le
        _ ≤ 0 + n := Nat.add_le_add (natDegree_C _).le
          hR.natDegree_eq.le
        _ = n := by omega
    · calc
        (C (R.eval x) * U).natDegree ≤
            (C (R.eval x)).natDegree + U.natDegree := natDegree_mul_le
        _ ≤ 0 + U.natDegree :=
          Nat.add_le_add (natDegree_C _).le le_rfl
        _ ≤ n := by omega
  unfold scalarTangentKernelPolynomial
  change (N /ₘ (X - C x)).natDegree < n
  rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]
  omega

theorem scalarTangentLPolynomial_natDegree_lt
    {n : ℕ} (hn : 2 ≤ n) {Delta : ℝ[X]} {a : ℝ}
    (hDelta : IsMonicOfDegree Delta (n + 2)) :
    (scalarTangentLPolynomial Delta a).natDegree < n + 2 := by
  have hN : (Delta - C (Delta.eval a)).natDegree ≤ n + 2 := by
    have hC : (C (Delta.eval a)).natDegree ≤ n + 2 := by
      exact (natDegree_C _).le.trans (by omega)
    exact (natDegree_sub_le _ _).trans
      (max_le hDelta.natDegree_eq.le hC)
  unfold scalarTangentLPolynomial
  rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
  omega

theorem scalarTangentNumerator_natDegree_lt_two_mul
    {n : ℕ} (hn : 4 ≤ n) {P Q Delta : ℝ[X]} {C0 a x : ℝ}
    (hP : IsMonicOfDegree P n) (hQ : IsMonicOfDegree Q n)
    (hDelta : IsMonicOfDegree Delta (n + 2)) :
    (scalarTangentNumerator P Q C0 Delta a x).natDegree < 2 * n := by
  let BP := scalarTangentBP Delta P
  let BQ := scalarTangentBP Delta Q
  let UP := scalarTangentUPolynomial C0 P BP a
  let UQ := scalarTangentUPolynomial C0 Q BQ a
  let KP := scalarTangentKernelPolynomial P UP x
  let KQ := scalarTangentKernelPolynomial Q UQ x
  let pG := C (-4 * P.eval x) * KP
  let qG := C (4 * P.eval x) * KQ
  let L := scalarTangentLPolynomial Delta a
  have hBP : BP.natDegree < n :=
    scalarTangentBP_natDegree_lt (by omega) hP
  have hBQ : BQ.natDegree < n :=
    scalarTangentBP_natDegree_lt (by omega) hQ
  have hUP : UP.natDegree < n :=
    scalarTangentUPolynomial_natDegree_lt (by omega) hP hBP
  have hUQ : UQ.natDegree < n :=
    scalarTangentUPolynomial_natDegree_lt (by omega) hQ hBQ
  have hKP : KP.natDegree < n :=
    scalarTangentKernelPolynomial_natDegree_lt (by omega) hP hUP
  have hKQ : KQ.natDegree < n :=
    scalarTangentKernelPolynomial_natDegree_lt (by omega) hQ hUQ
  have hpG : pG.natDegree < n := by
    calc
      pG.natDegree ≤ (C (-4 * P.eval x)).natDegree + KP.natDegree :=
        natDegree_mul_le
      _ ≤ 0 + KP.natDegree :=
        Nat.add_le_add (natDegree_C _).le le_rfl
      _ < n := by simpa using hKP
  have hqG : qG.natDegree < n := by
    calc
      qG.natDegree ≤ (C (4 * P.eval x)).natDegree + KQ.natDegree :=
        natDegree_mul_le
      _ ≤ 0 + KQ.natDegree :=
        Nat.add_le_add (natDegree_C _).le le_rfl
      _ < n := by simpa using hKQ
  have hpGQ : (pG * Q).natDegree < 2 * n := by
    calc
      (pG * Q).natDegree ≤ pG.natDegree + Q.natDegree :=
        natDegree_mul_le
      _ < n + n := Nat.add_lt_add_of_lt_of_le hpG hQ.natDegree_eq.le
      _ = 2 * n := by omega
  have hPqG : (P * qG).natDegree < 2 * n := by
    calc
      (P * qG).natDegree ≤ P.natDegree + qG.natDegree :=
        natDegree_mul_le
      _ < n + n := Nat.add_lt_add_of_le_of_lt hP.natDegree_eq.le hqG
      _ = 2 * n := by omega
  have hsum : (pG * Q + P * qG).natDegree < 2 * n :=
    (natDegree_add_le _ _).trans_lt (max_lt hpGQ hPqG)
  have hVC : (C (scalarTangentVC P C0 x)).natDegree < 2 * n :=
    (natDegree_C _).trans_lt (by omega)
  have hfirst :
      (pG * Q + P * qG - C (scalarTangentVC P C0 x)).natDegree <
        2 * n :=
    (natDegree_sub_le _ _).trans_lt (max_lt hsum hVC)
  have hL : L.natDegree < n + 2 :=
    scalarTangentLPolynomial_natDegree_lt (by omega) hDelta
  have hnormalL :
      (C (scalarTangentNormal P Q a x) * L).natDegree < 2 * n := by
    calc
      _ ≤ (C (scalarTangentNormal P Q a x)).natDegree + L.natDegree :=
        natDegree_mul_le
      _ ≤ 0 + L.natDegree :=
        Nat.add_le_add (natDegree_C _).le le_rfl
      _ < 2 * n := by omega
  unfold scalarTangentNumerator
  dsimp only
  exact (natDegree_sub_le _ _).trans_lt (max_lt hfirst hnormalL)

theorem scalarTangentVH_natDegree_lt
    {n : ℕ} (hn : 4 ≤ n) {P Q Delta : ℝ[X]} {C0 a x : ℝ}
    (hP : IsMonicOfDegree P n) (hQ : IsMonicOfDegree Q n)
    (hDelta : IsMonicOfDegree Delta (n + 2)) :
    (scalarTangentVH P Q C0 Delta a x).natDegree < n - 2 := by
  have hN := scalarTangentNumerator_natDegree_lt_two_mul
    (C0 := C0) (a := a) (x := x) hn hP hQ hDelta
  unfold scalarTangentVH
  rw [natDegree_divByMonic _ hDelta.monic, hDelta.natDegree_eq]
  omega

/-- Coordinates `(delta C, delta H)` obtained from the exact quotient in the Hopf crossing. -/
def scalarConstructedTangent {n : ℕ} (hn : 2 ≤ n)
    (P Q : ℝ[X]) (C0 : ℝ) (Delta : ℝ[X]) (a x : ℝ) :
    Fin (n - 1) → ℝ :=
  fun j ↦ if j.1 = 0 then scalarTangentVC P C0 x
    else (scalarTangentVH P Q C0 Delta a x).coeff (j.1 - 1)

@[simp] theorem scalarConstructedTangent_CIndex
    {n : ℕ} (hn : 2 ≤ n) (P Q : ℝ[X]) (C0 : ℝ)
    (Delta : ℝ[X]) (a x : ℝ) :
    scalarConstructedTangent hn P Q C0 Delta a x
        (scalarHopfCIndex hn) = scalarTangentVC P C0 x := by
  simp [scalarConstructedTangent, scalarHopfCIndex]

theorem scalarConstructedTangent_HVariation
    {n : ℕ} (hn : 4 ≤ n) (P Q : ℝ[X]) (C0 : ℝ)
    (Delta : ℝ[X]) (a x : ℝ)
    (hdegree : (scalarTangentVH P Q C0 Delta a x).natDegree < n - 2) :
    scalarHopfHVariation (by omega : 2 ≤ n)
        (scalarConstructedTangent (by omega) P Q C0 Delta a x) =
      scalarTangentVH P Q C0 Delta a x := by
  let V := scalarTangentVH P Q C0 Delta a x
  change scalarHopfHVariation (by omega : 2 ≤ n)
      (scalarConstructedTangent (by omega) P Q C0 Delta a x) = V
  rw [V.as_sum_range_C_mul_X_pow' hdegree]
  unfold scalarHopfHVariation
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _hj
  simp [scalarConstructedTangent, scalarHopfHIndex, V]

/-! ## The reusable generic tangent-column theorem -/

theorem exists_scalarConstructedTangentConstruction
    {n : ℕ} (hn : 4 ≤ n) {P Q : ℝ[X]} {C0 a x : ℝ}
    {coreRoot : Fin (n + 2) → ℝ}
    (hP : IsMonicOfDegree P n) (hQ : IsMonicOfDegree Q n)
    (hC0 : C0 ≠ 0) (hcoreInjective : Function.Injective coreRoot)
    (hcore : ∀ i, P.eval (coreRoot i) * Q.eval (coreRoot i) = C0)
    (hext : P.eval x * Q.eval x = -C0)
    (hPa : P.eval a ≠ 0) (hQa : Q.eval a ≠ 0)
    (hcoreA : ∀ i, coreRoot i ≠ a) (hxa : x ≠ a) :
    let Delta := scalarHopfDelta (fun _ : ℝ ↦ coreRoot) 0
    IsScalarHopfTangentConstruction (by omega : 2 ≤ n)
      P Q C0 Delta a x (scalarTangentNormal P Q a x)
      (scalarConstructedTangent (by omega) P Q C0 Delta a x) := by
  dsimp only
  let Delta := scalarHopfDelta (fun _ : ℝ ↦ coreRoot) 0
  change IsScalarHopfTangentConstruction (by omega : 2 ≤ n)
    P Q C0 Delta a x (scalarTangentNormal P Q a x)
      (scalarConstructedTangent (by omega) P Q C0 Delta a x)
  let AP := scalarTangentAP Delta P
  let BP := scalarTangentBP Delta P
  let AQ := scalarTangentAP Delta Q
  let BQ := scalarTangentBP Delta Q
  let UP := scalarTangentUPolynomial C0 P BP a
  let UQ := scalarTangentUPolynomial C0 Q BQ a
  let KP := scalarTangentKernelPolynomial P UP x
  let KQ := scalarTangentKernelPolynomial Q UQ x
  let L := scalarTangentLPolynomial Delta a
  let tangent := scalarConstructedTangent (by omega : 2 ≤ n)
    P Q C0 Delta a x
  have hDelta : IsMonicOfDegree Delta (n + 2) :=
    isMonicOfDegree_finprod_X_sub_C _ _
  have hfactor : scalarTangentNumerator P Q C0 Delta a x =
      Delta * scalarTangentVH P Q C0 Delta a x := by
    simpa [Delta] using
      (scalarTangentNumerator_eq_Delta_mul_VH
        (by omega : 2 ≤ n) hP hQ hC0 hcoreInjective hcore hext hPa hQa
          hcoreA hxa)
  have hdegree := scalarTangentVH_natDegree_lt
    (C0 := C0) (a := a) (x := x) hn hP hQ hDelta
  have hvariation := scalarConstructedTangent_HVariation hn
    P Q C0 Delta a x hdegree
  refine ⟨AP, BP, AQ, BQ, UP, UQ, KP, KQ, L, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact scalarTangent_delta_eq_AP_mul_add_BP Delta P
  · exact scalarTangentBP_natDegree_lt (by omega) hP
  · exact scalarTangent_delta_eq_AP_mul_add_BP Delta Q
  · exact scalarTangentBP_natDegree_lt (by omega) hQ
  · exact scalarTangentUPolynomial_identity hC0 hPa
  · exact scalarTangentUPolynomial_identity hC0 hQa
  · exact scalarTangentKernelPolynomial_identity P UP x
  · exact scalarTangentKernelPolynomial_identity Q UQ x
  · exact scalarTangentLPolynomial_identity Delta a
  · exact scalarConstructedTangent_CIndex (by omega) P Q C0 Delta a x
  · rw [hvariation]
    simpa [scalarTangentNumerator, scalarTangentVC, AP, BP, AQ, BQ,
      UP, UQ, KP, KQ, L, tangent] using hfactor

end

end ProofProject
