module

public import ProofProject.FiveNodeExternalReturnSignTransport

@[expose] public section


/-!
# One-crossing from a five-node finite-external compact tube

This module is the exact sequence adapter between the quantitative joint
external-mass tube and the reciprocal-moment one-crossing conclusion.  It
discharges both algebraic sign transports: the zero-mass face return and the
positive normalization of the full returned core. An actual completion
orbit also requires geometric compact-tube inclusion and
the exact positive returned-core scaling.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A map preserving both weak signs preserves the half-line selected by
either orientation `1` or `-1`. -/
theorem oriented_nonneg_imp_of_weak_sign
    {orientation a b : ℝ}
    (horientation : orientation = 1 ∨ orientation = -1)
    (hweak : (0 ≤ a → 0 ≤ b) ∧ (a ≤ 0 → b ≤ 0)) :
    0 ≤ orientation * a → 0 ≤ orientation * b := by
  rcases horientation with rfl | rfl
  · simpa using hweak.1
  · simpa using hweak.2

/-- The compact joint tube, stable-mode absorption, and a positive common
normalization of every full returned core imply that the reciprocal moment
normal crosses zero at most once.

All analytic hypotheses are eventual.  In particular, the theorem does not
silently assume that a positive raw-weight chart covers support-loss
endpoints: that issue is isolated exactly in `hboxTube`. -/
theorem eventually_oneSided_fiveNodeMomentNormal_of_jointTube
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 orientation : ℝ)
    (selected : Finset κ)
    (hlam : Function.Injective lam)
    (horientation : orientation = 1 ∨ orientation = -1)
    (hC0 : C0 ≠ 0)
    {K : Set (FiveNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      FiveNodeExternalReturnedJointRegular lam eta C0 p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              lam eta C0) p) (fiveNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ orientation *
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            lam eta C0) p) (fiveNodeExternalJointDirection k))
    (w : ℕ → Fin 5 → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        (w n, Z) ∈ Metric.cthickening delta K)
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0))
    (hwpos : ∀ᶠ n in atTop, ∀ i, 0 < w n i)
    (hsum : ∀ᶠ n in atTop, ∑ i : Fin 5, w n i = 1)
    (heval : ∀ᶠ n in atTop, ∀ i,
      threeStepWeightEval lam (w n) (lam i) ≠ 0)
    (hevalReturn : ∀ᶠ n in atTop, ∀ i,
      threeStepWeightEval lam (threeStepWeightReturn lam (w n))
        (lam i) ≠ 0)
    (hgap : ∀ᶠ n in atTop, ∀ i,
      lam i - fiveNodePivot lam (w n) ≠ 0)
    (hgapReturn : ∀ᶠ n in atTop, ∀ i,
      lam i - fiveNodePivot lam (threeStepWeightReturn lam (w n)) ≠ 0)
    (hsmall : ∀ᶠ n in atTop, ∀ i,
      |fiveNodePivotDisplacement lam (w n) /
        (lam i - fiveNodePivot lam (w n))| ≤ 1 / 32)
    (hscale : ∀ᶠ n in atTop, ∃ c : ℝ, 0 < c ∧
      fiveNodeExternalReturnedCoreRescaled
          lam eta (w n) C0 (E n) =
        fun i ↦ c * w (n + 1) i) :
    let A : ℕ → ℝ := fun n ↦
      fiveNodeMomentNormal lam (w n) (fiveNodePivot lam (w n))
    (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0) := by
  let stable : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then 0 else E n k
  let neutral : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then E n k else 0
  have hneutralNonneg (n : ℕ) : 0 ≤ neutral n :=
    Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k ∈ selected <;> simp [neutral, hk, hE n k]
  have habsorb : ∀ᶠ n in atTop,
      L * stable n ≤ k0 * neutral n := by
    by_cases hLzero : L = 0
    · filter_upwards [] with n
      rw [hLzero, zero_mul]
      exact mul_nonneg hk0.le (hneutralNonneg n)
    · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
      have hepsilon : 0 < k0 / L := div_pos hk0 hLpos
      filter_upwards [hlittle (k0 / L) hepsilon] with n hn
      calc
        L * stable n ≤ L * ((k0 / L) * neutral n) := by
          apply mul_le_mul_of_nonneg_left
          · simpa [stable, neutral] using hn
          · exact hL
        _ = k0 * neutral n := by field_simp [hLzero]
  have hall : ∀ᶠ n in atTop,
      (∀ Z : κ → ℝ, (∀ k, Z k ∈ Icc 0 (E n k)) →
        (w n, Z) ∈ Metric.cthickening delta K) ∧
      L * stable n ≤ k0 * neutral n ∧
      (∀ i, 0 < w n i) ∧
      (∑ i : Fin 5, w n i = 1) ∧
      (∀ i, threeStepWeightEval lam (w n) (lam i) ≠ 0) ∧
      (∀ i, threeStepWeightEval lam
        (threeStepWeightReturn lam (w n)) (lam i) ≠ 0) ∧
      (∀ i, lam i - fiveNodePivot lam (w n) ≠ 0) ∧
      (∀ i, lam i - fiveNodePivot lam
        (threeStepWeightReturn lam (w n)) ≠ 0) ∧
      (∀ i, |fiveNodePivotDisplacement lam (w n) /
        (lam i - fiveNodePivot lam (w n))| ≤ 1 / 32) ∧
      (∃ c : ℝ, 0 < c ∧
        fiveNodeExternalReturnedCoreRescaled
            lam eta (w n) C0 (E n) =
          fun i ↦ c * w (n + 1) i) := by
    filter_upwards [hboxTube, habsorb, hwpos, hsum, heval,
      hevalReturn, hgap, hgapReturn, hsmall, hscale] with n
      hbox hnAbs hnPos hnSum hnEval hnEvalReturn hnGap hnGapReturn
      hnSmall hnScale
    exact ⟨hbox, hnAbs, hnPos, hnSum, hnEval, hnEvalReturn,
      hnGap, hnGapReturn, hnSmall, hnScale⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal lam (w n) (fiveNodePivot lam (w n))
  have hone :=
    eventually_oneSided_of_fiveNodeExternalReturnedRegularNormal_commonBox
      lam eta w E C0 orientation selected
      (A := A) (k0 := k0) (L := L) (N := N)
      horientation hE
      (fun n hn hAn ↦ by
        have hdata := hN n hn
        have hweak :=
          fiveNodeExternalReturnedRescaledRegularNormal_zero_weak_sign
            eta hlam hdata.2.2.1 hdata.2.2.2.1 hC0
            hdata.2.2.2.2.1 hdata.2.2.2.2.2.1
            hdata.2.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2.1
            hdata.2.2.2.2.2.2.2.2.1
        exact oriented_nonneg_imp_of_weak_sign horientation hweak hAn)
      (fun n hn hreturned ↦ by
        have hdata := hN n hn
        have hnextData := hN (n + 1) (Nat.le_add_right_of_le hn)
        obtain ⟨c, hc, hcScale⟩ := hdata.2.2.2.2.2.2.2.2.2
        have hdetPlus :
            (finiteMomentGram 3 lam (w (n + 1))).det ≠ 0 :=
          finiteMomentGram_three_det_ne_zero_of_positive_five
            hlam hnextData.2.2.1
        have hdetScaled : (finiteMomentGram 3 lam
            (fun i ↦ c * w (n + 1) i)).det ≠ 0 :=
          finiteMomentGram_three_det_ne_zero_of_positive_five hlam
            (fun i ↦ mul_pos hc (hnextData.2.2.1 i))
        have hiff :=
          fiveNodeExternalReturnedRescaledRegularNormal_sign_iff_of_eq_pos_mul
            eta hc hcScale hdetPlus hdetScaled
        have hcanonical :
            fiveNodeCanonicalRegularNormal lam (w (n + 1)) =
              A (n + 1) := by
          exact fiveNodeCanonicalRegularNormal_eq_momentNormal
            hlam hnextData.2.2.1 (by
              simpa only [threeStepWeightPolynomial_eval] using
                hnextData.2.2.2.2.1)
        have hweak :
            (0 ≤ fiveNodeExternalReturnedRescaledRegularNormal
                lam eta (w n) C0 (E n) → 0 ≤ A (n + 1)) ∧
            (fiveNodeExternalReturnedRescaledRegularNormal
                lam eta (w n) C0 (E n) ≤ 0 → A (n + 1) ≤ 0) := by
          constructor
          · intro h
            rw [← hcanonical]
            exact hiff.1.mp h
          · intro h
            rw [← hcanonical]
            exact hiff.2.mp h
        exact oriented_nonneg_imp_of_weak_sign
          horientation hweak hreturned)
      (fun n hn Z hZ ↦ by
        have hbox := (hN n hn).1 Z hZ
        exact
          (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormal_of_jointRegular
            lam eta (w n) C0 (htubeRegular _ hbox)).of_le (by norm_num))
      (fun n hn Z hZ k hk ↦ by
        have hbox := (hN n hn).1 Z hZ
        rw [←
          fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
            lam eta C0 (w n) Z (htubeRegular _ hbox) k]
        exact htubeSelected _ hbox k hk)
      (fun n hn Z hZ k hk ↦ by
        have hbox := (hN n hn).1 Z hZ
        rw [←
          fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
            lam eta C0 (w n) Z (htubeRegular _ hbox) k]
        exact htubeAll _ hbox k)
      (fun n hn ↦ by
        simpa [stable, neutral] using (hN n hn).2.1)
  simpa only [A] using hone

end

end ProofProject
