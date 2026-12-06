module

public import ProofProject.FiveNodeNeutralCocycle
public import ProofProject.FourNodeNeutralCocycle

@[expose] public section


/-!
# A collision-free paired neutral cocycle on a five-node face

The paired scalar in five-node estimates does not actually require a case split
between a distinct sixth completion root and a confluent one. The positive
linear combination of the two external evaluations annihilates the missing
degree-five nodal direction. Consequently it is represented by ordinary
Lagrange values on the five retained nodes, even for a double completion
root. This module gives that reduction and the exact logarithmic increment.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 500000

/-- Lagrange cardinal value for the retained five-node set. -/
def fiveNodeLagrangeCoeff
    (lam : ι → ℝ) (S : Finset ι) (t : ℝ) (i : ι) : ℝ :=
  (Lagrange.basis S lam i).eval t

theorem sum_fiveNodeLagrangeCoeff
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 5) (t : ℝ) :
    ∑ i ∈ S, fiveNodeLagrangeCoeff lam S t i = 1 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  calc
    ∑ i ∈ S, fiveNodeLagrangeCoeff lam S t i =
        (Lagrange.interpolate S lam (1 : ι → ℝ)).eval t := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [fiveNodeLagrangeCoeff]
    _ = 1 := by rw [Lagrange.interpolate_one hlam hSne]; simp

theorem fiveNode_lagrange_eval
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 5) {f : ℝ[X]}
    (hf : f.degree < (5 : WithBot ℕ)) (t : ℝ) :
    f.eval t = ∑ i ∈ S,
      fiveNodeLagrangeCoeff lam S t i * f.eval (lam i) := by
  have hfS : f.degree < (S.card : WithBot ℕ) := by simpa [hS] using hf
  have heq := Lagrange.eq_interpolate (s := S) (v := lam) hlam hfS
  calc
    f.eval t = (Lagrange.interpolate S lam
        (fun i ↦ f.eval (lam i))).eval t := by rw [← heq]
    _ = ∑ i ∈ S,
        fiveNodeLagrangeCoeff lam S t i * f.eval (lam i) := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [fiveNodeLagrangeCoeff, mul_comm]

/-- The retained-node coefficient of the positive paired external
functional. -/
def fiveNodePairedLagrangeCoeff
    (lam : ι → ℝ) (S : Finset ι)
    (qMinus qPlus hMinus hPlus : ℝ) (i : ι) : ℝ :=
  qMinus * fiveNodeLagrangeCoeff lam S hMinus i +
    qPlus * fiveNodeLagrangeCoeff lam S hPlus i

theorem sum_fiveNodePairedLagrangeCoeff
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 5) (qMinus qPlus hMinus hPlus : ℝ) :
    ∑ i ∈ S,
        fiveNodePairedLagrangeCoeff lam S qMinus qPlus hMinus hPlus i =
      qMinus + qPlus := by
  simp_rw [fiveNodePairedLagrangeCoeff]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fiveNodeLagrangeCoeff hlam hS hMinus,
    sum_fiveNodeLagrangeCoeff hlam hS hPlus, mul_one, mul_one]

/-- Degree-five paired interpolation. The single condition on the nodal
polynomial is precisely the cancellation in the five-node estimates. This formulation is
valid whether the sixth completion root is distinct or confluent. -/
theorem fiveNode_paired_lagrange_eval_degree_lt_six
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 5)
    {qMinus qPlus hMinus hPlus : ℝ}
    (hnodal :
      qMinus * (Lagrange.nodal S lam).eval hMinus +
        qPlus * (Lagrange.nodal S lam).eval hPlus = 0)
    {f : ℝ[X]} (hf : f.degree < (6 : WithBot ℕ)) :
    qMinus * f.eval hMinus + qPlus * f.eval hPlus =
      ∑ i ∈ S,
        fiveNodePairedLagrangeCoeff lam S qMinus qPlus hMinus hPlus i *
          f.eval (lam i) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  let D : ℝ[X] := Lagrange.nodal S lam
  let r : ℝ[X] := f %ₘ D
  let q : ℝ[X] := f /ₘ D
  have hDmonic : D.Monic := by
    exact Lagrange.nodal_monic
  have hDnat : D.natDegree = 5 := by
    simpa [D, hS] using (Lagrange.natDegree_nodal
      (R := ℝ) (s := S) (v := lam))
  have hfnat : f.natDegree < 6 := by
    exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf
  have hqnat : q.natDegree = 0 := by
    rw [show q.natDegree = f.natDegree - D.natDegree by
      exact Polynomial.natDegree_divByMonic f hDmonic,
      hDnat]
    omega
  have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqnat
  have hdivision : r + D * q = f := by
    exact Polynomial.modByMonic_add_div f D
  have hrdeg : r.degree < (5 : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt f hDmonic
    simpa [r, D, Lagrange.degree_nodal, hS] using h
  have hreval (t : ℝ) :
      f.eval t = r.eval t + D.eval t * q.coeff 0 := by
    have h := congrArg (fun p : ℝ[X] ↦ p.eval t) hdivision
    rw [hqC] at h
    simp only [eval_add, eval_mul, eval_C] at h
    exact h.symm
  have hrnode (i : ι) (hi : i ∈ S) : r.eval (lam i) = f.eval (lam i) := by
    have hroot : D.eval (lam i) = 0 := by
      simpa [D] using Lagrange.eval_nodal_at_node
        (v := lam) (s := S) hi
    have h := hreval (lam i)
    rw [hroot, zero_mul, add_zero] at h
    exact h.symm
  have hrminus := fiveNode_lagrange_eval hlam hS hrdeg hMinus
  have hrplus := fiveNode_lagrange_eval hlam hS hrdeg hPlus
  have hnodal' : qMinus * D.eval hMinus + qPlus * D.eval hPlus = 0 := by
    simpa [D] using hnodal
  calc
    qMinus * f.eval hMinus + qPlus * f.eval hPlus =
        qMinus * (r.eval hMinus + D.eval hMinus * q.coeff 0) +
          qPlus * (r.eval hPlus + D.eval hPlus * q.coeff 0) := by
      rw [hreval hMinus, hreval hPlus]
    _ = qMinus * r.eval hMinus + qPlus * r.eval hPlus := by
      calc
        qMinus * (r.eval hMinus + D.eval hMinus * q.coeff 0) +
            qPlus * (r.eval hPlus + D.eval hPlus * q.coeff 0) =
          qMinus * r.eval hMinus + qPlus * r.eval hPlus +
            (qMinus * D.eval hMinus + qPlus * D.eval hPlus) *
              q.coeff 0 := by ring
        _ = _ := by rw [hnodal']; ring
    _ = qMinus * (∑ i ∈ S,
          fiveNodeLagrangeCoeff lam S hMinus i * r.eval (lam i)) +
        qPlus * (∑ i ∈ S,
          fiveNodeLagrangeCoeff lam S hPlus i * r.eval (lam i)) := by
      rw [← hrminus, ← hrplus]
    _ = ∑ i ∈ S,
        fiveNodePairedLagrangeCoeff lam S qMinus qPlus hMinus hPlus i *
          f.eval (lam i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrnode i hi]
      simp only [fiveNodePairedLagrangeCoeff]
      ring

/-- Additive form of the paired neutral scalar. -/
def fiveNodePairedLogCocycle
    (w : ι → ℝ) (externalMinus externalPlus : ι)
    (S : Finset ι) (gamma : ι → ℝ) (qMinus qPlus : ℝ) : ℝ :=
  qMinus * Real.log (w externalMinus) +
    qPlus * Real.log (w externalPlus) +
    ∑ i ∈ S, gamma i * Real.log (w i)

/-- Exact two-block increment of the paired scalar. -/
theorem fiveNodePairedLogCocycle_increment
    {lam y z u : ι → ℝ} {externalMinus externalPlus : ι}
    {S : Finset ι} {gamma : ι → ℝ} {qMinus qPlus : ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwMinus : 0 < spectralWeight y externalMinus)
    (hwPlus : 0 < spectralWeight y externalPlus)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMMinus :
      threeStepTwoBlockMultiplier lam y z (lam externalMinus) ≠ 0)
    (hMPlus :
      threeStepTwoBlockMultiplier lam y z (lam externalPlus) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0) :
    fiveNodePairedLogCocycle (spectralWeight u) externalMinus externalPlus
          S gamma qMinus qPlus -
        fiveNodePairedLogCocycle (spectralWeight y) externalMinus externalPlus
          S gamma qMinus qPlus =
      2 * (qMinus * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam externalMinus)| +
        qPlus * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam externalPlus)| +
        ∑ i ∈ S, gamma i * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam i)|) := by
  have hm := log_spectralWeight_threeStep_twoBlock_increment
    hyz hzu externalMinus hwMinus hMMinus
  have hp := log_spectralWeight_threeStep_twoBlock_increment
    hyz hzu externalPlus hwPlus hMPlus
  have hc (i : ι) (hi : i ∈ S) :=
    log_spectralWeight_threeStep_twoBlock_increment
      hyz hzu i (hwCore i hi) (hMCore i hi)
  unfold fiveNodePairedLogCocycle
  have hsumDiff :
      (∑ i ∈ S, gamma i * Real.log (spectralWeight u i)) -
          ∑ i ∈ S, gamma i * Real.log (spectralWeight y i) =
        ∑ i ∈ S, gamma i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsumInc :
      ∑ i ∈ S, gamma i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i)) =
        2 * ∑ i ∈ S, gamma i * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam i)| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hc i hi]
    ring
  calc
    _ = qMinus *
          (Real.log (spectralWeight u externalMinus) -
            Real.log (spectralWeight y externalMinus)) +
        qPlus *
          (Real.log (spectralWeight u externalPlus) -
            Real.log (spectralWeight y externalPlus)) +
        ((∑ i ∈ S, gamma i * Real.log (spectralWeight u i)) -
          ∑ i ∈ S, gamma i * Real.log (spectralWeight y i)) := by ring
    _ = qMinus *
          (Real.log (spectralWeight u externalMinus) -
            Real.log (spectralWeight y externalMinus)) +
        qPlus *
          (Real.log (spectralWeight u externalPlus) -
            Real.log (spectralWeight y externalPlus)) +
        ∑ i ∈ S, gamma i *
          (Real.log (spectralWeight u i) -
            Real.log (spectralWeight y i)) := by rw [hsumDiff]
    _ = _ := by rw [hm, hp, hsumInc]; ring

/-- Quantitative logarithmic Taylor bound used after the paired first-order
cancellation. -/
theorem fiveNode_paired_log_linear_remainder_bound
    {S : Finset ι} {gamma u : ι → ℝ}
    {qMinus qPlus uMinus uPlus linear : ℝ}
    (hsmallMinus : |uMinus| ≤ 1 / 2)
    (hsmallPlus : |uPlus| ≤ 1 / 2)
    (hsmallCore : ∀ i ∈ S, |u i| ≤ 1 / 2)
    (hlinear :
      -qMinus * uMinus - qPlus * uPlus +
          ∑ i ∈ S, gamma i * u i = linear) :
    |(qMinus * Real.log (1 - uMinus) +
          qPlus * Real.log (1 - uPlus) +
          ∑ i ∈ S, gamma i * Real.log (1 + u i)) - linear| ≤
      2 * (|qMinus| * uMinus ^ 2 + |qPlus| * uPlus ^ 2 +
        ∑ i ∈ S, |gamma i| * (u i) ^ 2) := by
  have hm := abs_log_one_sub_add_le_two_sq hsmallMinus
  have hp := abs_log_one_sub_add_le_two_sq hsmallPlus
  have hc (i : ι) (hi : i ∈ S) :=
    abs_log_one_add_sub_le_two_sq (hsmallCore i hi)
  have hdecomp :
      (qMinus * Real.log (1 - uMinus) +
          qPlus * Real.log (1 - uPlus) +
          ∑ i ∈ S, gamma i * Real.log (1 + u i)) - linear =
        qMinus * (Real.log (1 - uMinus) + uMinus) +
          qPlus * (Real.log (1 - uPlus) + uPlus) +
          ∑ i ∈ S, gamma i * (Real.log (1 + u i) - u i) := by
    have hsumSplit :
        (∑ i ∈ S, gamma i * Real.log (1 + u i)) -
            ∑ i ∈ S, gamma i * u i =
          ∑ i ∈ S, gamma i * (Real.log (1 + u i) - u i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [← hlinear]
    calc
      _ = qMinus * (Real.log (1 - uMinus) + uMinus) +
          qPlus * (Real.log (1 - uPlus) + uPlus) +
          ((∑ i ∈ S, gamma i * Real.log (1 + u i)) -
            ∑ i ∈ S, gamma i * u i) := by ring
      _ = _ := by rw [hsumSplit]
  rw [hdecomp]
  calc
    _ ≤ |qMinus * (Real.log (1 - uMinus) + uMinus)| +
          |qPlus * (Real.log (1 - uPlus) + uPlus)| +
          |∑ i ∈ S, gamma i * (Real.log (1 + u i) - u i)| := by
      exact (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ |qMinus| * (2 * uMinus ^ 2) +
          |qPlus| * (2 * uPlus ^ 2) +
          ∑ i ∈ S, |gamma i| * (2 * (u i) ^ 2) := by
      rw [abs_mul, abs_mul]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      · calc
          |∑ i ∈ S, gamma i * (Real.log (1 + u i) - u i)| ≤
              ∑ i ∈ S,
                |gamma i * (Real.log (1 + u i) - u i)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ S, |gamma i| * (2 * (u i) ^ 2) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hc i hi) (abs_nonneg _)
    _ = 2 * (|qMinus| * uMinus ^ 2 + |qPlus| * uPlus ^ 2 +
          ∑ i ∈ S, |gamma i| * (u i) ^ 2) := by
      have hsumScale :
          ∑ i ∈ S, |gamma i| * (2 * (u i) ^ 2) =
            2 * ∑ i ∈ S, |gamma i| * (u i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hsumScale]
      ring

/-- The normalized first-order terms of the paired cocycle cancel exactly,
leaving only the radial energy term. -/
theorem fiveNode_paired_normalized_linear_identity
    {S : Finset ι} {gamma eps : ι → ℝ}
    {qMinus qPlus epsMinus epsPlus x denom : ℝ}
    (hdenom : denom ≠ 0)
    (hsum : ∑ i ∈ S, gamma i = qMinus + qPlus)
    (hinterp : qMinus * epsMinus + qPlus * epsPlus =
      ∑ i ∈ S, gamma i * eps i) :
    -qMinus * ((epsMinus + x) / denom) -
        qPlus * ((epsPlus + x) / denom) +
        ∑ i ∈ S, gamma i * ((eps i - x) / denom) =
      -2 * (qMinus + qPlus) * x / denom := by
  have hsumDiv :
      ∑ i ∈ S, gamma i * ((eps i - x) / denom) =
        ((∑ i ∈ S, gamma i * eps i) -
          (∑ i ∈ S, gamma i) * x) / denom := by
    calc
      ∑ i ∈ S, gamma i * ((eps i - x) / denom) =
          ∑ i ∈ S, (gamma i * eps i - gamma i * x) / denom := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i ∈ S, (gamma i * eps i - gamma i * x)) / denom := by
        rw [Finset.sum_div]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsumDiv, hsum, ← hinterp]
  field_simp [hdenom]
  ring

/-- After the exact paired cancellation, the positive radial defect dominates
the quadratic logarithmic remainder. This is the scalar inequality used in
the straddling-mode case of the five-node estimates. -/
theorem fiveNode_paired_normalized_log_nonneg
    {S : Finset ι} {gamma eps : ι → ℝ}
    {qMinus qPlus epsMinus epsPlus x denom H d C : ℝ}
    (hH : 0 < H) (hqMinus : 0 < qMinus) (hqPlus : 0 < qPlus)
    (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hdenomLower : H / 2 ≤ denom) (hdenomUpper : denom ≤ H)
    (hx : x = denom - H) (hxd : |x| ≤ d)
    (hradial : d / 2 ≤ H - denom)
    (hsum : ∑ i ∈ S, gamma i = qMinus + qPlus)
    (hinterp : qMinus * epsMinus + qPlus * epsPlus =
      ∑ i ∈ S, gamma i * eps i)
    (hepsMinus : |epsMinus| ≤ C * d)
    (hepsPlus : |epsPlus| ≤ C * d)
    (hepsCore : ∀ i ∈ S, |eps i| ≤ C * d)
    (hsmall : (2 * (C + 1) / H) * d ≤ 1 / 2)
    (hdom :
      (2 * (qMinus + qPlus + ∑ i ∈ S, |gamma i|) *
          (2 * (C + 1) / H) ^ 2) * d ≤
        (qMinus + qPlus) / H) :
    0 ≤ qMinus * Real.log (1 - (epsMinus + x) / denom) +
      qPlus * Real.log (1 - (epsPlus + x) / denom) +
      ∑ i ∈ S, gamma i * Real.log (1 + (eps i - x) / denom) := by
  let A := 2 * (C + 1) / H
  let L := ∑ i ∈ S, |gamma i|
  let R := 2 * (qMinus + qPlus + L) * A ^ 2
  have hdenomPos : 0 < denom := (half_pos hH).trans_le hdenomLower
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hqsum : 0 < qMinus + qPlus := add_pos hqMinus hqPlus
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnorm
      {e z : ℝ} (he : |e| ≤ C * d) (hz : |z| ≤ d) :
      |(e + z) / denom| ≤ A * d := by
    rw [abs_div, abs_of_pos hdenomPos]
    apply (div_le_iff₀ hdenomPos).2
    have hnum : |e + z| ≤ (C + 1) * d := by
      calc
        |e + z| ≤ |e| + |z| := abs_add_le _ _
        _ ≤ C * d + d := add_le_add he hz
        _ = (C + 1) * d := by ring
    have hscale : 1 ≤ (2 / H) * denom := by
      rw [show (2 / H) * denom = (2 * denom) / H by ring]
      exact (le_div_iff₀ hH).2 (by nlinarith)
    calc
      |e + z| ≤ (C + 1) * d := hnum
      _ ≤ ((2 / H) * denom) * ((C + 1) * d) := by
        exact le_mul_of_one_le_left (mul_nonneg (by positivity) hd) hscale
      _ = A * d * denom := by dsimp [A]; ring
  have hnormSub
      {e : ℝ} (he : |e| ≤ C * d) :
      |(e - x) / denom| ≤ A * d := by
    have hxneg : |-x| ≤ d := by simpa using hxd
    simpa [sub_eq_add_neg] using hnorm he hxneg
  have huMinus : |(epsMinus + x) / denom| ≤ A * d :=
    hnorm hepsMinus hxd
  have huPlus : |(epsPlus + x) / denom| ≤ A * d :=
    hnorm hepsPlus hxd
  have huCore (i : ι) (hi : i ∈ S) :
      |(eps i - x) / denom| ≤ A * d :=
    hnormSub (hepsCore i hi)
  have hsmallMinus : |(epsMinus + x) / denom| ≤ 1 / 2 :=
    huMinus.trans (by simpa [A] using hsmall)
  have hsmallPlus : |(epsPlus + x) / denom| ≤ 1 / 2 :=
    huPlus.trans (by simpa [A] using hsmall)
  have hsmallCore (i : ι) (hi : i ∈ S) :
      |(eps i - x) / denom| ≤ 1 / 2 :=
    (huCore i hi).trans (by simpa [A] using hsmall)
  let linear := -2 * (qMinus + qPlus) * x / denom
  have hlinear :
      -qMinus * ((epsMinus + x) / denom) -
          qPlus * ((epsPlus + x) / denom) +
          ∑ i ∈ S, gamma i * ((eps i - x) / denom) = linear := by
    simpa [linear] using fiveNode_paired_normalized_linear_identity
      (S := S) (gamma := gamma) (eps := eps)
      hdenomPos.ne' hsum hinterp
  have hrem := fiveNode_paired_log_linear_remainder_bound
    (S := S) (gamma := gamma)
    (u := fun i ↦ (eps i - x) / denom)
    (qMinus := qMinus) (qPlus := qPlus)
    (uMinus := (epsMinus + x) / denom)
    (uPlus := (epsPlus + x) / denom)
    (linear := linear) hsmallMinus hsmallPlus hsmallCore hlinear
  have hsquaresMinus : ((epsMinus + x) / denom) ^ 2 ≤ (A * d) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg (mul_nonneg hA hd)] using huMinus
  have hsquaresPlus : ((epsPlus + x) / denom) ^ 2 ≤ (A * d) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg (mul_nonneg hA hd)] using huPlus
  have hsquaresCore (i : ι) (hi : i ∈ S) :
      ((eps i - x) / denom) ^ 2 ≤ (A * d) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg (mul_nonneg hA hd)] using huCore i hi
  have hweighted :
      |qMinus| * ((epsMinus + x) / denom) ^ 2 +
          |qPlus| * ((epsPlus + x) / denom) ^ 2 +
          ∑ i ∈ S, |gamma i| * ((eps i - x) / denom) ^ 2 ≤
        (qMinus + qPlus + L) * (A * d) ^ 2 := by
    have hsumSq :
        ∑ i ∈ S, |gamma i| * ((eps i - x) / denom) ^ 2 ≤
          L * (A * d) ^ 2 := by
      calc
        _ ≤ ∑ i ∈ S, |gamma i| * (A * d) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hsquaresCore i hi) (abs_nonneg _)
        _ = L * (A * d) ^ 2 := by rw [Finset.sum_mul]
    rw [abs_of_pos hqMinus, abs_of_pos hqPlus]
    nlinarith [mul_nonneg hqMinus.le (sub_nonneg.mpr hsquaresMinus),
      mul_nonneg hqPlus.le (sub_nonneg.mpr hsquaresPlus)]
  have hrem' :
      |(qMinus * Real.log (1 - (epsMinus + x) / denom) +
          qPlus * Real.log (1 - (epsPlus + x) / denom) +
          ∑ i ∈ S, gamma i * Real.log (1 + (eps i - x) / denom)) -
          linear| ≤ R * d ^ 2 := by
    calc
      _ ≤ 2 * (|qMinus| * ((epsMinus + x) / denom) ^ 2 +
          |qPlus| * ((epsPlus + x) / denom) ^ 2 +
          ∑ i ∈ S, |gamma i| * ((eps i - x) / denom) ^ 2) := hrem
      _ ≤ 2 * ((qMinus + qPlus + L) * (A * d) ^ 2) :=
        mul_le_mul_of_nonneg_left hweighted (by norm_num)
      _ = R * d ^ 2 := by dsimp [R]; ring
  have hlinearLower : (qMinus + qPlus) / H * d ≤ linear := by
    dsimp [linear]
    rw [hx]
    have hfrac : (H - denom) / H ≤ (H - denom) / denom := by
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hdenomUpper)
        hdenomPos hdenomUpper
    calc
      (qMinus + qPlus) / H * d ≤
          (qMinus + qPlus) / H * (2 * (H - denom)) := by
        exact mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg hqsum.le hH.le)
      _ = 2 * (qMinus + qPlus) * ((H - denom) / H) := by ring
      _ ≤ 2 * (qMinus + qPlus) * ((H - denom) / denom) := by
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = -2 * (qMinus + qPlus) * (denom - H) / denom := by ring
  have hbudget : R * d ^ 2 ≤ (qMinus + qPlus) / H * d := by
    have hdom' : R * d ≤ (qMinus + qPlus) / H := by
      simpa [R, L, A] using hdom
    nlinarith
  have hlower := neg_abs_le
    ((qMinus * Real.log (1 - (epsMinus + x) / denom) +
          qPlus * Real.log (1 - (epsPlus + x) / denom) +
          ∑ i ∈ S, gamma i * Real.log (1 + (eps i - x) / denom)) -
      linear)
  linarith

end

end ProofProject
