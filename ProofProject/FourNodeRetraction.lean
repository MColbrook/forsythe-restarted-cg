module

public import ProofProject.TwoStepWeightMap

@[expose] public section


/-!
# Normalized retraction to a spectral face

This is the endpoint-uniform retraction used after the external weights have
been placed under one geometric envelope.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def faceMass (S : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i

def faceRetraction (S : Finset ι) (w : ι → ℝ) : ι → ℝ := fun i ↦
  if i ∈ S then w i / faceMass S w else 0

theorem faceMass_add_outsideMass (S : Finset ι) (w : ι → ℝ) :
    faceMass S w +
        (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i) =
      ∑ i, w i := by
  simpa [faceMass] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S) w)

theorem faceRetraction_supported (S : Finset ι) (w : ι → ℝ) :
    ∀ i ∉ S, faceRetraction S w i = 0 := by
  intro i hi
  simp [faceRetraction, hi]

theorem faceRetraction_nonneg
    {S : Finset ι} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hmass : 0 ≤ faceMass S w) :
    ∀ i, 0 ≤ faceRetraction S w i := by
  intro i
  simp only [faceRetraction]
  split
  · exact div_nonneg (hw i) hmass
  · exact le_rfl

theorem faceRetraction_sum
    {S : Finset ι} {w : ι → ℝ} (hmass : faceMass S w ≠ 0) :
    ∑ i, faceRetraction S w i = 1 := by
  have hrestrict :
      ∑ i ∈ S, faceRetraction S w i = ∑ i, faceRetraction S w i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp [faceRetraction, hi]
  rw [← hrestrict]
  have heq : ∑ i ∈ S, faceRetraction S w i =
      ∑ i ∈ S, w i / faceMass S w := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [faceRetraction, hi]
  rw [heq]
  rw [← Finset.sum_div]
  exact div_self hmass

/-- Retracting a probability weight to a face preserves the simplex as soon
as at least half of the mass remains on that face.  This avoids
any lower bound on the individual face coordinates, so it remains valid at
the endpoint cycles. -/
theorem faceRetraction_mem_stdSimplex
    {S : Finset ι} {w : ι → ℝ}
    (hw : w ∈ stdSimplex ℝ ι)
    (hhalf :
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i) ≤ 1 / 2) :
    faceRetraction S w ∈ stdSimplex ℝ ι := by
  let U := ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i
  let m := faceMass S w
  have hmU : m + U = 1 := by
    simpa [m, U, hw.2] using faceMass_add_outsideMass S w
  have hUhalf : U ≤ 1 / 2 := by simpa [U] using hhalf
  have hmhalf : 1 / 2 ≤ m := by
    linarith
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hmhalf
  exact ⟨faceRetraction_nonneg hw.1 hmpos.le, faceRetraction_sum hmpos.ne'⟩

theorem faceRetraction_eq_self
    {S : Finset ι} {w : ι → ℝ}
    (hsupport : ∀ i ∉ S, w i = 0)
    (hsum : ∑ i, w i = 1) :
    faceRetraction S w = w := by
  have hmass : faceMass S w = 1 := by
    have hsplit := faceMass_add_outsideMass S w
    have hout : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hsupport i (Finset.mem_filter.mp hi).2
    linarith
  funext i
  by_cases hi : i ∈ S
  · simp [faceRetraction, hi, hmass]
  · simp [faceRetraction, hi, hsupport i hi]

theorem faceRetraction_dist_le_twice_outsideMass
    {S : Finset ι} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1)
    (hhalf : (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i) ≤ 1 / 2) :
    dist (faceRetraction S w) w ≤
      2 * (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i) := by
  let U := ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), w i
  let m := faceMass S w
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ hw i
  have hm : m + U = 1 := by
    simpa [m, U, hsum] using faceMass_add_outsideMass S w
  have hmhalf : 1 / 2 ≤ m := by linarith
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hmhalf
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) hU)).2
  intro i
  by_cases hi : i ∈ S
  · have hwi1 : w i ≤ 1 := by
      calc
        w i ≤ ∑ j, w j :=
          Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
        _ = 1 := hsum
    have hwi2m : w i ≤ 2 * m := by linarith
    have hformula : w i / m - w i = w i * U / m := by
      field_simp
      nlinarith
    have hdiffNonneg : 0 ≤ w i / m - w i := by
      rw [hformula]
      exact div_nonneg (mul_nonneg (hw i) hU) hmpos.le
    rw [Real.dist_eq, faceRetraction, if_pos hi, abs_of_nonneg hdiffNonneg,
      hformula]
    apply (div_le_iff₀ hmpos).2
    have hmul := mul_le_mul_of_nonneg_right hwi2m hU
    nlinarith
  · have hiFilter : i ∈ Finset.univ.filter (fun j ↦ j ∉ S) := by simp [hi]
    have hwiU : w i ≤ U := by
      dsimp [U]
      exact Finset.single_le_sum (fun j _ ↦ hw j) hiFilter
    rw [Real.dist_eq, faceRetraction, if_neg hi, zero_sub, abs_neg,
      abs_of_nonneg (hw i)]
    linarith

theorem contDiffAt_faceRetraction
    {S : Finset ι} {w : ι → ℝ} (hmass : faceMass S w ≠ 0) :
    ContDiffAt ℝ 1 (faceRetraction S) w := by
  apply contDiffAt_pi'
  intro i
  by_cases hi : i ∈ S
  · have hcoord : ContDiffAt ℝ 1 (fun v : ι → ℝ ↦ v i) w := by fun_prop
    have hmassDiff : ContDiffAt ℝ 1 (faceMass S) w := by
      unfold faceMass
      fun_prop
    simp only [faceRetraction, if_pos hi]
    change ContDiffAt ℝ 1 ((fun v : ι → ℝ ↦ v i) / faceMass S) w
    exact hcoord.div hmassDiff hmass
  · simp [faceRetraction, hi, contDiffAt_const]

end

end ProofProject
