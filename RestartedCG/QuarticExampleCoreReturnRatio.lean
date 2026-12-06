module

public import RestartedCG.QuarticExampleCoreReturnRatioStatement
public import RestartedCG.QuarticExampleAffineResidue
public import RestartedCG.QuarticExampleMomentOrthogonality
public import ProofProject.GeneralDoubleOrthogonality

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem coreResidualOrthogonal (x : ℝ × (Fin 8 → ℝ))
    (ha : x.2 6 = 0) (hb : x.2 7 = 0) (hd : (prescribedJointGram x).det ≠ 0)
    (p : Polynomial ℝ) (hp : p.natDegree < 4) :
    ∑ i, prescribedCoreResidues x i * p.eval (prescribedCoreNodes x.1 i) = 0 := by
  have h := prescribedJointResidualMoments x.1 x.2 hd p hp
  let f (j : Fin (6 + 2)) := x.2 j * prescribedJointResidualFactor j x *
    p.eval (prescribedParametricNode j x.1)
  change (∑ j : Fin (6 + 2), f j) = 0 at h
  rw [Fin.sum_univ_add f] at h
  change (∑ i : Fin 6, f (Fin.castAdd 2 i)) + ∑ j : Fin 2, f (Fin.natAdd 6 j) = 0 at h
  have hz (j : Fin 2) : f (Fin.natAdd 6 j) = 0 := by
    fin_cases j
    · change x.2 6 * _ * _ = 0
      rw [ha, zero_mul, zero_mul]
    · change x.2 7 * _ * _ = 0
      rw [hb, zero_mul, zero_mul]
  simp only [hz, Finset.sum_const_zero, add_zero] at h
  exact h

theorem prescribedCoreResidueFactor
    (x : ℝ × (Fin 8 → ℝ))
    (hn : Function.Injective (prescribedCoreNodes x.1))
    (he₀ : x.2 6 = 0) (he₁ : x.2 7 = 0) (hd : (prescribedJointGram x).det ≠ 0)
    (hs : prescribedCoreResidueSlope x ≠ 0)
    (i : Fin 6) :
    prescribedCoreResidues x i * prescribedCoreNodalDerivative (prescribedCoreNodes x.1) i =
      prescribedCoreResidueSlope x * (prescribedCoreNodes x.1 i - prescribedCoreRecoveryRoot x) := by
  have h := prescribedAffineCoreResidue _ _ hn (coreResidualOrthogonal x he₀ he₁ hd) i
  rw [h]
  change prescribedCoreResidueSlope x * prescribedCoreNodes x.1 i +
    prescribedResidueIntercept (prescribedCoreNodes x.1) (prescribedCoreResidues x) = _
  unfold prescribedCoreRecoveryRoot
  field_simp [hs] <;> ring

theorem prescribedCoreReturnAffineRatio : PrescribedCoreReturnAffineRatio := by
  intro x y hn he₀ he₁ hd hd' hZ hZ' hs hs' hgap i
  let j := rawCoreIndex i
  let Z := prescribedJointRawNormalization x
  let Z' := prescribedJointRawNormalization y
  let m := prescribedCoreResidueSlope x
  let m' := prescribedCoreResidueSlope y
  let ξ := prescribedCoreNodes x.1 i
  let a := prescribedCoreRecoveryRoot x
  let a' := prescribedCoreRecoveryRoot y
  let p := prescribedJointResidualFactor j x
  let p' := prescribedJointResidualFactor j y
  let D := prescribedCoreNodalDerivative (prescribedCoreNodes x.1) i
  have hy₀ : y.2 6 = 0 := by
    change x.2 6 * prescribedJointResidualFactor 6 x ^ 2 / Z = 0
    rw [he₀, zero_mul, zero_div]
  have hy₁ : y.2 7 = 0 := by
    change x.2 7 * prescribedJointResidualFactor 7 x ^ 2 / Z = 0
    rw [he₁, zero_mul, zero_div]
  have hxrep : x.2 j * p * D = m * (ξ - a) :=
    prescribedCoreResidueFactor x hn he₀ he₁ hd hs i
  have hyrep : y.2 j * p' * D = m' * (ξ - a') :=
    prescribedCoreResidueFactor y hn hy₀ hy₁ hd' hs' i
  have hpy : (x.2 j * p * D) * (p * p') / Z = m' * (ξ - a') := by
    rw [← hyrep]
    change _ = (x.2 j * p ^ 2 / Z) * p' * D
    ring
  have hp : p * p' = (Z * m' / m) * ((ξ - a') / (ξ - a)) := by
    rw [hxrep] at hpy
    change m * (ξ - a) * (p * p') / Z = m' * (ξ - a') at hpy
    have hden : m * (ξ - a) ≠ 0 := mul_ne_zero hs (hgap i)
    have he := (div_eq_iff hZ).mp hpy
    calc
      p * p' = (m * (ξ - a) * (p * p')) / (m * (ξ - a)) := by
        apply (eq_div_iff hden).2
        ring
      _ = (m' * (ξ - a') * Z) / (m * (ξ - a)) := by rw [he]
      _ = _ := by field_simp [hs, hgap i] <;> ring
  change (x.2 j * p ^ 2 / Z) * p' ^ 2 / Z' =
    x.2 j * ((Z * m' / m) ^ 2 / (Z * Z')) * ((ξ - a') / (ξ - a)) ^ 2
  have heq : (x.2 j * p ^ 2 / Z) * p' ^ 2 / Z' = x.2 j * (p * p') ^ 2 / (Z * Z') := by
    field_simp [hZ, hZ'] <;> ring
  rw [heq, hp]
  ring

end ForsytheCG