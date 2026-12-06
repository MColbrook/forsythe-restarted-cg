module

public import RestartedCG.PrescribedCanonicalRealFloquetStatement
public import RestartedCG.FiniteMaxComplexificationStatement

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

/-- Apply the contour construction to the actual real variational
solution and keep the maximum-norm bounds on its real matrices. -/
def PrescribedCanonicalFloquetForRealOrbit : Prop :=
  let E := Fin 7 → ℝ
  let Z := Fin 7 → ℂ
  let R := E →L[ℝ] E
  let S := Z →L[ℂ] Z
  ∀ (J : R) (A X Y : ℝ → R) (Q : Fin 7 → S) (T ω : ℝ),
    let Jc := complexifyMaxMatrix 7 J
    3/2 < T → T < 2 → |T*ω-2*Real.pi| ≤ 1/2048 →
    (∑ j, Q j) = 1 →
    (∀ j, Jc*Q j = fourierSpectrumValue ω j • Q j ∧
          Q j*Jc = fourierSpectrumValue ω j • Q j) →
    (∀ i j, Q i*Q j = if i = j then Q i else 0) →
    (∀ j, Module.finrank ℂ (Q j).toLinearMap.range = 1) →
    (∀ j, ‖Q j‖ ≤ supplementDyadic 18100000) →
    ContinuousOn A (Icc 0 T) →
    X 0 = 1 → (∀ t ∈ Icc 0 T, HasDerivAt X (A t*X t) t) →
    (∀ t ∈ Icc 0 T, X t*Y t = 1) →
    (∀ t ∈ Icc 0 T, ‖A t-J‖ ≤ supplementDyadic (-300000000)) →
    (∀ t ∈ Icc 0 T, ‖X t‖+‖Y t‖ < supplementDyadic 18100010) ∧
    (∃ B P : R, PrescribedCanonicalRealFloquetWitness E Z (finiteRealInclusion 7) (finiteRealPart 7)
      (complexifyMaxMatrix 7 (X T)) T B P ∧ exp (T • B) = X T ∧ P*P = P ∧ Commute B P ∧
      ‖B‖ < supplementDyadic 18200000 ∧
      (∀ t ∈ Icc (0 : ℝ) T, ‖exp (t • B)‖ < supplementDyadic 18200010 ∧
        ‖exp ((-t) • B)‖ < supplementDyadic 18200010) ∧
      (∀ t : ℝ, 0 ≤ t → ‖exp (t • B)*P‖ ≤ supplementDyadic 20000000*Real.exp (-(7*t/8))) ∧
      (∀ t : ℝ, 0 ≤ t → ‖exp ((-t) • B)*(1-P)‖ ≤ supplementDyadic 20000000*Real.exp (t/8)))

end ForsytheCG
