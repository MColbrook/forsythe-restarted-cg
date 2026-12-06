module

public import ProofProject.Definitions
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject
open scoped BigOperators

/-- The exact rational endpoints in (S.3.3a), before the translation by five. -/
noncomputable def prescribedMinusLower : Fin 8 → ℝ :=
  ![-3812224 / 1000000, -2329779 / 1000000, -1859053 / 1000000, -339465 / 1000000,
    671419 / 1000000, 1507016 / 1000000, 2190298 / 1000000, 4323453 / 1000000]
noncomputable def prescribedMinusUpper : Fin 8 → ℝ :=
  ![-3812222 / 1000000, -2329767 / 1000000, -1852044 / 1000000, -339456 / 1000000,
    671428 / 1000000, 1507022 / 1000000, 2190302 / 1000000, 4323455 / 1000000]
noncomputable def prescribedPlusLower : Fin 8 → ℝ :=
  ![-3812171 / 1000000, -2331069 / 1000000, -1856952 / 1000000, -342178 / 1000000,
    675358 / 1000000, 1503932 / 1000000, 2191315 / 1000000, 4323434 / 1000000]
noncomputable def prescribedPlusUpper : Fin 8 → ℝ :=
  ![-3812168 / 1000000, -2331056 / 1000000, -1849955 / 1000000, -342169 / 1000000,
    675367 / 1000000, 1503938 / 1000000, 2191319 / 1000000, 4323437 / 1000000]

noncomputable def prescribedMinusBox (i : Fin 8) : Set ℝ :=
  Set.Icc (prescribedMinusLower i) (prescribedMinusUpper i)

noncomputable def prescribedPlusBox (i : Fin 8) : Set ℝ :=
  Set.Icc (prescribedPlusLower i) (prescribedPlusUpper i)

/-- Each interval isolates one root at every parameter of the Hopf branch. -/
def PrescribedSpectralRootBoxes : Prop :=
  ∀ q ∈ restartFourQInterval,
    (∀ i, ∃! x, x ∈ prescribedMinusBox i ∧ (restartFourFminus q).eval x = 0) ∧
    (∀ i, ∃! x, x ∈ prescribedPlusBox i ∧ (restartFourFplus q).eval x = 0)

/-- The six core indices followed by the two external indices from (S.9.1). -/
def prescribedSelectedIndex : Fin 8 → Fin 8 :=
  ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
    ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩]

noncomputable def prescribedSelectedLower (i : Fin 8) : ℝ :=
  if i.val < 6 then prescribedMinusLower (prescribedSelectedIndex i)
  else prescribedPlusLower (prescribedSelectedIndex i)

noncomputable def prescribedSelectedUpper (i : Fin 8) : ℝ :=
  if i.val < 6 then prescribedMinusUpper (prescribedSelectedIndex i)
  else prescribedPlusUpper (prescribedSelectedIndex i)

noncomputable def prescribedSelectedBox (i : Fin 8) : Set ℝ :=
  Set.Icc (prescribedSelectedLower i) (prescribedSelectedUpper i)

noncomputable def prescribedSelectedPolynomial (q : ℝ) (i : Fin 8) : ℝ[X] :=
  if i.val < 6 then restartFourFminus q else restartFourFplus q

/-- The uniquely selected translated spectrum in the order of (S.9.1). -/
def PrescribedSPDDiagonal : Prop :=
  ∀ q ∈ restartFourQInterval,
    ∃! spectrum : Fin 8 → ℝ,
      (∀ i, spectrum i - 5 ∈ prescribedSelectedBox i ∧
        (prescribedSelectedPolynomial q i).eval (spectrum i - 5) = 0) ∧
      Function.Injective spectrum ∧ (∀ i, spectrum i ∈ Set.Ioo 1 10) ∧ (Matrix.diagonal spectrum).PosDef

/-- The radius of the first contraction is small enough to preserve the prescribed parameter
interval for the certified algebraic Hopf parameter. -/
def PrescribedParameterWindow : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ μ, |μ| ≤ prescribedHopfRadius → d.qStar + μ ∈ restartFourQInterval

/-- The unique positive initial residual reconstructed from the initial
weights in (S.9.4), including its squared norm. -/
def PrescribedPositiveResidual : Prop :=
  ∀ w : Fin 8 → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    ∃! b : Fin 8 → ℝ, (∀ i, 0 < b i ∧ (b i) ^ 2 = w i) ∧ ∑ i, (b i) ^ 2 = 1

end ForsytheCG