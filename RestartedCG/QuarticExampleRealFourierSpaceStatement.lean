module

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section


open scoped ENNReal

namespace ForsytheCG

/-- The Hilbert-space model consists of weighted coefficients. Scaling by
the square root of the weight gives the exact, unnormalized Fourier norm. -/
abbrev PeriodicCoefficientSpace (E : Type) [NormedAddCommGroup E] := lp (fun _ : ℤ ↦ E) 2

noncomputable def periodicDecodedCoefficient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℤ → ℝ) (f : PeriodicCoefficientSpace E) (k : ℤ) : E :=
  (Real.sqrt (w k))⁻¹ • f k

noncomputable def periodicL2Weight : ℤ → ℝ := fun _ ↦ 2 * Real.pi

noncomputable def periodicH1Weight : ℤ → ℝ := fun k ↦ (2 * Real.pi) * (1 + (k : ℝ) ^ 2)

/-- With a positive Fourier weight, the decoded coefficients have exactly
the squared norm of the weighted Hilbert-space element. -/
def PeriodicCoefficientParseval : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℤ → ℝ), (∀ k, 0 < w k) → ∀ f : PeriodicCoefficientSpace E,
      HasSum (fun k ↦ w k * ‖periodicDecodedCoefficient w f k‖ ^ 2) (‖f‖ ^ 2)

instance periodicLpTwoAtLeastOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The closed real subspace determined by the conjugacy relations at
opposite Fourier frequencies. -/
noncomputable def realPeriodicCoefficientSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (conjugate : E →L[ℝ] E) : Submodule ℝ (PeriodicCoefficientSpace E) :=
  ⨅ k : ℤ, (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 (-k) - conjugate.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 k)).ker

/-- The real coefficient subspace has the norm inherited from the complex
coefficient space. -/
noncomputable instance realPeriodicCoefficientSpaceSeminormedAddCommGroup
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : E →L[ℝ] E) :
    SeminormedAddCommGroup ↥(realPeriodicCoefficientSpace κ) :=
  Submodule.seminormedAddCommGroup (realPeriodicCoefficientSpace κ)

noncomputable def realPeriodicFirstMode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (conjugate : E →L[ℝ] E) (a : E →L[ℝ] ℂ) : realPeriodicCoefficientSpace conjugate →L[ℝ] ℂ :=
  (a.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ E) 2 1)).comp (realPeriodicCoefficientSpace conjugate).subtypeL

/-- The phase-normalized coefficient space has the inherited norm. -/
noncomputable instance realPeriodicFirstModeKernelSeminormedAddCommGroup
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : E →L[ℝ] E) (a : E →L[ℝ] ℂ) :
    SeminormedAddCommGroup ↥(realPeriodicFirstMode κ a).ker :=
  Submodule.seminormedAddCommGroup (realPeriodicFirstMode κ a).ker


/-- The gauge is the common kernel of the real and imaginary parts of the
first `a` coefficient. It is closed and has real codimension two when that
coordinate map is onto. -/
def PeriodicFirstModeGauge : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (conjugate : E →L[ℝ] E) (a : E →L[ℝ] ℂ),
    Function.Involutive conjugate → Function.Surjective a →
    let S := realPeriodicCoefficientSpace conjugate
    let F := realPeriodicFirstMode conjugate a
    IsClosed (S : Set (PeriodicCoefficientSpace E)) ∧
    IsClosed (F.ker : Set S) ∧ Function.Surjective F ∧
    Module.finrank ℝ (S ⧸ F.ker) = 2

/-- The real Fourier spaces and the normalized first-mode subspace are
complete when their coefficient space is complete. -/
def PeriodicFirstModeComplete : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (conjugate : E →L[ℝ] E) (a : E →L[ℝ] ℂ),
      CompleteSpace (realPeriodicCoefficientSpace conjugate) ∧
      CompleteSpace (realPeriodicFirstMode conjugate a).ker

end ForsytheCG
