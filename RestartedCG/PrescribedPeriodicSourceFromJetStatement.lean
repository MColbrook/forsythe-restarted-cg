module

public import RestartedCG.PrescribedLiteralOperatorBundleStatement
public import RestartedCG.PrescribedExactPeriodicProfilesStatement
public import RestartedCG.PrescribedHopfNewtonForFieldStatement
public import RestartedCG.QuarticExamplePeriodWindowStatement

@[expose] public section


open ProofProject MeasureTheory
open scoped ContDiff

namespace ForsytheCG

/-- Hypotheses for the periodic Newton construction in the actual weight coordinates. -/
def PrescribedPeriodicSourceFromJetInput
    (conclusion : (C : PrescribedComplexVectorCoordinates 7) → PrescribedVectorFourier 7 →
      PrescribedAugmentedFourierData (PeriodicComplexVector 7) →
      (PeriodicComplexVector 7 →L[ℝ] ℂ) →
      (ℝ → PeriodicRealVector 7 → PeriodicRealVector 7) →
      (ℝ → PeriodicRealVector 7) → Prop) : Prop :=
  let Z := PeriodicRealVector 7
  let E := PeriodicComplexVector 7
  ∀ (C : PrescribedComplexVectorCoordinates 7) (F : PrescribedVectorFourier 7)
    (c : PrescribedAugmentedFourierData E) (a : E →L[ℝ] ℂ)
    (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (J : ℝ → Z →L[ℝ] Z) (J' : Z →L[ℝ] Z),
    let X := (realPeriodicFirstMode C.conj a).ker
    let q₀ := c.d.qStar
    let omega := c.d.omegaStar
    let r := supplementDyadic (-350000000)
    let w := supplementDyadic 30002
    let D := supplementDyadic 3000010
    let ε := prescribedAmplitude
    let field := fun p : ℝ × Z ↦ G p.1 p.2
    (∀ u, c.conjugate u = C.conj u) → (∀ u, c.a u = a u) →
    (∀ u, a u = u.ofLp 0) →
    (∀ u, c.conjugate (c.Jprime u) = c.Jprime (c.conjugate u)) →
    (∀ v, C.ofReal (J 0 v) = c.J (C.ofReal v)) →
    (∀ v, C.ofReal (J' v) = c.Jprime (C.ofReal v)) →
    (∀ μ, fderiv ℝ (prescribedTranslatedField G z q₀ μ) 0 = J μ) →
    HasDerivAt J J' 0 → ‖c.v‖ ≤ supplementDyadic 30000 →
    ‖c.Jprime‖ ≤ D*(1+supplementDyadic 21200000) →
    (∀ μ, |μ| ≤ r → let q := q₀+μ
      G q (z q) = 0 ∧
      HasDerivAt z (z₁ q) q ∧ ‖z₁ q‖ ≤ supplementDyadic 21200000 ∧
      HasDerivAt z₁ (z₂ q) q ∧ ‖z₂ q‖ ≤ supplementDyadic 64000000) →
    (∀ μ, |μ| ≤ r → ∀ v : Z, ‖v‖ ≤ r*w → let q := q₀+μ
      ContDiffAt ℝ 3 field (q,z q+v) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k field (q,z q+v)‖ ≤ D) →
    conclusion C F c a G z

/-- The fixed point, its classical periodic orbit, and its nonzero first harmonic. -/
def PrescribedPeriodicSourceOrbit
    (C : PrescribedComplexVectorCoordinates 7)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector 7))
    (a : PeriodicComplexVector 7 →L[ℝ] ℂ)
    (G : ℝ → PeriodicRealVector 7 → PeriodicRealVector 7)
    (z : ℝ → PeriodicRealVector 7)
    (profiles : PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker
      (PeriodicRealVector 7))
    (u : (realPeriodicFirstMode C.conj a).ker × ℝ × ℝ) : Prop :=
  let q₀ := c.d.qStar
  let omega := c.d.omegaStar
  let ε := prescribedAmplitude
  let H := prescribedHopfOperator G z q₀ omega profiles
  let q := q₀+u.2.1
  let Ω := omega+u.2.2
  let T := 2*Real.pi/Ω
  let Γ := fun θ ↦ z q+ε • (profiles.mode θ+profiles.perturbation u.1 θ)
  let γ := fun t : ℝ ↦ Γ ((Ω*t : ℝ) : PrescribedPeriodCircle)
  ‖u‖ ≤ prescribedHopfRadius ∧ H u ε = 0 ∧
  (∀ v, ‖v‖ ≤ prescribedHopfRadius → H v ε = 0 → v = u) ∧
  q ∈ restartFourQInterval ∧ 0 < Ω ∧ 3/2 < T ∧ T < 2 ∧
  (∀ θ, ‖Γ θ-z q‖ ≤ supplementDyadic (-499969998)) ∧
  Continuous γ ∧ Function.Periodic γ T ∧
  (∀ t, HasDerivAt γ (G q (γ t)) t) ∧
  fourierCoeff (fun θ ↦ ((Γ θ).ofLp 0 : ℂ)) 1 = (ε : ℂ) ∧
  (2*Real.pi)⁻¹*(∫ θ in (0 : ℝ)..(2*Real.pi), (γ (T*θ/(2*Real.pi))).ofLp 0*Real.cos θ) = ε

/-- At the prescribed amplitude the actual rescaled field has the
unique normalized periodic solution selected by the Newton contraction. -/
def PrescribedPeriodicSourceFromJet : Prop :=
  PrescribedPeriodicSourceFromJetInput fun C _ c a G z ↦
    ∃ profiles u, PrescribedPeriodicSourceOrbit C c a G z profiles u

/-- The same periodic orbit with the exact harmonic mode and its Sobolev profile. -/
def PrescribedPeriodicSourceFromJetWithProfiles : Prop :=
  PrescribedPeriodicSourceFromJetInput fun C F c a G z ↦
    ∃ profiles u, PrescribedPeriodicSourceOrbit C c a G z profiles u ∧
      PrescribedExactPeriodicProfiles 7 C F c a profiles

end ForsytheCG
