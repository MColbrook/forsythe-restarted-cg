module

public import RestartedCG.GenericWeightedReturnStatement
public import RestartedCG.GenericExternalFactorProductStatement
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

abbrev RawCoreChart (s : ℕ) := (ℝ × ℝ) × (Fin s → ℝ)
abbrev RawRestartInput (s : ℕ) := RawCoreChart s × (Fin 2 → ℝ)

/-- The state supplied to the unscaled return. The middle block is the
change in the full factor vector, including its normal entry. -/
noncomputable def rawWeightedInput (s : ℕ) (x : GenericWeightedPoint s) : RawRestartInput s :=
  (((x.1.1,x.1.2.1),x.2 • x.1.2.2.1),x.2^2 • x.1.2.2.2)

/-- The physical return along the pure normal axis. -/
noncomputable def weightedPureNormal (s : ℕ) (iU : Fin s)
    (F : RawRestartInput s → GenericWeightedState s) (q a : ℝ) (t : ℝ) (j : Fin s) : ℝ :=
  (F (((q,a),fun k ↦ if k = iU then t else 0),0)).2.1 j

/-- The external insertion axis used to define the first columns. -/
noncomputable def weightedExternalAxis (s : ℕ)
    (F : RawRestartInput s → GenericWeightedState s) (q a : ℝ) (g : Fin 2) (t : ℝ) (j : Fin s) : ℝ :=
  (F (((q,a),0),fun k ↦ if k = g then t else 0)).2.1 j

/-- The half second pure-normal derivatives are β in the normal entry
and v in the remaining factor entries. -/
noncomputable def weightedPureCoefficient (s : ℕ) (iU : Fin s)
    (F : RawRestartInput s → GenericWeightedState s) (q a : ℝ) (j : Fin s) : ℝ :=
  deriv (deriv (fun t ↦ weightedPureNormal s iU F q a t j)) 0 / 2

/-- The coefficient of the logarithmic multiplier in the normal direction. -/
noncomputable def weightedLogNormal (Δ : ℝ[X]) (c a h : ℝ) : ℝ :=
  (-2/c) * (corePolynomialDividedDifference Δ a).eval h

/-- The logarithmic multiplier coefficients for the other factor directions. -/
noncomputable def weightedLogTangential (s : ℕ) (hs : 4 ≤ s) (Δ : ℝ[X])
    (c h : ℝ) (B : Fin s → ℝ) : ℝ :=
  (-2/c) * (Δ.eval h *
    (twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ B ⟨j.val+2,by omega⟩)).eval h +
    2 * B ⟨1,by omega⟩)

/-- The nontrivial part of the leading field. The normalization terms u, B and 2e are added by the
rescaling. -/
noncomputable def sourceWeightedRestartField (s : ℕ) (hs : 4 ≤ s)
    (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)
    (y : ℝ × GenericWeightedState s) : GenericWeightedState s :=
  let q := y.1
  let a := y.2.1
  let B := y.2.2.1
  let u := B ⟨0,by omega⟩
  let e := y.2.2.2
  let col (g : Fin 2) (j : Fin s) :=
    if j.val = 0 then externalFactorSlope (P (q,a)) (Q (q,a)) (η q g) a
    else deriv (fun r ↦ weightedExternalAxis s F q a g r j) 0
  ((2*(Δ q).eval a/c q)*u,
    (fun j ↦ weightedPureCoefficient s ⟨0,by omega⟩ F q a j*u^2 + ∑ g, e g*col g j),
    (fun h ↦ e h*(weightedLogNormal (Δ q) (c q) a (η q h)*u +
      weightedLogTangential s hs (Δ q) (c q) (η q h) B)))

/-- Local analytic return identities and the closed first jets in factor coordinates. -/
def SourceWeightedLocalData (s : ℕ) (hs : 4 ≤ s)
    (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)
    (M : RawRestartInput s → Fin 2 → ℝ) (y₀ : ℝ × GenericWeightedState s) : Prop :=
  let iU : Fin s := ⟨0,by omega⟩
  let p₀ : RawCoreChart s := ((y₀.1,y₀.2.1),0)
  ∃ RA : RawCoreChart s → ℝ, ∃ RB : RawCoreChart s → Fin s → ℝ,
    AnalyticAt ℝ F (p₀,0) ∧ AnalyticAt ℝ M (p₀,0) ∧
    AnalyticAt ℝ RA p₀ ∧ AnalyticAt ℝ RB p₀ ∧
    (∀ᶠ x in 𝓝 p₀, (F (x,0)).1 = x.1.2 + x.2 iU * RA x ∧
      (F (x,0)).2.1 = x.2 + (x.2 iU)^2 • RB x) ∧
    (∀ᶠ x in 𝓝 (p₀,(0 : Fin 2 → ℝ)), ∀ h, (F x).2.2 h = x.2 h*M x h) ∧
    (∀ᶠ y in 𝓝 y₀,
      let q := y.1
      let a := y.2.1
      let B := y.2.2.1
      let p : RawCoreChart s := ((q,a),0)
      RA p = 2*(Δ q).eval a/c q ∧
      (∀ g, HasDerivAt (fun t ↦ weightedExternalAxis s F q a g t iU)
        (externalFactorSlope (P (q,a)) (Q (q,a)) (η q g) a) 0) ∧
      (∀ h, M (p,0) h = 1 ∧ HasDerivAt
        (fun t : ℝ ↦ M ((((q,a),t • B),0)) h)
        (weightedLogNormal (Δ q) (c q) a (η q h)*B iU +
          weightedLogTangential s hs (Δ q) (c q) (η q h) B) 0))

/-- Uniform C¹ expansion of the return on compact subsets of the regular coordinate domain, with
the Taylor coefficients of the unscaled map. -/
def SourceWeightedExpansion : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s)
    (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)
    (M : RawRestartInput s → Fin 2 → ℝ) (K : Set (ℝ × GenericWeightedState s)),
    let iU : Fin s := ⟨0,by omega⟩
    let g := sourceWeightedRestartField s hs Δ η c P Q F
    let raw := F ∘ rawWeightedInput s
    IsCompact K →
    (∀ y₀ ∈ K, SourceWeightedLocalData s hs Δ η c P Q F M y₀) →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ K,
        AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
        ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
        ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2

end RestartedCG
