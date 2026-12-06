module

public import ProofProject.GeneralCoefficientStep

@[expose] public section


open scoped BigOperators Topology
open Filter Polynomial ProofProject

namespace RestartedCG

/-- The monic degree-s polynomial determined by its s lower coefficients. -/
noncomputable def orbitMonicPolynomial (s : ℕ) (a : Fin s → ℝ) : ℝ[X] :=
  X ^ s + ∑ j : Fin s, C (a j) * X ^ (j : ℕ)

/-- Variance and monotonicity of the squared-weight recurrence at arbitrary degree, from its first
two mass moments. -/
def SpectralVarianceStep.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x w w' : ι → ℝ)
    (a a' : Fin s → ℝ) (H H' : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → 0 < H → 0 < H' →
    H = (∑ i, w i * generalMonicEval s a (x i) ^ 2) →
    H' = (∑ i, w' i * generalMonicEval s a' (x i) ^ 2) →
    (∀ i, w' i = w i * generalMonicEval s a (x i) ^ 2 / H) →
    (∀ j : Fin s, ∑ i, w i * generalMonicEval s a (x i) * x i ^ (j : ℕ) = 0) →
    (∑ i, w i * (generalMonicEval s a (x i) * generalMonicEval s a' (x i) - H') ^ 2) =
      H' * (H' - H) ∧ H ≤ H'

/-- The Euclidean coefficient norm, with zero coefficients included up to d. -/
noncomputable def euclideanCoefficientNorm (d : ℕ) (F : ℝ[X]) : ℝ :=
  √(∑ j ∈ Finset.range (d + 1), (F.coeff j) ^ 2)

/-- Coefficient estimates for a finite spectral orbit with bounds on the energy, inverse moment
Gram matrix, polynomial coefficients and nodal moments. -/
def CoefficientLimitsFromMomentBounds.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ)
    (a : ℕ → Fin s → ℝ) (H : ℕ → ℝ) (B G : ℝ),
    (∀ k i, 0 ≤ w k i) → (∀ k, (∑ i, w k i) = 1) →
    (∀ k, 0 < H k) → BddAbove (Set.range H) → 1 ≤ B → 0 < G →
    (∀ k, H k = ∑ i, w k i * generalMonicEval s (a k) (x i) ^ 2) →
    (∀ k i, w (k + 1) i = w k i * generalMonicEval s (a k) (x i) ^ 2 / H k) →
    (∀ k (j : Fin s), (∑ i, w k i * generalMonicEval s (a k) (x i) *
        x i ^ (j : ℕ)) = 0) →
    (∀ k i (j : Fin s), |generalMonicEval s (a k) (x i) * x i ^ (j : ℕ)| ≤ B) →
    (∀ k (j : Fin s), |a k j| ≤ B) →
    (∀ k, (finiteMomentGram s x (w k))⁻¹ * finiteMomentGram s x (w k) = 1 ∧
      matrixAbsSum (finiteMomentGram s x (w k))⁻¹ ≤ G) →
    let P := fun k ↦ orbitMonicPolynomial s (a k)
    let q := fun k ↦ P k * P (k + 1)
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ Monotone H ∧ Tendsto H atTop (𝓝 h) ∧
      ∃ Pe Po : ℝ[X], Pe.Monic ∧ Po.Monic ∧ Pe.natDegree = s ∧ Po.natDegree = s ∧
        (∀ j, Tendsto (fun n ↦ (P (2 * n)).coeff j) atTop (𝓝 (Pe.coeff j))) ∧
        (∀ j, Tendsto (fun n ↦ (P (2 * n + 1)).coeff j) atTop (𝓝 (Po.coeff j))) ∧
        (∀ k j, |(P (k + 2) - P k).coeff j| +
          |(q (k + 1) - q k).coeff j| ≤ C * (H (k + 1) - H k)) ∧
        (∀ k j, |(q k - Pe * Po).coeff j| ≤ C * (h - H k)) ∧
        ∃ D : ℝ, 0 < D ∧
          (∀ k, euclideanCoefficientNorm (2 * s) (P (k + 2) - P k) +
            euclideanCoefficientNorm (2 * s) (q (k + 1) - q k) ≤ D * (H (k + 1) - H k)) ∧
          (∀ k, euclideanCoefficientNorm (2 * s) (q k - Pe * Po) ≤ D * (h - H k))

/-- A positive lower bound on the minimum squared norm of monic degree-s polynomials gives a
uniform Gram bound throughout the orbit closure. -/
def UniformGramFromPositiveMinimum.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ) (E : ℝ),
    Function.Injective x → 0 < E →
    (∀ k i, 0 ≤ w k i) → (∀ k, (∑ i, w k i) = 1) →
    (∀ k (F : ℝ[X]), F.Monic → F.natDegree = s →
      E ≤ ∑ i, w k i * (F.eval (x i)) ^ 2) →
    (∀ W ∈ closure (Set.range w), ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < W (e j)) ∧
    ∃ G : ℝ, 0 < G ∧ ∀ W ∈ closure (Set.range w),
      (finiteMomentGram s x W)⁻¹ * finiteMomentGram s x W = 1 ∧
        matrixAbsSum (finiteMomentGram s x W)⁻¹ ≤ G

/-- Every positive weight in a subsequential limit belongs to the +
level of the limiting product. This uses the degree-independent variance
identity and convergence of the products at the fixed nodes. -/
def PositiveWeightLimitLevel.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (w : ℕ → ι → ℝ) (H : ℕ → ℝ)
    (q : ℕ → ι → ℝ) (h : ℝ) (Q L : ι → ℝ) (φ : ℕ → ℕ),
    (∀ k i, 0 ≤ w k i) → Tendsto φ atTop atTop →
    Tendsto (w ∘ φ) atTop (𝓝 L) → Tendsto H atTop (𝓝 h) →
    (∀ i, Tendsto (fun k ↦ q k i) atTop (𝓝 (Q i))) →
    (∀ k, (∑ i, w k i * (q k i - H (k + 1)) ^ 2) =
      H (k + 1) * (H (k + 1) - H k)) →
    ∀ i, 0 < L i → Q i = h

/-- The moment and Gram bounds introduced in the coefficient theorem follow
from the recurrence and a positive initial squared norm. This also supplies
the positive-support claim on the full probability-orbit closure. -/
def SpectralOrbitMomentBounds.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ)
    (a : ℕ → Fin s → ℝ) (H : ℕ → ℝ),
    Function.Injective x → (∀ k i, 0 ≤ w k i) → (∀ k, (∑ i, w k i) = 1) →
    (∀ k, 0 < H k) →
    (∀ k, H k = ∑ i, w k i * generalMonicEval s (a k) (x i) ^ 2) →
    (∀ k i, w (k + 1) i = w k i * generalMonicEval s (a k) (x i) ^ 2 / H k) →
    (∀ k (j : Fin s), (∑ i, w k i * generalMonicEval s (a k) (x i) * x i ^ (j : ℕ)) = 0) →
    BddAbove (Set.range H) ∧
    (∀ W ∈ closure (Set.range w), ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < W (e j)) ∧
    ∃ B G : ℝ, 1 ≤ B ∧ 0 < G ∧
      (∀ k i (j : Fin s), |generalMonicEval s (a k) (x i) * x i ^ (j : ℕ)| ≤ B) ∧
      (∀ k (j : Fin s), |a k j| ≤ B) ∧
      (∀ k, (finiteMomentGram s x (w k))⁻¹ * finiteMomentGram s x (w k) = 1 ∧
        matrixAbsSum (finiteMomentGram s x (w k))⁻¹ ≤ G)

/-- For the normalised spectral-mass orbit, the recurrence gives the coefficient and Gram bounds
and determines the support of every subsequential limiting measure. -/
def FiniteSpectralOrbitCoefficientLimits.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ)
    (a : ℕ → Fin s → ℝ) (H : ℕ → ℝ),
    Function.Injective x → (∀ k i, 0 ≤ w k i) → (∀ k, (∑ i, w k i) = 1) →
    (∀ k, 0 < H k) →
    (∀ k, H k = ∑ i, w k i * generalMonicEval s (a k) (x i) ^ 2) →
    (∀ k i, w (k + 1) i = w k i * generalMonicEval s (a k) (x i) ^ 2 / H k) →
    (∀ k (j : Fin s), (∑ i, w k i * generalMonicEval s (a k) (x i) * x i ^ (j : ℕ)) = 0) →
    (∀ W ∈ closure (Set.range w), ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < W (e j)) ∧
    let P := fun k ↦ orbitMonicPolynomial s (a k)
    let q := fun k ↦ P k * P (k + 1)
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧ Monotone H ∧ Tendsto H atTop (𝓝 h) ∧
      ∃ Pe Po : ℝ[X], Pe.Monic ∧ Po.Monic ∧ Pe.natDegree = s ∧ Po.natDegree = s ∧
        (∀ j, Tendsto (fun n ↦ (P (2 * n)).coeff j) atTop (𝓝 (Pe.coeff j))) ∧
        (∀ j, Tendsto (fun n ↦ (P (2 * n + 1)).coeff j) atTop (𝓝 (Po.coeff j))) ∧
        (∀ k j, |(P (k + 2) - P k).coeff j| +
          |(q (k + 1) - q k).coeff j| ≤ C * (H (k + 1) - H k)) ∧
        (∀ k j, |(q k - Pe * Po).coeff j| ≤ C * (h - H k)) ∧
        (∃ D : ℝ, 0 < D ∧
          (∀ k, euclideanCoefficientNorm (2 * s) (P (k + 2) - P k) +
            euclideanCoefficientNorm (2 * s) (q (k + 1) - q k) ≤ D * (H (k + 1) - H k)) ∧
          (∀ k, euclideanCoefficientNorm (2 * s) (q k - Pe * Po) ≤ D * (h - H k))) ∧
        (∀ j, Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 ((Pe * Po).coeff j))) ∧
        (∀ (L : ι → ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
          Tendsto (w ∘ φ) atTop (𝓝 L) → ∀ i, 0 < L i → (Pe * Po).eval (x i) = h)

end RestartedCG
