module

public import ProofProject.Spectral
public import RestartedCG.CoefficientLimitsStatement

@[expose] public section


open scoped BigOperators Topology
open Filter
open Polynomial ProofProject

namespace RestartedCG

noncomputable section

/-- Signed spectral coordinates determine a mass on each fibre of the node
map by summing their squares. -/
def spectralFibreMass {ι J : Type*} [Fintype ι] [DecidableEq J]
    (node : ι → J) (η : ι → ℝ) (j : J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ node i = j), (η i) ^ 2

/-- Masses, weighted moments, energy, and updates after grouping the
signed components that share one spectral node. -/
def DistinctSpectralAggregation.{u,v} : Prop :=
  ∀ {ι : Type u} {J : Type v} [Fintype ι] [Fintype J] [DecidableEq J]
    (node : ι → J) (η η' : ι → ℝ) (p : J → ℝ) (H : ℝ),
    0 < H → (∀ i, η' i ^ 2 = η i ^ 2 * p (node i) ^ 2 / H) →
    let w := spectralFibreMass node η
    let w' := spectralFibreMass node η'
    (∀ j, 0 ≤ w j ∧ 0 ≤ w' j) ∧
    (∀ j, 0 < w j ↔ ∃ i, node i = j ∧ η i ≠ 0) ∧
    (∀ f : J → ℝ, (∑ j, w j * f j) = ∑ i, η i ^ 2 * f (node i)) ∧
    (∑ j, w j) = (∑ i, η i ^ 2) ∧
    (∑ j, w' j) = (∑ i, η' i ^ 2) ∧
    (∑ j, w j * p j ^ 2) = (∑ i, η i ^ 2 * p (node i) ^ 2) ∧
    (∀ j, w' j = w j * p j ^ 2 / H) ∧
    (∀ j, 0 < w' j ↔ 0 < w j ∧ p j ≠ 0)


/-- The full finite set of distinct eigenvalues. A node can have zero
residual mass even though it belongs to this set. -/
def distinctEigenvalueNodes {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian) : Finset ℝ :=
  Finset.univ.image hA.eigenvalues

/-- Send an eigenbasis coordinate to its distinct eigenvalue. -/
def distinctEigenvalueIndex {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian) (i : Fin n) :
    ↥(distinctEigenvalueNodes hA) :=
  ⟨hA.eigenvalues i, Finset.mem_image_of_mem hA.eigenvalues (Finset.mem_univ i)⟩

/-- Normalised spectral residual weights on the distinct eigenvalues. -/
def distinctResidualWeight {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (b x : RealVector n) : ↥(distinctEigenvalueNodes hA) → ℝ :=
  spectralFibreMass (distinctEigenvalueIndex hA)
    (spectralCoords hA (normalizedResidual A b x))

/-- An exact SPD Krylov block with two nonzero residuals induces the
spectral recurrence on the distinct nodes. The polynomial is still
normalised at zero. -/
def SPDDistinctSpectralBlock : Prop :=
  ∀ {n s : ℕ} (A : RealMatrix n) (hA : A.PosDef) (b x y : RealVector n),
    residual A b x ≠ 0 → residual A b y ≠ 0 →
    IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A (residual A b x) x) y →
    let w := distinctResidualWeight hA.isHermitian b x
    let w' := distinctResidualWeight hA.isHermitian b y
    (∀ μ : ↥(distinctEigenvalueNodes hA.isHermitian), 0 < (μ : ℝ)) ∧
    (∀ μ, 0 ≤ w μ ∧ 0 ≤ w' μ) ∧ (∑ μ, w μ) = 1 ∧ (∑ μ, w' μ) = 1 ∧
    ∃ R : ℝ[X], R.eval 0 = 1 ∧ R.natDegree ≤ s ∧
      (∀ j : Fin s, (∑ μ, w μ * R.eval (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0) ∧
      let H := ∑ μ, w μ * R.eval (μ : ℝ) ^ 2
      0 < H ∧ (∀ μ, w' μ = w μ * R.eval (μ : ℝ) ^ 2 / H) ∧
        (∀ μ, 0 < w' μ ↔ 0 < w μ ∧ R.eval (μ : ℝ) ≠ 0) ∧
        (∀ i : Fin n,
          spectralCoords hA.isHermitian (normalizedResidual A b y) i =
            (R.eval (hA.isHermitian.eigenvalues i) / √H) *
              spectralCoords hA.isHermitian (normalizedResidual A b x) i)



/-- A nonzero residual multiplier orthogonal to the lower monomials has
full degree. Scaling it to be monic preserves the update of the weights. -/
def MonicSpectralNormalization.{u} : Prop :=
  ∀ {J : Type u} [Fintype J] (s : ℕ) (x w w' : J → ℝ) (R : ℝ[X]),
    R.natDegree ≤ s →
    (∀ j : Fin s, (∑ i, w i * R.eval (x i) * (x i) ^ (j : ℕ)) = 0) →
    let H := ∑ i, w i * R.eval (x i) ^ 2
    0 < H → (∀ i, w' i = w i * R.eval (x i) ^ 2 / H) →
    R.natDegree = s ∧
    ∃ a : Fin s → ℝ, ∃ κ : ℝ, κ ≠ 0 ∧
      (∀ t, generalMonicEval s a t = κ * R.eval t) ∧
      (∀ j : Fin s, (∑ i, w i * generalMonicEval s a (x i) * (x i) ^ (j : ℕ)) = 0) ∧
      let K := ∑ i, w i * generalMonicEval s a (x i) ^ 2
      K = κ ^ 2 * H ∧ 0 < K ∧
      (∀ i, w' i = w i * generalMonicEval s a (x i) ^ 2 / K)


/-- An infinite orbit of exact SPD Krylov minimizers with nonzero residuals
satisfies the distinct-node monic moment and mass recurrences. -/
def SPDMonicSpectralOrbit : Prop :=
  ∀ {n s : ℕ} (A : RealMatrix n) (hA : A.PosDef) (b : RealVector n)
    (x : ℕ → RealVector n), (∀ k, residual A b (x k) ≠ 0) →
    (∀ k, IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A (residual A b (x k)) (x k)) (x (k + 1))) →
    let J := ↥(distinctEigenvalueNodes hA.isHermitian)
    let w := fun k ↦ distinctResidualWeight hA.isHermitian b (x k)
    (∀ μ : J, 0 < (μ : ℝ)) ∧ (∀ k μ, 0 ≤ w k μ) ∧ (∀ k, (∑ μ, w k μ) = 1) ∧
    ∃ a : ℕ → Fin s → ℝ, ∃ H : ℕ → ℝ,
      (∀ k, 0 < H k) ∧ (∀ k, H k = ∑ μ, w k μ * generalMonicEval s (a k) (μ : ℝ) ^ 2) ∧
      (∀ k μ, w (k + 1) μ = w k μ * generalMonicEval s (a k) (μ : ℝ) ^ 2 / H k) ∧
      (∀ k (j : Fin s), (∑ μ, w k μ * generalMonicEval s (a k) (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0) ∧
      (∀ k μ, 0 < w (k + 1) μ ↔ 0 < w k μ ∧ generalMonicEval s (a k) (μ : ℝ) ≠ 0)



/-- Coefficient and energy limits for nonterminating exact SPD restarts,
with all spectral weights taken on the distinct eigenvalues of the matrix. -/
def SPDSpectralCoefficientLimits : Prop :=
  ∀ {n s : ℕ} (A : RealMatrix n) (hA : A.PosDef) (b : RealVector n)
    (x : ℕ → RealVector n), (∀ k, residual A b (x k) ≠ 0) →
    (∀ k, IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A (residual A b (x k)) (x k)) (x (k + 1))) →
    let J := ↥(distinctEigenvalueNodes hA.isHermitian)
    let w := fun k ↦ distinctResidualWeight hA.isHermitian b (x k)
    (∀ W ∈ closure (Set.range w), ∃ e : Fin (s + 1) ↪ J, ∀ j, 0 < W (e j)) ∧
    ∃ a : ℕ → Fin s → ℝ, ∃ H : ℕ → ℝ,
    let P := fun k ↦ orbitMonicPolynomial s (a k)
    let q := fun k ↦ P k * P (k + 1)
    (∀ k, H k = ∑ μ, w k μ * generalMonicEval s (a k) (μ : ℝ) ^ 2) ∧
    (∀ k (j : Fin s), (∑ μ, w k μ * generalMonicEval s (a k) (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0) ∧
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
        (∀ (L : J → ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
          Tendsto (w ∘ φ) atTop (𝓝 L) → ∀ i, 0 < L i → (Pe * Po).eval (i : ℝ) = h)


/-- The constant coefficient of a monic polynomial orthogonal on positive
nodes has sign `(-1)^s` when its squared norm is positive. -/
def PositiveNodeMonicSign.{u} : Prop :=
  ∀ {J : Type u} [Fintype J] (s : ℕ) (x w : J → ℝ) (P : ℝ[X]),
    P.Monic → P.natDegree = s → (∀ i, 0 < x i) → (∀ i, 0 ≤ w i) →
    (∀ j : Fin s, (∑ i, w i * P.eval (x i) * (x i) ^ (j : ℕ)) = 0) →
    0 < (∑ i, w i * P.eval (x i) ^ 2) →
    0 < (-1 : ℝ) ^ s * P.eval 0


end

end RestartedCG
