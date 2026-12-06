module

public import Krylov.MixedExpressions

@[expose] public section

/-! Challenge statements for the signed quartic and signed minimal residual step. -/

namespace KrylovAnalysis.MixedContract

open KrylovAnalysis.Quartic
open Polynomial

noncomputable def aCenter : ℝ := 13569991992795430612331174557944 / 10^30
noncomputable def qCenter : ℝ := 3854467231771937956458402849651 / 10^30
noncomputable def radius : ℝ := 1 / 10^23

/-- Both sets of nodes exist for every point of the full, exact parameter
square. The phase products, the core and external mass signs, the spectral
invariants and the two external mass magnitudes refer to the given quartics. -/
def QuarticArithmetic : Prop :=
  ∀ av qv : ℝ, |av-aCenter| ≤ radius → |qv-qCenter| ≤ radius →
  ∃ u v : Fin 8 → ℝ,
    StrictMono u ∧ StrictMono v ∧ (∀ i, phaseProduct (u i) qv = 1) ∧
    (∀ i, phaseProduct (v i) qv = -1) ∧
    let ins := source av qv u v
    107/100000 < (c 0).eval ins ∧ (c 0).eval ins < 108/100000 ∧
    -124/100 < (c 1).eval ins ∧ (c 1).eval ins < -123/100 ∧
    -1381/100 < tau.eval ins ∧ tau.eval ins < -1380/100 ∧
    -2762/100 < disc.eval ins ∧ disc.eval ins < -2760/100 ∧
    (∀ i : Fin 6, (signedCore i.val p).eval ins < 0 ∧ (signedCore i.val r).eval ins < 0) ∧
    (∀ i : Fin 2, (signedExternal i.val).eval ins < 0)

/-- The transformation to GMRES and its Pythagorean optimality identity. -/
def SignedMinimum : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t μ : ι → ℝ),
    Function.Injective t → (∀ i, t i ≠ 0) → (∑ i, μ i) = 1 →
    ((∀ i, 0 < μ i / t i) ∨ (∀ i, μ i / t i < 0)) →
    let w := fun i => (μ i / t i) / (∑ j, μ j / t j)
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, t i*w i / (∑ j, t j*w j) = μ i) ∧
    ∀ (P : ℝ[X]), P.Monic → P.natDegree < Fintype.card ι →
      (∀ v : ℝ[X], v.natDegree < P.natDegree → (∑ i, μ i * P.eval (t i) * v.eval (t i)) = 0) →
      P.eval 0 ≠ 0 ∧ let p := C ((P.eval 0)⁻¹) * P
      p.eval 0 = 1 ∧ ∀ q : ℝ[X], q.natDegree ≤ P.natDegree → q.eval 0 = 1 →
      (∑ i, w i*(q.eval (t i))^2) =
      (∑ i, w i*(p.eval (t i))^2) + (∑ i, w i*((q-p).eval (t i))^2)

end KrylovAnalysis.MixedContract
