module

public import Krylov.MixedTransverseContract

@[expose] public section

namespace KrylovAnalysis.MixedContract
open Quartic Filter Complex
open scoped Topology

/-- The characteristic equation of the signed quartic as a function of
the fixed physical coordinates and of its complex spectral parameter. -/
noncomputable def charEquation (ins : Nat → ℝ) (z : ℂ) : ℂ :=
  ((z*(z-1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    (show Matrix (Fin 3) (Fin 3) ℂ from fun i j => ((jac i.val j.val).eval ins : ℂ))).det

/-- The signed quartic has an actual analytic branch of roots of its
characteristic equation crossing the imaginary axis at the point where
both phases and both external masses have the required signs. -/
def SpectralCrossing : Prop :=
  ∃ (av qv : ℝ) (a : ℝ → ℝ) (u v : ℝ → Fin 8 → ℝ) (s w : ℝ → ℝ) (ω : ℝ),
    |av-aCenter| ≤ radius ∧ |qv-qCenter| ≤ radius ∧ a qv = av ∧ AnalyticAt ℝ a qv ∧
    let ins := fun q => source (a q) q (u q) (v q)
    (∀ᶠ q in 𝓝 qv, StrictMono (u q) ∧ StrictMono (v q) ∧
      (∀ i, phaseProduct (u q i) q = 1) ∧ (∀ i, phaseProduct (v q i) q = -1) ∧
      force.eval (ins q) = 0 ∧ ∀ i : Fin 2,
        (m i.val 0).eval (ins q)*(c 0).eval (ins q)+(m i.val 1).eval (ins q)*(c 1).eval (ins q)
          = (h i.val).eval (ins q)-a q) ∧
    107/100000 < (c 0).eval (ins qv) ∧ (c 0).eval (ins qv) < 108/100000 ∧
    -124/100 < (c 1).eval (ins qv) ∧ (c 1).eval (ins qv) < -123/100 ∧
    (∀ i : Fin 6, (signedCore i.val p).eval (ins qv) < 0 ∧ (signedCore i.val r).eval (ins qv) < 0) ∧
    (∀ i : Fin 2, (signedExternal i.val).eval (ins qv) < 0) ∧
    0 < ω ∧ s 0 = 0 ∧ w 0 = ω ∧ AnalyticAt ℝ s 0 ∧ AnalyticAt ℝ w 0 ∧ 0 < deriv s 0 ∧
    (∀ᶠ r in 𝓝 0, charEquation (ins (qv+r)) ((s r:ℂ)+w r*I) = 0) ∧
    ∀ z : ℂ, charEquation (ins qv) z =
      (z+1)*(z-2)*(z-ω*I)*(z+ω*I)*(z-(1+ω*I))*(z-(1-ω*I))

end KrylovAnalysis.MixedContract
