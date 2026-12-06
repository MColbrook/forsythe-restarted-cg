module

public import RestartedCG.HopfReductionStatement
public import ProofProject.Definitions

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Matrix

/-- The six-dimensional linearisation of the quartic example. Its four blocks are determined by
A′c, A diag(c), T′c and T diag(c). -/
noncomputable def quarticReducedLinearization (d : RestartFourAlgebraicData) (q : ℝ) :
    Matrix ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2))
      ((Fin 1 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 2)) ℝ :=
  let a := d.alpha q
  let p : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ restartFourPLinear d q
  let b : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ d.amplitude q j * restartFourNormalCoeff d q a j
  let g : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ restartFourGLinear d q i
  let ell : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ restartFourEll d q a i
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ d.amplitude q j * restartFourTangentRate d q a i j
  secondOrderLinearization (hopfForceDerivative (restartFourKappa d q a) p b g ell S)

/-- The reduced characteristic polynomial on the whole certified q interval. -/
def quarticReducedCharpolyStatement : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q : ℝ), IsRestartFourAlgebraicHopfCertificate d →
    q ∈ restartFourQInterval →
    (quarticReducedLinearization d q).charpoly =
      let θ : ℝ[X] := X * (X - 1)
      (X + 1) * (X - C 2) *
        (θ ^ 2 - C (restartFourThetaTrace d q) * θ + C (restartFourThetaConstant d q))

/-- At the certified Hopf point the degree-six characteristic polynomial has two real linear
factors and two quadratic factors. Bounds on the frequency and crossing speed follow from the
quartic certificate. -/
def quarticReducedAtHopfStatement : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    (quarticReducedLinearization d d.qStar).charpoly =
      (X + 1) * (X - C 2) * ((X ^ 2 + C (d.omegaStar ^ 2)) *
        ((X - 1) ^ 2 + C (d.omegaStar ^ 2))) ∧
    (93 : ℝ) / 25 < d.omegaStar ∧ d.omegaStar < (931 : ℝ) / 250 ∧
    97 / 50 < abs (-deriv (restartFourHopfFunctional d) d.qStar /
        (1 + 4 * d.omegaStar ^ 2))

end RestartedCG
