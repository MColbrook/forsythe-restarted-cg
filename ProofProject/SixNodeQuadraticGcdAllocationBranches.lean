module

public import ProofProject.AnalyticUniqueInverse
public import ProofProject.CoprimeAevalDecomposition
public import ProofProject.SixNodeQuadraticGcdAllocationReconstruction
public import ProofProject.SixNodeQuadraticGcdMorseCoordinates

@[expose] public section


/-!
# Analytic allocation branches through a quadratic-gcd collision

At a proper quadratic-gcd fixed pair the sextic fixed-sheet polynomial has
two distinct double roots and two further simple roots. The positive Morse
coordinates at the double roots split each tied pair as `s = plus-or-minus q`; the
ordinary inverse-function theorem continues the two simple roots at level
`q^2`. This module gives that elementary branch construction before any
signed-endpoint or returned-normal chart is introduced.

The construction is coefficient-free: the allocated cubics
are products of three linear factors. Hence their product identity,
monicity, and punctured coprimality remain valid at common-root collisions
without a resultant denominator.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 2000000

/-! ## Small inverse and polynomial-factor helpers -/

/-- A scalar analytic germ with nonzero derivative has an analytic inverse
branch through its base point, normalized so that the output coordinate is
zero at the base. -/
theorem exists_analyticLocalInverse_zeroBranch
    {phi : ℝ → ℝ} {r : ℝ}
    (hphi : AnalyticAt ℝ phi r) (hzero : phi r = 0)
    (hderiv : deriv phi r ≠ 0) :
    ∃ root : ℝ → ℝ,
      AnalyticAt ℝ root 0 ∧
        root 0 = r ∧
        Tendsto root (nhds 0) (nhds r) ∧
        ∀ᶠ q in nhds 0, phi (root q) = q := by
  let root : ℝ → ℝ :=
    hphi.hasStrictDerivAt.localInverse phi (deriv phi r) r hderiv
  have hrootAnalytic : AnalyticAt ℝ root 0 := by
    simpa only [root, hzero] using hphi.analyticAt_localInverse hderiv
  have hrootZero : root 0 = r := by
    rw [← hzero]
    dsimp only [root]
    exact HasStrictFDerivAt.localInverse_apply_image _
  have hrootTendsto : Tendsto root (nhds 0) (nhds r) := by
    simpa only [hrootZero] using hrootAnalytic.continuousAt.tendsto
  have hright : ∀ᶠ q in nhds 0, phi (root q) = q := by
    simpa only [root, hzero] using
      hphi.hasStrictDerivAt.eventually_right_inverse hderiv
  exact ⟨root, hrootAnalytic, hrootZero, hrootTendsto, hright⟩

/-- Two scalar germs converging to distinct limits are eventually distinct. -/
theorem eventually_ne_of_tendsto_nhds_ne
    {X : Type*} {l : Filter X} {f g : X → ℝ} {a b : ℝ}
    (hf : Tendsto f l (nhds a)) (hg : Tendsto g l (nhds b))
    (hab : a ≠ b) :
    ∀ᶠ x in l, f x ≠ g x := by
  have hsub : Tendsto (fun x ↦ f x - g x) l (nhds (a - b)) := hf.sub hg
  have hne : ∀ᶠ x in l, f x - g x ≠ 0 :=
    hsub.eventually (eventually_ne_nhds (sub_ne_zero.mpr hab))
  exact hne.mono fun x hx ↦ sub_ne_zero.mp hx

/-- A monic sextic is determined by six distinct displayed roots. -/
theorem monicSextic_eq_prod_X_sub_C_of_injective_roots
    {F : Polynomial ℝ} (hF : F.IsMonicOfDegree 6)
    (root : Fin 6 → ℝ) (hinj : Function.Injective root)
    (hroot : ∀ i, F.eval (root i) = 0) :
    F = ∏ i : Fin 6, (X - C (root i)) := by
  let R : Polynomial ℝ := ∏ i : Fin 6, (X - C (root i))
  have hRmonic : R.Monic := by
    dsimp only [R]
    exact monic_prod_X_sub_C root Finset.univ
  have hRdegree : R.natDegree = 6 := by
    dsimp only [R]
    simpa using natDegree_finsetProd_X_sub_C_eq_card
      (s := Finset.univ) root
  have hR : R.IsMonicOfDegree 6 := ⟨hRdegree, hRmonic⟩
  apply Polynomial.eq_of_degree_le_of_eval_index_eq
    (s := (Finset.univ : Finset (Fin 6))) (f := F) (g := R)
  · exact hinj.injOn
  · rw [degree_eq_natDegree hF.monic.ne_zero, hF.natDegree_eq]
    simp
  · rw [degree_eq_natDegree hF.monic.ne_zero, hF.natDegree_eq,
      degree_eq_natDegree hR.monic.ne_zero, hR.natDegree_eq]
  · rw [hF.monic.leadingCoeff, hR.monic.leadingCoeff]
  · intro i _
    rw [hroot]
    dsimp only [R]
    rw [eval_prod]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp

/-- Distinct real roots give coprime monic linear factors. -/
theorem isCoprime_X_sub_C_X_sub_C_of_ne
    {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  apply isCoprime_X_sub_C_of_eval_ne_zero
  simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hab

/-! ## A monic endpoint factor with prescribed nodal values -/

/-- The unique monic quadratic whose values at `rho,sigma` are the two
displayed scalars.  Writing it as `X²` plus an affine interpolation keeps
its dependence on the two values completely explicit. -/
def sixNodeMonicQuadraticFromValues
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Polynomial ℝ :=
  X ^ 2 + sixNodeAffineFromRootValues rho sigma
    ![z 0 - rho ^ 2, z 1 - sigma ^ 2]

theorem sixNodeMonicQuadraticFromValues_isMonicOfDegree
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    (sixNodeMonicQuadraticFromValues rho sigma z).IsMonicOfDegree 2 := by
  apply (Polynomial.isMonicOfDegree_X_pow ℝ 2).add_right
  exact (sixNodeAffineFromRootValues_natDegree_le_one rho sigma
    ![z 0 - rho ^ 2, z 1 - sigma ^ 2]).trans_lt (by omega)

@[simp]
theorem sixNodeMonicQuadraticFromValues_eval_rho
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    (sixNodeMonicQuadraticFromValues rho sigma z).eval rho = z 0 := by
  simp only [sixNodeMonicQuadraticFromValues, eval_add, eval_pow, eval_X,
    sixNodeAffineFromRootValues_eval_rho hne]
  simp

@[simp]
theorem sixNodeMonicQuadraticFromValues_eval_sigma
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    (sixNodeMonicQuadraticFromValues rho sigma z).eval sigma = z 1 := by
  simp only [sixNodeMonicQuadraticFromValues, eval_add, eval_pow, eval_X,
    sixNodeAffineFromRootValues_eval_sigma hne]
  simp

/-- At zero prescribed values, the interpolation is exactly the product
of the two endpoint linear factors. -/
theorem sixNodeMonicQuadraticFromValues_zero
    {rho sigma : ℝ} (hne : rho ≠ sigma) :
    sixNodeMonicQuadraticFromValues rho sigma 0 =
      (X - C rho) * (X - C sigma) := by
  apply monicQuadratic_eq_of_returnedRootPair
    (sixNodeMonicQuadraticFromValues_isMonicOfDegree rho sigma 0)
  refine ⟨?_, ?_, hne⟩
  · change (sixNodeMonicQuadraticFromValues rho sigma 0).eval rho = 0
    simpa using sixNodeMonicQuadraticFromValues_eval_rho hne 0
  · change (sixNodeMonicQuadraticFromValues rho sigma 0).eval sigma = 0
    simpa using sixNodeMonicQuadraticFromValues_eval_sigma hne 0

/-- The free quadratic used on an allocation branch.  Its two nodal values
are chosen so that the reconstructed endpoint weights are both `amp²`. -/
def sixNodeQuadraticGcdEndpointFactor
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (amp : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  sixNodeMonicQuadraticFromValues (lam gamma) (lam beta)
    ![amp ^ 2 /
        (sixNodeNodalWeight lam gamma * Q.eval (lam gamma)),
      amp ^ 2 /
        (sixNodeNodalWeight lam beta * Q.eval (lam beta))]

theorem sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (amp : ℝ) (Q : Polynomial ℝ) :
    (sixNodeQuadraticGcdEndpointFactor lam gamma beta amp Q).IsMonicOfDegree 2 :=
  sixNodeMonicQuadraticFromValues_isMonicOfDegree _ _ _

theorem sixNodeQuadraticGcdEndpointFactor_zero
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (Q : Polynomial ℝ) :
    sixNodeQuadraticGcdEndpointFactor lam gamma beta 0 Q =
      (X - C (lam gamma)) * (X - C (lam beta)) := by
  have hne : lam gamma ≠ lam beta := hlam.ne hgb
  unfold sixNodeQuadraticGcdEndpointFactor
  rw [show (![0 ^ 2 /
        (sixNodeNodalWeight lam gamma * Q.eval (lam gamma)),
      0 ^ 2 /
        (sixNodeNodalWeight lam beta * Q.eval (lam beta))] : Fin 2 → ℝ) =
      0 by
    funext i
    fin_cases i <;> simp]
  exact sixNodeMonicQuadraticFromValues_zero hne

theorem sixNodeFixedFactorWeight_endpointFactor_gamma
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (amp : ℝ) {Q : Polynomial ℝ}
    (hQgamma : Q.eval (lam gamma) ≠ 0) :
    sixNodeFixedFactorWeight lam
        (sixNodeQuadraticGcdEndpointFactor lam gamma beta amp Q) Q gamma =
      amp ^ 2 := by
  rw [sixNodeFixedFactorWeight]
  unfold sixNodeQuadraticGcdEndpointFactor
  rw [sixNodeMonicQuadraticFromValues_eval_rho (hlam.ne hgb)]
  dsimp
  field_simp [sixNode_nodalWeight_ne_zero hlam gamma, hQgamma]

theorem sixNodeFixedFactorWeight_endpointFactor_beta
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (amp : ℝ) {Q : Polynomial ℝ}
    (hQbeta : Q.eval (lam beta) ≠ 0) :
    sixNodeFixedFactorWeight lam
        (sixNodeQuadraticGcdEndpointFactor lam gamma beta amp Q) Q beta =
      amp ^ 2 := by
  rw [sixNodeFixedFactorWeight]
  unfold sixNodeQuadraticGcdEndpointFactor
  rw [sixNodeMonicQuadraticFromValues_eval_sigma (hlam.ne hgb)]
  dsimp
  field_simp [sixNode_nodalWeight_ne_zero hlam beta, hQbeta]

/-! ## Allocating a displayed six-root family -/

/-- The same-sign allocation of two split tied pairs.  Indices `0,1` are
the two roots near the first tied point, indices `2,3` those near the second,
and `4,5` the two continued simple roots. -/
def sixNodeQuadraticGcdSameLeft
    (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 0)) * (X - C (root 2)) * (X - C (root 4))

def sixNodeQuadraticGcdSameRight
    (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 1)) * (X - C (root 3)) * (X - C (root 5))

/-- The mixed-sign allocation, obtained by interchanging the second tied
pair between the two cubics. -/
def sixNodeQuadraticGcdMixedLeft
    (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 0)) * (X - C (root 3)) * (X - C (root 4))

def sixNodeQuadraticGcdMixedRight
    (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 1)) * (X - C (root 2)) * (X - C (root 5))

theorem sixNodeQuadraticGcdSameLeft_isMonicOfDegree
    (root : Fin 6 → ℝ) :
    (sixNodeQuadraticGcdSameLeft root).IsMonicOfDegree 3 := by
  simp only [sixNodeQuadraticGcdSameLeft]
  simpa using ((isMonicOfDegree_X_sub_one (root 0)).mul
    (isMonicOfDegree_X_sub_one (root 2))).mul
      (isMonicOfDegree_X_sub_one (root 4))

theorem sixNodeQuadraticGcdSameRight_isMonicOfDegree
    (root : Fin 6 → ℝ) :
    (sixNodeQuadraticGcdSameRight root).IsMonicOfDegree 3 := by
  simp only [sixNodeQuadraticGcdSameRight]
  simpa using ((isMonicOfDegree_X_sub_one (root 1)).mul
    (isMonicOfDegree_X_sub_one (root 3))).mul
      (isMonicOfDegree_X_sub_one (root 5))

theorem sixNodeQuadraticGcdMixedLeft_isMonicOfDegree
    (root : Fin 6 → ℝ) :
    (sixNodeQuadraticGcdMixedLeft root).IsMonicOfDegree 3 := by
  simp only [sixNodeQuadraticGcdMixedLeft]
  simpa using ((isMonicOfDegree_X_sub_one (root 0)).mul
    (isMonicOfDegree_X_sub_one (root 3))).mul
      (isMonicOfDegree_X_sub_one (root 4))

theorem sixNodeQuadraticGcdMixedRight_isMonicOfDegree
    (root : Fin 6 → ℝ) :
    (sixNodeQuadraticGcdMixedRight root).IsMonicOfDegree 3 := by
  simp only [sixNodeQuadraticGcdMixedRight]
  simpa using ((isMonicOfDegree_X_sub_one (root 1)).mul
    (isMonicOfDegree_X_sub_one (root 2))).mul
      (isMonicOfDegree_X_sub_one (root 5))

/-- Both allocations multiply to the same displayed six-factor polynomial. -/
theorem sixNodeQuadraticGcd_allocations_mul_eq
    (root : Fin 6 → ℝ) :
    sixNodeQuadraticGcdSameLeft root *
        sixNodeQuadraticGcdSameRight root =
      ∏ i : Fin 6, (X - C (root i)) ∧
    sixNodeQuadraticGcdMixedLeft root *
        sixNodeQuadraticGcdMixedRight root =
      ∏ i : Fin 6, (X - C (root i)) := by
  simp [sixNodeQuadraticGcdSameLeft, sixNodeQuadraticGcdSameRight,
    sixNodeQuadraticGcdMixedLeft, sixNodeQuadraticGcdMixedRight,
    Fin.prod_univ_succ]
  constructor <;> ring

/-- Away from the collision, an injective six-root display makes either
allocation coprime. -/
theorem sixNodeQuadraticGcd_allocations_coprime_of_injective
    {root : Fin 6 → ℝ} (hinj : Function.Injective root) :
    IsCoprime (sixNodeQuadraticGcdSameLeft root)
        (sixNodeQuadraticGcdSameRight root) ∧
      IsCoprime (sixNodeQuadraticGcdMixedLeft root)
        (sixNodeQuadraticGcdMixedRight root) := by
  have hpair (i j : Fin 6) (hij : i ≠ j) :
      IsCoprime (X - C (root i)) (X - C (root j)) :=
    isCoprime_X_sub_C_X_sub_C_of_ne (hinj.ne hij)
  constructor
  · simp only [sixNodeQuadraticGcdSameLeft,
      sixNodeQuadraticGcdSameRight]
    have h0 : IsCoprime (X - C (root 0))
        ((X - C (root 1)) * (X - C (root 3)) *
          (X - C (root 5))) :=
      ((hpair 0 1 (by decide)).mul_right
        (hpair 0 3 (by decide))).mul_right (hpair 0 5 (by decide))
    have h2 : IsCoprime (X - C (root 2))
        ((X - C (root 1)) * (X - C (root 3)) *
          (X - C (root 5))) :=
      ((hpair 2 1 (by decide)).mul_right
        (hpair 2 3 (by decide))).mul_right (hpair 2 5 (by decide))
    have h4 : IsCoprime (X - C (root 4))
        ((X - C (root 1)) * (X - C (root 3)) *
          (X - C (root 5))) :=
      ((hpair 4 1 (by decide)).mul_right
        (hpair 4 3 (by decide))).mul_right (hpair 4 5 (by decide))
    exact (h0.mul_left h2).mul_left h4
  · simp only [sixNodeQuadraticGcdMixedLeft,
      sixNodeQuadraticGcdMixedRight]
    have h0 : IsCoprime (X - C (root 0))
        ((X - C (root 1)) * (X - C (root 2)) *
          (X - C (root 5))) :=
      ((hpair 0 1 (by decide)).mul_right
        (hpair 0 2 (by decide))).mul_right (hpair 0 5 (by decide))
    have h3 : IsCoprime (X - C (root 3))
        ((X - C (root 1)) * (X - C (root 2)) *
          (X - C (root 5))) :=
      ((hpair 3 1 (by decide)).mul_right
        (hpair 3 2 (by decide))).mul_right (hpair 3 5 (by decide))
    have h4 : IsCoprime (X - C (root 4))
        ((X - C (root 1)) * (X - C (root 2)) *
          (X - C (root 5))) :=
      ((hpair 4 1 (by decide)).mul_right
        (hpair 4 2 (by decide))).mul_right (hpair 4 5 (by decide))
    exact (h0.mul_left h3).mul_left h4

/-! ## The two tied Morse inverses and the two simple-root inverses -/

/-- Six labelled root germs through a proper quadratic-gcd collision.  The
first two roots coalesce at `r₀`, the next two at `r₁`, and the last two
continue the two simple roots `a,b`. -/
structure SixNodeQuadraticGcdSplitRootData
    (D : Polynomial ℝ) (C₀ r₀ r₁ a b : ℝ) where
  root : ℝ → Fin 6 → ℝ
  root_analyticAt : ∀ i, AnalyticAt ℝ (fun q ↦ root q i) 0
  root_zero : root 0 = ![r₀, r₀, r₁, r₁, a, b]
  /-- The labels remember the two opposite Morse inverse branches. -/
  tied_firstJets :
    deriv (fun q ↦ root q 0) 0 ≠ 0 ∧
      deriv (fun q ↦ root q 1) 0 =
        -deriv (fun q ↦ root q 0) 0 ∧
      deriv (fun q ↦ root q 2) 0 ≠ 0 ∧
      deriv (fun q ↦ root q 3) 0 =
        -deriv (fun q ↦ root q 2) 0
  /-- The two simple roots move through the level parameter `q²`, hence
  have zero first jet in the signed splitting parameter. -/
  simple_firstJets :
    deriv (fun q ↦ root q 4) 0 = 0 ∧
      deriv (fun q ↦ root q 5) 0 = 0
  /-- The negative parameter is exactly the opposite tied branch, not only
  to first order.  These identities are retained for the two-parameter
  normal-crossing interpolation. -/
  tied_oppositeBranches : ∀ q,
    root (-q) 0 = root q 1 ∧ root (-q) 2 = root q 3
  /-- The simple-root continuations depend on the squared level parameter
  and hence are exactly even. -/
  simple_evenBranches : ∀ q,
    root (-q) 4 = root q 4 ∧ root (-q) 5 = root q 5
  eventually_injective_of_ne :
    ∀ᶠ q in nhds 0, q ≠ 0 → Function.Injective (root q)
  eventually_fixedProduct :
    ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i))

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

theorem root_tendsto
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (i : Fin 6) :
    Tendsto (fun q ↦ d.root q i) (nhds 0) (nhds (d.root 0 i)) :=
  (d.root_analyticAt i).continuousAt.tendsto

@[simp]
theorem sameLeft_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    sixNodeQuadraticGcdSameLeft (d.root 0) =
      (X - C r₀) * (X - C r₁) * (X - C a) := by
  rw [d.root_zero]
  rfl

@[simp]
theorem sameRight_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    sixNodeQuadraticGcdSameRight (d.root 0) =
      (X - C r₀) * (X - C r₁) * (X - C b) := by
  rw [d.root_zero]
  rfl

@[simp]
theorem mixedLeft_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    sixNodeQuadraticGcdMixedLeft (d.root 0) =
      (X - C r₀) * (X - C r₁) * (X - C a) := by
  rw [d.root_zero]
  rfl

@[simp]
theorem mixedRight_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    sixNodeQuadraticGcdMixedRight (d.root 0) =
      (X - C r₀) * (X - C r₁) * (X - C b) := by
  rw [d.root_zero]
  rfl

/-- The free endpoint quadratic on the same allocation branch. -/
def sameEndpointFactor
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Polynomial ℝ :=
  sixNodeQuadraticGcdEndpointFactor lam gamma beta q
    (sixNodeQuadraticGcdSameRight (d.root q))

/-- The reconstructed actual weight on the same allocation branch. -/
def sameFixedFactorWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.sameEndpointFactor lam gamma beta q)
    (sixNodeQuadraticGcdSameRight (d.root q))

/-- The canonical next phase expected after one squared-weight update. -/
def sameFixedFactorWeightSwap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.sameEndpointFactor lam gamma beta q)
    (sixNodeQuadraticGcdSameLeft (d.root q))

theorem sameFixedFactorWeight_zero_of_regular
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam gamma)) * (X - C (lam beta)))
    (hQ : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.sameFixedFactorWeight lam gamma beta 0 = base := by
  rw [sameFixedFactorWeight, sameEndpointFactor,
    sixNodeQuadraticGcdEndpointFactor_zero hlam hgb, hQ, ← hK]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

/-- Evaluation of either same-allocation cubic is analytic along the split
root germ. -/
theorem sameLeft_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (x : ℝ) :
    AnalyticAt ℝ
      (fun q ↦ (sixNodeQuadraticGcdSameLeft (d.root q)).eval x) 0 := by
  simp only [sixNodeQuadraticGcdSameLeft, eval_mul, eval_sub, eval_X,
    eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 0)).mul
    (analyticAt_const.sub (d.root_analyticAt 2))).mul
      (analyticAt_const.sub (d.root_analyticAt 4)))

theorem sameRight_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (x : ℝ) :
    AnalyticAt ℝ
      (fun q ↦ (sixNodeQuadraticGcdSameRight (d.root q)).eval x) 0 := by
  simp only [sixNodeQuadraticGcdSameRight, eval_mul, eval_sub, eval_X,
    eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 1)).mul
    (analyticAt_const.sub (d.root_analyticAt 3))).mul
      (analyticAt_const.sub (d.root_analyticAt 5)))

/-- The endpoint-factor evaluation remains analytic as long as its two
base denominators are nonzero. -/
theorem endpointFactor_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦
      (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
        (sixNodeQuadraticGcdSameRight (d.root q))).eval x) 0 := by
  let Qg : ℝ → ℝ := fun q ↦
    (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam gamma)
  let Qb : ℝ → ℝ := fun q ↦
    (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam beta)
  let zg : ℝ → ℝ := fun q ↦ q ^ 2 /
    (sixNodeNodalWeight lam gamma * Qg q)
  let zb : ℝ → ℝ := fun q ↦ q ^ 2 /
    (sixNodeNodalWeight lam beta * Qb q)
  have hQg : AnalyticAt ℝ Qg 0 := by
    exact d.sameRight_eval_analyticAt (lam gamma)
  have hQb : AnalyticAt ℝ Qb 0 := by
    exact d.sameRight_eval_analyticAt (lam beta)
  have hzg : AnalyticAt ℝ zg 0 := by
    apply (analyticAt_id.pow 2).div (analyticAt_const.mul hQg)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam gamma) hQgamma
  have hzb : AnalyticAt ℝ zb 0 := by
    apply (analyticAt_id.pow 2).div (analyticAt_const.mul hQb)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam beta) hQbeta
  have hgammaTerm : AnalyticAt ℝ (fun q ↦
      ((zg q - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
        (x - lam beta)) 0 :=
    ((hzg.sub analyticAt_const).div_const).mul analyticAt_const
  have hbetaTerm : AnalyticAt ℝ (fun q ↦
      ((zb q - (lam beta) ^ 2) / (lam beta - lam gamma)) *
        (x - lam gamma)) 0 :=
    ((hzb.sub analyticAt_const).div_const).mul analyticAt_const
  have hexpr : AnalyticAt ℝ (fun q ↦
      x ^ 2 +
        (((zg q - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
            (x - lam beta) +
          ((zb q - (lam beta) ^ 2) / (lam beta - lam gamma)) *
            (x - lam gamma))) 0 :=
    analyticAt_const.add (hgammaTerm.add hbetaTerm)
  simpa [sixNodeQuadraticGcdEndpointFactor,
    sixNodeMonicQuadraticFromValues, sixNodeAffineFromRootValues,
    zg, zb, Qg, Qb] using hexpr

/-- The actual reconstructed same-allocation weight is analytic at the
collision parameter. -/
theorem fixedFactorWeight_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (fun q ↦ sixNodeFixedFactorWeight lam
      (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
        (sixNodeQuadraticGcdSameRight (d.root q)))
      (sixNodeQuadraticGcdSameRight (d.root q))) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
        (sixNodeQuadraticGcdSameRight (d.root q))).eval (lam i) *
      (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta (lam i))).mul
      (d.sameRight_eval_analyticAt (lam i))

theorem sameFixedFactorWeight_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.sameFixedFactorWeight lam gamma beta) 0 := by
  change AnalyticAt ℝ (fun q ↦ sixNodeFixedFactorWeight lam
    (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
      (sixNodeQuadraticGcdSameRight (d.root q)))
    (sixNodeQuadraticGcdSameRight (d.root q))) 0
  exact d.fixedFactorWeight_analyticAt hlam hgb hQgamma hQbeta

theorem sameFixedFactorWeightSwap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.sameFixedFactorWeightSwap lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (d.sameEndpointFactor lam gamma beta q).eval (lam i) *
      (sixNodeQuadraticGcdSameLeft (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta (lam i))).mul
      (d.sameLeft_eval_analyticAt (lam i))

theorem eventually_sameFixedFactorWeight_endpoints
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.sameFixedFactorWeight lam gamma beta q gamma = q ^ 2 ∧
        d.sameFixedFactorWeight lam gamma beta q beta = q ^ 2 := by
  have hQg := (d.sameRight_eval_analyticAt (lam gamma)).continuousAt.tendsto
  have hQb := (d.sameRight_eval_analyticAt (lam beta)).continuousAt.tendsto
  have hQgNe : ∀ᶠ q in nhds 0,
      (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam gamma) ≠ 0 :=
    hQg.eventually (eventually_ne_nhds hQgamma)
  have hQbNe : ∀ᶠ q in nhds 0,
      (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam beta) ≠ 0 :=
    hQb.eventually (eventually_ne_nhds hQbeta)
  filter_upwards [hQgNe, hQbNe] with q hqg hqb
  exact ⟨sixNodeFixedFactorWeight_endpointFactor_gamma
      hlam hgb q hqg,
    sixNodeFixedFactorWeight_endpointFactor_beta hlam hgb q hqb⟩

/-! ## Labelled roots of the moving endpoint factor -/

def sameEndpointCoefficients
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Fin 2 → ℝ :=
  fun j ↦ (d.sameEndpointFactor lam gamma beta q).coeff (j : ℕ)

def sameLowerRoot
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (d.sameEndpointCoefficients lam gamma beta q)

def sameUpperRoot
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (d.sameEndpointCoefficients lam gamma beta q)

theorem sameEndpointCoefficients_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.sameEndpointCoefficients lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro j
  change AnalyticAt ℝ (fun q ↦
    (d.sameEndpointFactor lam gamma beta q).coeff (j : ℕ)) 0
  fin_cases j
  · change AnalyticAt ℝ (fun q ↦
      (d.sameEndpointFactor lam gamma beta q).coeff 0) 0
    simpa only [Polynomial.coeff_zero_eq_eval_zero, sameEndpointFactor] using
      d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta 0
  · have hzero :=
      d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta 0
    have hone :=
      d.endpointFactor_eval_analyticAt hlam hgb hQgamma hQbeta 1
    have heq : (fun q ↦
        (d.sameEndpointFactor lam gamma beta q).coeff 1) =
      (fun q ↦ (d.sameEndpointFactor lam gamma beta q).eval 1 -
        (d.sameEndpointFactor lam gamma beta q).eval 0 - 1) := by
      funext q
      have h := monicQuadratic_eval_eq_coefficients
        (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree
          lam gamma beta q (sixNodeQuadraticGcdSameRight (d.root q))) 1
      change (d.sameEndpointFactor lam gamma beta q).eval 1 =
        1 ^ 2 + (d.sameEndpointFactor lam gamma beta q).coeff 1 * 1 +
          (d.sameEndpointFactor lam gamma beta q).coeff 0 at h
      rw [Polynomial.coeff_zero_eq_eval_zero] at h
      linarith
    rw [heq]
    change AnalyticAt ℝ
      (((fun q ↦ (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
            (sixNodeQuadraticGcdSameRight (d.root q))).eval 1) -
          (fun q ↦ (sixNodeQuadraticGcdEndpointFactor lam gamma beta q
            (sixNodeQuadraticGcdSameRight (d.root q))).eval 0)) -
        (fun _ ↦ (1 : ℝ))) 0
    exact (hone.sub hzero).sub analyticAt_const

theorem sameEndpointCoefficients_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta) :
    d.sameEndpointCoefficients lam gamma beta 0 =
      ![lam gamma * lam beta, -(lam gamma + lam beta)] := by
  funext j
  fin_cases j
  · change (d.sameEndpointFactor lam gamma beta 0).coeff 0 = _
    rw [sameEndpointFactor,
      sixNodeQuadraticGcdEndpointFactor_zero hlam hgb]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (d.sameEndpointFactor lam gamma beta 0).coeff 1 = _
    rw [sameEndpointFactor,
      sixNodeQuadraticGcdEndpointFactor_zero hlam hgb]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _

@[simp]
theorem sameLowerRoot_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta) :
    d.sameLowerRoot lam gamma beta 0 = lam gamma := by
  apply sixNodeLowerRootOfCoefficients_eq
    (rho := lam gamma) (sigma := lam beta)
  · rw [d.sameEndpointCoefficients_zero hlam hgb]
    rfl
  · rw [d.sameEndpointCoefficients_zero hlam hgb]
    rfl
  · exact horder

@[simp]
theorem sameUpperRoot_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta) :
    d.sameUpperRoot lam gamma beta 0 = lam beta := by
  apply sixNodeUpperRootOfCoefficients_eq
    (rho := lam gamma) (sigma := lam beta)
  · rw [d.sameEndpointCoefficients_zero hlam hgb]
    rfl
  · rw [d.sameEndpointCoefficients_zero hlam hgb]
    rfl
  · exact horder

theorem sameRoots_continuousAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    ContinuousAt (d.sameLowerRoot lam gamma beta) 0 ∧
      ContinuousAt (d.sameUpperRoot lam gamma beta) 0 := by
  have hc :=
    (d.sameEndpointCoefficients_analyticAt hlam hgb hQgamma hQbeta).continuousAt
  have hdisc : sixNodeQuadraticDiscriminant
      (d.sameEndpointCoefficients lam gamma beta 0) ≠ 0 := by
    rw [d.sameEndpointCoefficients_zero hlam hgb]
    have heq : sixNodeQuadraticDiscriminant
        ![lam gamma * lam beta, -(lam gamma + lam beta)] =
          (lam beta - lam gamma) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr horder.ne')
  exact ⟨(contDiffAt_sixNodeLowerRootOfCoefficients hdisc).continuousAt.comp hc,
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).continuousAt.comp hc⟩

/-- Near the collision, the explicit quadratic has two distinct labelled
real roots and factors exactly through them. -/
theorem eventually_sameEndpointFactor_rootData
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.sameLowerRoot lam gamma beta q <
          d.sameUpperRoot lam gamma beta q ∧
        d.sameEndpointFactor lam gamma beta q =
          (X - C (d.sameLowerRoot lam gamma beta q)) *
            (X - C (d.sameUpperRoot lam gamma beta q)) := by
  have hc := d.sameEndpointCoefficients_analyticAt
    hlam hgb hQgamma hQbeta
  have hdiscCont : ContinuousAt (fun q ↦
      sixNodeQuadraticDiscriminant
        (d.sameEndpointCoefficients lam gamma beta q)) 0 := by
    unfold sixNodeQuadraticDiscriminant
    exact (((continuousAt_apply 1 _).comp hc.continuousAt).pow 2).sub
      (continuousAt_const.mul
        ((continuousAt_apply 0 _).comp hc.continuousAt))
  have hdiscZero : sixNodeQuadraticDiscriminant
      (d.sameEndpointCoefficients lam gamma beta 0) =
        (lam beta - lam gamma) ^ 2 := by
    rw [d.sameEndpointCoefficients_zero hlam hgb]
    simp [sixNodeQuadraticDiscriminant]
    ring
  have hdiscPos : 0 < sixNodeQuadraticDiscriminant
      (d.sameEndpointCoefficients lam gamma beta 0) := by
    rw [hdiscZero]
    exact sq_pos_of_pos (sub_pos.mpr horder)
  have heventDisc : ∀ᶠ q in nhds 0, 0 < sixNodeQuadraticDiscriminant
      (d.sameEndpointCoefficients lam gamma beta q) :=
    hdiscCont.tendsto.eventually (eventually_gt_nhds hdiscPos)
  filter_upwards [heventDisc] with q hq
  have hlowerEq := sixNodeLowerRootOfCoefficients_equation hq.le
  have hupperEq := sixNodeUpperRootOfCoefficients_equation hq.le
  have hKmono : (d.sameEndpointFactor lam gamma beta q).IsMonicOfDegree 2 := by
    simpa only [sameEndpointFactor] using
      sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree
        lam gamma beta q (sixNodeQuadraticGcdSameRight (d.root q))
  have hlowerRoot : (d.sameEndpointFactor lam gamma beta q).eval
      (d.sameLowerRoot lam gamma beta q) = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hKmono]
    change d.sameLowerRoot lam gamma beta q ^ 2 +
        (d.sameEndpointFactor lam gamma beta q).coeff 1 *
          d.sameLowerRoot lam gamma beta q +
        (d.sameEndpointFactor lam gamma beta q).coeff 0 = 0 at hlowerEq
    exact hlowerEq
  have hupperRoot : (d.sameEndpointFactor lam gamma beta q).eval
      (d.sameUpperRoot lam gamma beta q) = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hKmono]
    change d.sameUpperRoot lam gamma beta q ^ 2 +
        (d.sameEndpointFactor lam gamma beta q).coeff 1 *
          d.sameUpperRoot lam gamma beta q +
        (d.sameEndpointFactor lam gamma beta q).coeff 0 = 0 at hupperEq
    exact hupperEq
  have hrs : d.sameLowerRoot lam gamma beta q <
      d.sameUpperRoot lam gamma beta q := by
    rw [sameLowerRoot, sameUpperRoot]
    have hsqrt : 0 < Real.sqrt (sixNodeQuadraticDiscriminant
        (d.sameEndpointCoefficients lam gamma beta q)) :=
      Real.sqrt_pos.2 hq
    simp only [sixNodeLowerRootOfCoefficients,
      sixNodeUpperRootOfCoefficients]
    linarith
  exact ⟨hrs, monicQuadratic_eq_of_returnedRootPair hKmono
    ⟨hlowerRoot, hupperRoot, hrs.ne⟩⟩

/-- The exact pointwise data used by the punctured calculation on
the same allocation branch. -/
structure SixNodeQuadraticGcdSameAllocationActualData
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6) (q : ℝ) : Prop where
  weight_sum : ∑ i : Fin 6,
    d.sameFixedFactorWeight lam gamma beta q i = 1
  endpoint_gamma :
    d.sameFixedFactorWeight lam gamma beta q gamma = q ^ 2
  endpoint_beta :
    d.sameFixedFactorWeight lam gamma beta q beta = q ^ 2
  retained_pos : ∀ i, i ≠ gamma → i ≠ beta →
    0 < d.sameFixedFactorWeight lam gamma beta q i
  roots : d.sameLowerRoot lam gamma beta q <
      d.sameUpperRoot lam gamma beta q ∧
    sixNodeExplicitRecoveredQuadratic lam
        (d.sameFixedFactorWeight lam gamma beta q) =
      (X - C (d.sameLowerRoot lam gamma beta q)) *
        (X - C (d.sameUpperRoot lam gamma beta q))
  fixedSheet : sixNodeCanonicalCubic lam
        (d.sameFixedFactorWeight lam gamma beta q) *
      sixNodeCanonicalCubic lam
        (threeStepWeightMap lam
          (d.sameFixedFactorWeight lam gamma beta q)) =
    sixNodeNodalPolynomial lam +
      C (threeStepWeightEnergy lam
        (d.sameFixedFactorWeight lam gamma beta q))
  coprime_of_ne : q ≠ 0 → IsCoprime
    (sixNodeCanonicalCubic lam
      (d.sameFixedFactorWeight lam gamma beta q))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (d.sameFixedFactorWeight lam gamma beta q)))

/-- The analytic allocation branch supplies actual positive-sheet data at
every sufficiently small punctured parameter.  The displayed base-factor
equalities are only labels: all regularity and positivity assumptions are
the corresponding hypotheses already present at the two-face base. -/
theorem eventually_sameAllocationActualData
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0,
      SixNodeQuadraticGcdSameAllocationActualData
        d lam gamma beta q := by
  let W : ℝ → Fin 6 → ℝ := d.sameFixedFactorWeight lam gamma beta
  let W₁ : ℝ → Fin 6 → ℝ := d.sameFixedFactorWeightSwap lam gamma beta
  have hKbase := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.sameFixedFactorWeight_analyticAt hlam hgb hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact d.sameFixedFactorWeight_zero_of_regular hlam hgb hdet henergy
      hfixed hKbase hQzero
  have hW₁analytic : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.sameFixedFactorWeightSwap_analyticAt hlam hgb hQgamma hQbeta
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta 0
        (sixNodeQuadraticGcdSameRight (d.root 0)))
      henergy hfixedZero hdetWzero
  have hmapZero : threeStepWeightMap lam (W 0) = W₁ 0 := by
    simpa only [W, W₁, sameFixedFactorWeight, sameFixedFactorWeightSwap,
      sameEndpointFactor] using hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero
    exact hmapZero.symm
  have hdetEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWanalytic.continuousAt.tendsto
    have ht' := ht
    rw [hWzero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁analytic.continuousAt.tendsto
    have ht' := ht
    rw [hW₁zero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - q ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun _ : ℝ ↦ threeStepWeightEnergy lam base) 0 := continuousAt_const
    have hq : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 := continuousAt_id.pow 2
    have ht := (hc.sub hq).tendsto
    have hev := ht.eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (by simpa using henergy)))
    simpa only [Pi.sub_apply] using hev
  have hretainedEvent : ∀ᶠ q in nhds 0,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W q i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with q
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with q
      intro _ hne
      exact (hne hib).elim
    have hi := (continuousAt_apply i (W 0)).tendsto.comp
      hWanalytic.continuousAt.tendsto
    rw [hWzero] at hi
    have hposRaw := hi.eventually (eventually_gt_nhds
      (hbaseRetained i hig hib))
    have hpos : ∀ᶠ q in nhds 0, 0 < W q i := by
      filter_upwards [hposRaw] with q hq
      exact hq
    filter_upwards [hpos] with q hq
    intro _ _
    exact hq
  have hendpointEvent :=
    d.eventually_sameFixedFactorWeight_endpoints hlam hgb hQgamma hQbeta
  have hrootEvent :=
    d.eventually_sameEndpointFactor_rootData
      hlam hgb horder hQgamma hQbeta
  have hfixedEvent : ∀ᶠ q in nhds 0,
      sixNodeQuadraticGcdSameLeft (d.root q) *
          sixNodeQuadraticGcdSameRight (d.root q) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam base - q ^ 2) ∧
        sixNodeQuadraticGcdMixedLeft (d.root q) *
          sixNodeQuadraticGcdMixedRight (d.root q) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam base - q ^ 2) := by
    filter_upwards [d.eventually_fixedProduct] with q hq
    have hmul := sixNodeQuadraticGcd_allocations_mul_eq (d.root q)
    exact ⟨hmul.1.trans hq.symm, hmul.2.trans hq.symm⟩
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeQuadraticGcdSameLeft (d.root q))
          (sixNodeQuadraticGcdSameRight (d.root q)) ∧
        IsCoprime (sixNodeQuadraticGcdMixedLeft (d.root q))
          (sixNodeQuadraticGcdMixedRight (d.root q)) := by
    filter_upwards [d.eventually_injective_of_ne] with q hq hq0
    exact sixNodeQuadraticGcd_allocations_coprime_of_injective (hq hq0)
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hretainedEvent,
    hendpointEvent, hrootEvent, hfixedEvent, hcoprimeEvent] with
    q hdetq hdetSwapq hCq hretained hendpoints hroots hfixedq hcoprimeq
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root q))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root q))
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta q
        (sixNodeQuadraticGcdSameRight (d.root q))) hCq hfixedq.1
      (by simpa only [W, sameFixedFactorWeight, sameEndpointFactor] using hdetq)
      (by simpa only [W₁, sameFixedFactorWeightSwap, sameEndpointFactor] using
        hdetSwapq)
  rcases hactual with ⟨hsum, _, hcanonical, hcanonicalSwap, henergyEq, _,
    hmap, hKactual, _, _⟩
  change ∑ i : Fin 6, W q i = 1 at hsum
  change sixNodeCanonicalCubic lam (W q) =
    sixNodeQuadraticGcdSameLeft (d.root q) at hcanonical
  change sixNodeCanonicalCubic lam (W₁ q) =
    sixNodeQuadraticGcdSameRight (d.root q) at hcanonicalSwap
  change threeStepWeightEnergy lam (W q) =
    threeStepWeightEnergy lam base - q ^ 2 at henergyEq
  change threeStepWeightMap lam (W q) = W₁ q at hmap
  change sixNodeExplicitRecoveredQuadratic lam (W q) =
    d.sameEndpointFactor lam gamma beta q at hKactual
  have hfixedActual : sixNodeCanonicalCubic lam (W q) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam (W q)) := by
    rw [hcanonical, hmap, hcanonicalSwap, henergyEq]
    exact hfixedq.1
  refine {
    weight_sum := ?_
    endpoint_gamma := ?_
    endpoint_beta := ?_
    retained_pos := ?_
    roots := ?_
    fixedSheet := ?_
    coprime_of_ne := ?_ }
  · change ∑ i : Fin 6, W q i = 1
    exact hsum
  · simpa only [W] using hendpoints.1
  · simpa only [W] using hendpoints.2
  · simpa only [W] using hretained
  · refine ⟨hroots.1, ?_⟩
    change sixNodeExplicitRecoveredQuadratic lam (W q) = _
    exact hKactual.trans hroots.2
  · simpa only [W] using hfixedActual
  · intro hq0
    rw [show sixNodeCanonicalCubic lam
          (d.sameFixedFactorWeight lam gamma beta q) =
        sixNodeQuadraticGcdSameLeft (d.root q) by
          change sixNodeCanonicalCubic lam (W q) = _
          exact hcanonical,
      show threeStepWeightMap lam
          (d.sameFixedFactorWeight lam gamma beta q) = W₁ q by
          change threeStepWeightMap lam (W q) = W₁ q
          exact hmap,
      show sixNodeCanonicalCubic lam (W₁ q) =
          sixNodeQuadraticGcdSameRight (d.root q) by exact hcanonicalSwap]
    exact hcoprimeq hq0 |>.1

/-- The same and mixed allocations both factor the moving fixed sheet. -/
theorem eventually_allocations_fixedProduct
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ∀ᶠ q in nhds 0,
      sixNodeQuadraticGcdSameLeft (d.root q) *
          sixNodeQuadraticGcdSameRight (d.root q) =
            D + C (C₀ - q ^ 2) ∧
        sixNodeQuadraticGcdMixedLeft (d.root q) *
          sixNodeQuadraticGcdMixedRight (d.root q) =
            D + C (C₀ - q ^ 2) := by
  filter_upwards [d.eventually_fixedProduct] with q hq
  have hmul := sixNodeQuadraticGcd_allocations_mul_eq (d.root q)
  exact ⟨hmul.1.trans hq.symm, hmul.2.trans hq.symm⟩

/-- Both displayed allocations are coprime at every sufficiently small
punctured parameter. -/
theorem eventually_allocations_coprime_of_ne
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeQuadraticGcdSameLeft (d.root q))
          (sixNodeQuadraticGcdSameRight (d.root q)) ∧
        IsCoprime (sixNodeQuadraticGcdMixedLeft (d.root q))
          (sixNodeQuadraticGcdMixedRight (d.root q)) := by
  filter_upwards [d.eventually_injective_of_ne] with q hq hq0
  exact sixNodeQuadraticGcd_allocations_coprime_of_injective (hq hq0)

end SixNodeQuadraticGcdSplitRootData

/-- Concrete ideal-membership criterion(b) root-germ construction. The two Morse coordinates
split the double roots at the common level `C₀-q²`; the two simple roots
are continued by applying an ordinary inverse branch to `q²`.

The six pairwise inequalities are exactly the assertion that
`r₀,r₁,a,b` are distinct. In the fixed-sheet application they follow
from the labelled cubic gap roots and the proper quadratic gcd. -/
theorem exists_sixNodeQuadraticGcdSplitRootData
    {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}
    (hD : D.IsMonicOfDegree 6)
    (hbaseFactor :
      D + C C₀ = ((X - C r₀) * (X - C r₁)) ^ 2 *
        ((X - C a) * (X - C b)))
    (hD₀ : D.eval r₀ = -C₀) (hD₁ : D.eval r₁ = -C₀)
    (hDa : D.eval a = -C₀) (hDb : D.eval b = -C₀)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₀b : r₀ ≠ b)
    (hr₁a : r₁ ≠ a) (hr₁b : r₁ ≠ b) (hab : a ≠ b)
    {s₀ s₁ : ℝ → ℝ}
    (hs₀A : AnalyticAt ℝ s₀ r₀) (hs₀zero : s₀ r₀ = 0)
    (hs₀deriv : deriv s₀ r₀ ≠ 0)
    (hs₀sq : ∀ᶠ t in nhds r₀,
      D.eval t - D.eval r₀ = s₀ t ^ 2)
    (hs₁A : AnalyticAt ℝ s₁ r₁) (hs₁zero : s₁ r₁ = 0)
    (hs₁deriv : deriv s₁ r₁ ≠ 0)
    (hs₁sq : ∀ᶠ t in nhds r₁,
      D.eval t - D.eval r₁ = s₁ t ^ 2)
    (hDdera : D.derivative.eval a ≠ 0)
    (hDderb : D.derivative.eval b ≠ 0) :
    Nonempty (SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) := by
  obtain ⟨r₀p, hr₀pA, hr₀p0, hr₀pT, hr₀pRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hs₀A hs₀zero hs₀deriv
  obtain ⟨r₁p, hr₁pA, hr₁p0, hr₁pT, hr₁pRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hs₁A hs₁zero hs₁deriv
  let phiA : ℝ → ℝ := fun t ↦ D.eval t - D.eval a
  let phiB : ℝ → ℝ := fun t ↦ D.eval t - D.eval b
  have hphiAA : AnalyticAt ℝ phiA a := by
    dsimp only [phiA]
    exact (AnalyticOnNhd.eval_polynomial D a (Set.mem_univ a)).sub
      analyticAt_const
  have hphiBA : AnalyticAt ℝ phiB b := by
    dsimp only [phiB]
    exact (AnalyticOnNhd.eval_polynomial D b (Set.mem_univ b)).sub
      analyticAt_const
  have hphiA0 : phiA a = 0 := by simp [phiA]
  have hphiB0 : phiB b = 0 := by simp [phiB]
  have hphiAderiv : deriv phiA a ≠ 0 := by
    have hd := (D.hasDerivAt a).sub_const (D.eval a)
    rw [hd.deriv]
    exact hDdera
  have hphiBderiv : deriv phiB b ≠ 0 := by
    have hd := (D.hasDerivAt b).sub_const (D.eval b)
    rw [hd.deriv]
    exact hDderb
  obtain ⟨aInv, haInvA, haInv0, haInvT, haInvRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiAA hphiA0 hphiAderiv
  obtain ⟨bInv, hbInvA, hbInv0, hbInvT, hbInvRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiBA hphiB0 hphiBderiv
  let r₀m : ℝ → ℝ := fun q ↦ r₀p (-q)
  let r₁m : ℝ → ℝ := fun q ↦ r₁p (-q)
  let ar : ℝ → ℝ := fun q ↦ aInv (q ^ 2)
  let br : ℝ → ℝ := fun q ↦ bInv (q ^ 2)
  let root : ℝ → Fin 6 → ℝ :=
    fun q ↦ ![r₀p q, r₀m q, r₁p q, r₁m q, ar q, br q]
  have hnegA : AnalyticAt ℝ (fun q : ℝ ↦ -q) 0 := analyticAt_id.neg
  have hsqA : AnalyticAt ℝ (fun q : ℝ ↦ q ^ 2) 0 :=
    analyticAt_id.pow 2
  have hr₀mA : AnalyticAt ℝ r₀m 0 := by
    exact hr₀pA.comp_of_eq hnegA (by norm_num)
  have hr₁mA : AnalyticAt ℝ r₁m 0 := by
    exact hr₁pA.comp_of_eq hnegA (by norm_num)
  have harA : AnalyticAt ℝ ar 0 := by
    exact haInvA.comp_of_eq hsqA (by norm_num)
  have hbrA : AnalyticAt ℝ br 0 := by
    exact hbInvA.comp_of_eq hsqA (by norm_num)
  have hr₀m0 : r₀m 0 = r₀ := by simp [r₀m, hr₀p0]
  have hr₁m0 : r₁m 0 = r₁ := by simp [r₁m, hr₁p0]
  have har0 : ar 0 = a := by simp [ar, haInv0]
  have hbr0 : br 0 = b := by simp [br, hbInv0]
  have hr₀mT : Tendsto r₀m (nhds 0) (nhds r₀) := by
    simpa only [hr₀m0] using hr₀mA.continuousAt.tendsto
  have hr₁mT : Tendsto r₁m (nhds 0) (nhds r₁) := by
    simpa only [hr₁m0] using hr₁mA.continuousAt.tendsto
  have harT : Tendsto ar (nhds 0) (nhds a) := by
    simpa only [har0] using harA.continuousAt.tendsto
  have hbrT : Tendsto br (nhds 0) (nhds b) := by
    simpa only [hbr0] using hbrA.continuousAt.tendsto
  have hnegT : Tendsto (fun q : ℝ ↦ -q) (nhds 0) (nhds 0) :=
    by simpa using hnegA.continuousAt.tendsto
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) :=
    by simpa using hsqA.continuousAt.tendsto
  have hr₀mRight : ∀ᶠ q in nhds 0, s₀ (r₀m q) = -q := by
    simpa only [r₀m] using hnegT.eventually hr₀pRight
  have hr₁mRight : ∀ᶠ q in nhds 0, s₁ (r₁m q) = -q := by
    simpa only [r₁m] using hnegT.eventually hr₁pRight
  have harRight : ∀ᶠ q in nhds 0, phiA (ar q) = q ^ 2 := by
    simpa only [ar] using hsqT.eventually haInvRight
  have hbrRight : ∀ᶠ q in nhds 0, phiB (br q) = q ^ 2 := by
    simpa only [br] using hsqT.eventually hbInvRight
  have hr₀pSq := hr₀pT.eventually hs₀sq
  have hr₀mSq := hr₀mT.eventually hs₀sq
  have hr₁pSq := hr₁pT.eventually hs₁sq
  have hr₁mSq := hr₁mT.eventually hs₁sq
  have hrootEvals : ∀ᶠ q in nhds 0,
      ∀ i : Fin 6, (D + C (C₀ - q ^ 2)).eval (root q i) = 0 := by
    filter_upwards [hr₀pRight, hr₀mRight, hr₁pRight, hr₁mRight,
      harRight, hbrRight, hr₀pSq, hr₀mSq, hr₁pSq, hr₁mSq] with
      q h0p h0m h1p h1m ha hb h0ps h0ms h1ps h1ms
    intro i
    fin_cases i
    · simp [root]
      have he : D.eval (r₀p q) = D.eval r₀ + s₀ (r₀p q) ^ 2 := by
        linarith
      rw [he, hD₀, h0p]
      ring
    · simp [root]
      have he : D.eval (r₀m q) = D.eval r₀ + s₀ (r₀m q) ^ 2 := by
        linarith
      rw [he, hD₀, h0m]
      ring
    · simp [root]
      have he : D.eval (r₁p q) = D.eval r₁ + s₁ (r₁p q) ^ 2 := by
        linarith
      rw [he, hD₁, h1p]
      ring
    · simp [root]
      have he : D.eval (r₁m q) = D.eval r₁ + s₁ (r₁m q) ^ 2 := by
        linarith
      rw [he, hD₁, h1m]
      ring
    · simp [root]
      dsimp only [phiA] at ha
      linarith
    · simp [root]
      dsimp only [phiB] at hb
      linarith
  have hr₀pm : ∀ᶠ q in nhds 0, q ≠ 0 → r₀p q ≠ r₀m q := by
    filter_upwards [hr₀pRight, hr₀mRight] with q hp hm hq heq
    have := congrArg s₀ heq
    rw [hp, hm] at this
    have hzero : q = 0 := by linarith
    exact hq hzero
  have hr₁pm : ∀ᶠ q in nhds 0, q ≠ 0 → r₁p q ≠ r₁m q := by
    filter_upwards [hr₁pRight, hr₁mRight] with q hp hm hq heq
    have := congrArg s₁ heq
    rw [hp, hm] at this
    have hzero : q = 0 := by linarith
    exact hq hzero
  have h02 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₁pT hr₀r₁
  have h03 := eventually_ne_of_tendsto_nhds_ne hr₀pT hr₁mT hr₀r₁
  have h12 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₁pT hr₀r₁
  have h13 := eventually_ne_of_tendsto_nhds_ne hr₀mT hr₁mT hr₀r₁
  have h04 := eventually_ne_of_tendsto_nhds_ne hr₀pT harT hr₀a
  have h14 := eventually_ne_of_tendsto_nhds_ne hr₀mT harT hr₀a
  have h05 := eventually_ne_of_tendsto_nhds_ne hr₀pT hbrT hr₀b
  have h15 := eventually_ne_of_tendsto_nhds_ne hr₀mT hbrT hr₀b
  have h24 := eventually_ne_of_tendsto_nhds_ne hr₁pT harT hr₁a
  have h34 := eventually_ne_of_tendsto_nhds_ne hr₁mT harT hr₁a
  have h25 := eventually_ne_of_tendsto_nhds_ne hr₁pT hbrT hr₁b
  have h35 := eventually_ne_of_tendsto_nhds_ne hr₁mT hbrT hr₁b
  have h45 := eventually_ne_of_tendsto_nhds_ne harT hbrT hab
  have hinjective : ∀ᶠ q in nhds 0,
      q ≠ 0 → Function.Injective (root q) := by
    filter_upwards [hr₀pm, hr₁pm, h02, h03, h12, h13, h04, h14,
      h05, h15, h24, h34, h25, h35, h45] with
      q h01 h23 h02q h03q h12q h13q h04q h14q h05q h15q h24q h34q
        h25q h35q h45q
    intro hq i j hij
    fin_cases i <;> fin_cases j <;> simp_all [root]
  have hfixedProduct : ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i)) := by
    filter_upwards [hrootEvals, hinjective] with q heval hinj
    by_cases hq : q = 0
    · subst q
      calc
        D + C (C₀ - 0 ^ 2) = D + C C₀ := by norm_num
        _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
            ((X - C a) * (X - C b)) := hbaseFactor
        _ = ∏ i : Fin 6, (X - C (root 0 i)) := by
          simp [root, r₀m, r₁m, ar, br, hr₀p0, hr₁p0,
            haInv0, hbInv0, Fin.prod_univ_succ]
          ring
    · have hconst : (C (C₀ - q ^ 2)).natDegree < 6 := by
        rw [natDegree_C]
        norm_num
      exact monicSextic_eq_prod_X_sub_C_of_injective_roots
        (hD.add_right hconst) (root q) (hinj hq) (heval)
  have hr₀pDerivNe : deriv r₀p 0 ≠ 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := r₀)
      hs₀A.differentiableAt.hasDerivAt
        hr₀pA.differentiableAt.hasDerivAt hr₀p0.symm
    have heq : (fun q : ℝ ↦ q) =ᶠ[nhds 0]
        (fun q ↦ s₀ (r₀p q)) := by
      filter_upwards [hr₀pRight] with q hq
      exact hq.symm
    have honeRaw := (hcomp.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
    have hone : deriv s₀ r₀ * deriv r₀p 0 = 1 := by
      simpa only [smul_eq_mul, mul_comm] using honeRaw
    exact fun hz ↦ by simp [hz] at hone
  have hr₁pDerivNe : deriv r₁p 0 ≠ 0 := by
    have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := r₁)
      hs₁A.differentiableAt.hasDerivAt
        hr₁pA.differentiableAt.hasDerivAt hr₁p0.symm
    have heq : (fun q : ℝ ↦ q) =ᶠ[nhds 0]
        (fun q ↦ s₁ (r₁p q)) := by
      filter_upwards [hr₁pRight] with q hq
      exact hq.symm
    have honeRaw := (hcomp.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ)))
    have hone : deriv s₁ r₁ * deriv r₁p 0 = 1 := by
      simpa only [smul_eq_mul, mul_comm] using honeRaw
    exact fun hz ↦ by simp [hz] at hone
  have hr₀mDeriv : deriv r₀m 0 = -deriv r₀p 0 := by
    have hraw :=
      HasDerivAt.scomp_of_eq (𝕜 := ℝ)
        (x := (0 : ℝ)) (y := (0 : ℝ))
        hr₀pA.differentiableAt.hasDerivAt
          (hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)) (by norm_num)
    have heq : (fun q : ℝ ↦ r₀p (-q)) =ᶠ[nhds 0]
        (r₀p ∘ fun q : ℝ ↦ -q) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [r₀m, neg_smul, one_smul] using
      (hraw.congr_of_eventuallyEq heq).deriv
  have hr₁mDeriv : deriv r₁m 0 = -deriv r₁p 0 := by
    have hraw :=
      HasDerivAt.scomp_of_eq (𝕜 := ℝ)
        (x := (0 : ℝ)) (y := (0 : ℝ))
        hr₁pA.differentiableAt.hasDerivAt
          (hasDerivAt_neg (𝕜 := ℝ) (0 : ℝ)) (by norm_num)
    have heq : (fun q : ℝ ↦ r₁p (-q)) =ᶠ[nhds 0]
        (r₁p ∘ fun q : ℝ ↦ -q) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [r₁m, neg_smul, one_smul] using
      (hraw.congr_of_eventuallyEq heq).deriv
  have hsqDeriv : HasDerivAt (fun q : ℝ ↦ q ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have harDeriv : deriv ar 0 = 0 := by
    have hraw := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := (0 : ℝ))
      haInvA.differentiableAt.hasDerivAt hsqDeriv (by norm_num)
    have heq : (fun q : ℝ ↦ aInv (q ^ 2)) =ᶠ[nhds 0]
        (aInv ∘ fun q : ℝ ↦ q ^ 2) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [ar, zero_smul] using (hraw.congr_of_eventuallyEq heq).deriv
  have hbrDeriv : deriv br 0 = 0 := by
    have hraw := HasDerivAt.scomp_of_eq (𝕜 := ℝ)
      (x := (0 : ℝ)) (y := (0 : ℝ))
      hbInvA.differentiableAt.hasDerivAt hsqDeriv (by norm_num)
    have heq : (fun q : ℝ ↦ bInv (q ^ 2)) =ᶠ[nhds 0]
        (bInv ∘ fun q : ℝ ↦ q ^ 2) := Filter.Eventually.of_forall fun _ ↦ rfl
    simpa only [br, zero_smul] using (hraw.congr_of_eventuallyEq heq).deriv
  refine ⟨⟨root, ?_, ?_, ?_, ?_, ?_, ?_, hinjective, hfixedProduct⟩⟩
  · intro i
    fin_cases i
    · exact hr₀pA
    · exact hr₀mA
    · exact hr₁pA
    · exact hr₁mA
    · exact harA
    · exact hbrA
  · funext i
    fin_cases i <;> simp [root, r₀m, r₁m, ar, br, hr₀p0,
      hr₁p0, haInv0, hbInv0]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change deriv r₀p 0 ≠ 0
      exact hr₀pDerivNe
    · change deriv r₀m 0 = -deriv r₀p 0
      exact hr₀mDeriv
    · change deriv r₁p 0 ≠ 0
      exact hr₁pDerivNe
    · change deriv r₁m 0 = -deriv r₁p 0
      exact hr₁mDeriv
  · constructor
    · change deriv ar 0 = 0
      exact harDeriv
    · change deriv br 0 = 0
      exact hbrDeriv
  · intro q
    constructor <;> simp [root, r₀m, r₁m]
  · intro q
    constructor <;> simp [root, ar, br]

end

end ProofProject
