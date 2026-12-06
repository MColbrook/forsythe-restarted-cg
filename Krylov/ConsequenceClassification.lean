module
public import Krylov.MixedPhysicalSelection
public import Krylov.SignedRecoveryCrossing
public import Krylov.HermitianThreeResult
@[expose] public section
noncomputable section
namespace ForsytheKrylov
open KrylovAnalysis.Mixed.Elevation

theorem indefinite_all_degrees (s : ℕ) (hs : 4 ≤ s) : Nonempty (MixedRealization.SpectralData s) := by
  let m := s-4
  let p := fun j : Fin m => (2*(j.val : ℝ)+1)
  let r := fun j : Fin m => (2*(j.val : ℝ)+2)
  have pp (j : Fin m) : 0<p j := by dsimp [p]; positivity
  have pr (j : Fin m) : p j<r j := by dsimp [p,r]; linarith
  have gap (i j : Fin m) (ij : i<j) : r i<p j := by
    have h : (i.val : ℝ)+1≤(j.val : ℝ) := by exact_mod_cast (show i.val+1≤j.val from ij)
    dsimp [r,p]
    linarith
  obtain ⟨B,L,Z,A,e,q,sel⟩ := select_positive p r pp pr gap
  have witness := spectral_at_crossing p r B L Z A e q (fun j => (pp j).ne') (fun j => ((pp j).trans (pr j)).ne') sel
  have dim : 4+m=s := by dsimp [m]; omega
  exact dim ▸ witness

theorem leastDimensionClassification : ClassificationTarget.LeastDimensionClassification :=
  Hermitian.of_mixed indefinite_all_degrees

#print axioms leastDimensionClassification
end ForsytheKrylov
