module
public import Krylov.HermitianGradeContract
public import Krylov.HermitianDual
public import Krylov.HermitianMinimal

@[expose] public section
noncomputable section
namespace ForsytheKrylov.Hermitian

theorem signedAngles : HermitianGradeContract.SignedAngles := by
  rintro ι _ s x y p ⟨h1,hm,hp,hs⟩
  let r : SignedRun s x y p := ⟨h1,hm,hp,hs⟩
  exact ⟨r.angle,r.two_step_dist⟩

theorem minimalSupportParity : HermitianGradeContract.MinimalSupportParity := by
  rintro ι _ s x y p hx hx0 ⟨h1,hm,hp,hs⟩ hmin
  exact minimal_support_parity hx hx0 ⟨h1,hm,hp,hs⟩ hmin

theorem reciprocalTransport : HermitianGradeContract.ReciprocalTransport := by
  intro ι _ s x w p hx hx0 hd hw hm
  dsimp only
  intro hp hs
  exact reciprocal_dual_orbit hx hx0 hd hw hm hp hs

end ForsytheKrylov.Hermitian
