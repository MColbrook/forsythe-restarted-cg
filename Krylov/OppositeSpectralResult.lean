module
public import Krylov.OppositeSpectralContract
public import Krylov.OppositePairs
@[expose] public section
namespace ForsytheKrylov.Opposite
theorem pairedWeights : OppositeSpectralContract.PairedWeights := by
  rintro ι _ s a y p x ⟨h1,hm,hp,hs⟩ he
  obtain ⟨e,u,hsq,r,hr,hh⟩ := reduced_orbit (a := a) (p := p) ⟨h1,hm,hp,hs⟩ he
  exact ⟨e,u,hsq,⟨r.unit,r.minimum,r.positive,r.step⟩,hr,hh⟩
end ForsytheKrylov.Opposite
