module
public import Krylov.HermitianOneLimit
public import Krylov.HermitianOneContract

@[expose] public section
noncomputable section
namespace ForsytheKrylov.Hermitian

theorem oneStep : HermitianOneContract.OneStep := by
  intro ι _ x hx h0 y p
  dsimp only
  intro hu hm hp hs
  have run : SignedRun 1 x y p :=
    ⟨hu,fun k => ⟨⟨(hm k).1,(hm k).2.1⟩,fun q hq => (hm k).2.2 q hq.1 hq.2⟩,hp,hs⟩
  exact one_parity_and_pair hx h0 run

end ForsytheKrylov.Hermitian
