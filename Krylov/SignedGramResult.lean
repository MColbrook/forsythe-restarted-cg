module
public import Krylov.SignedGramContract
public import Krylov.MixedUnrestrictedGram
@[expose] public section
namespace KrylovAnalysis.Signed
theorem signedPhaseGram : KrylovTheorems.SignedPhaseGram :=
  fun _ x hx a c hc P Q hm hd hl ha => phaseGram x hx a c hc P Q hm hd hl ha
end KrylovAnalysis.Signed
