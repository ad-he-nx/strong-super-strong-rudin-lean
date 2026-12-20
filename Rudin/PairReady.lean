/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FifthProof
public import Rudin.Example124

@[expose] public section


namespace Rudin.Elliptic

def e125 : Pattern := ⟨1,2,5,by decide,by decide,by decide⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ready124 : e124.Ready 56 :=
  ⟨group124,by decide,by decide +kernel,parent124,3,by decide +kernel⟩

theorem ready125 : e125.Ready 72 :=
  e125.prepared_sound (mods:=[3,8]) (j:=1) (L:=3) (by decide +kernel)

end Rudin.Elliptic
