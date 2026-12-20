/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_10_17 : Pattern := ⟨5,10,17,by decide,by decide,by decide⟩

theorem ready5_10_17 : c5_10_17.Ready 47 :=
  c5_10_17.fastReady_sound (d:=170) (g:=1) (j:=2) (L:=3) (mods:=[7, 3, 8, 9, 17, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_10_17x1_5 : Row.Valid 7 26 ⟨5,10,17⟩ :=
  Row.certify (d:=1) ready5_10_17 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
