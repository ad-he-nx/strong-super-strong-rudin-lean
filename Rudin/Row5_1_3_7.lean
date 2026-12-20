/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_7 : Pattern := ⟨1,3,7,by decide,by decide,by decide⟩

theorem ready1_3_7 : c1_3_7.Ready 58 :=
  c1_3_7.fastReady_sound (d:=21) (g:=1) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_7x1_5 : Row.Valid 7 26 ⟨1,3,7⟩ :=
  Row.certify (d:=1) ready1_3_7 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
