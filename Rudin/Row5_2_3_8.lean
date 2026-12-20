/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_8 : Pattern := ⟨2,3,8,by decide,by decide,by decide⟩

theorem ready2_3_8 : c2_3_8.Ready 54 :=
  c2_3_8.fastReady_sound (d:=6) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_8x1_5 : Row.Valid 7 26 ⟨2,3,8⟩ :=
  Row.certify (d:=1) ready2_3_8 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
