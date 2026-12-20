/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_7_11 : Pattern := ⟨2,7,11,by decide,by decide,by decide⟩

theorem ready2_7_11 : c2_7_11.Ready 54 :=
  c2_7_11.fastReady_sound (d:=77) (g:=1) (j:=2) (L:=3) (mods:=[3, 7, 8, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_7_11x1_5 : Row.Valid 7 26 ⟨2,7,11⟩ :=
  Row.certify (d:=1) ready2_7_11 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
