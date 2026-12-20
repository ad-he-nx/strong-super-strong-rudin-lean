/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_8 : Pattern := ⟨1,6,8,by decide,by decide,by decide⟩

theorem ready1_6_8 : c1_6_8.Ready 49 :=
  c1_6_8.fastReady_sound (d:=3) (g:=4) (j:=2) (L:=3) (mods:=[8, 5, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_6_8x1_5 : Row.Valid 7 26 ⟨1,6,8⟩ :=
  Row.certify (d:=1) ready1_6_8 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
