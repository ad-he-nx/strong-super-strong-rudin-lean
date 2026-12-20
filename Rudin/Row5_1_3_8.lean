/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_8 : Pattern := ⟨1,3,8,by decide,by decide,by decide⟩

theorem ready1_3_8 : c1_3_8.Ready 58 :=
  c1_3_8.fastReady_sound (d:=6) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_8x1_5 : Row.Valid 5 22 ⟨1,3,8⟩ :=
  Row.certify (d:=1) ready1_3_8 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
