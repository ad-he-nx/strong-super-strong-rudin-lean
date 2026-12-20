/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_13 : Pattern := ⟨2,5,13,by decide,by decide,by decide⟩

theorem ready2_5_13 : c2_5_13.Ready 49 :=
  c2_5_13.fastReady_sound (d:=65) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_5_13x1_5 : Row.Valid 7 26 ⟨2,5,13⟩ :=
  Row.certify (d:=1) ready2_5_13 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
