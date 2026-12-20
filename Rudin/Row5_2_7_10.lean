/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_7_10 : Pattern := ⟨2,7,10,by decide,by decide,by decide⟩

theorem ready2_7_10 : c2_7_10.Ready 60 :=
  c2_7_10.fastReady_sound (d:=70) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_7_10x1_5 : Row.Valid 7 26 ⟨2,7,10⟩ :=
  Row.certify (d:=1) ready2_7_10 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
