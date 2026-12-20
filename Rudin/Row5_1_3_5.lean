/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_5 : Pattern := ⟨1,3,5,by decide,by decide,by decide⟩

theorem ready1_3_5 : c1_3_5.Ready 53 :=
  c1_3_5.fastReady_sound (d:=15) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_3_5x1_5 : Row.Valid 6 26 ⟨1,3,5⟩ :=
  Row.certify (d:=1) ready1_3_5 (by decide +kernel) (by decide) (by decide)

theorem row1_3_5x2_5 : Row.Valid 7 26 ⟨2,6,10⟩ :=
  Row.certify (d:=2) ready1_3_5 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
