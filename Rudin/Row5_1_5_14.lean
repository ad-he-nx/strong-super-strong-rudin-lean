/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_14 : Pattern := ⟨1,5,14,by decide,by decide,by decide⟩

theorem ready1_5_14 : c1_5_14.Ready 49 :=
  c1_5_14.fastReady_sound (d:=70) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_5_14x1_5 : Row.Valid 7 26 ⟨1,5,14⟩ :=
  Row.certify (d:=1) ready1_5_14 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
