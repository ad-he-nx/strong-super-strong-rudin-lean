/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_10 : Pattern := ⟨1,5,10,by decide,by decide,by decide⟩

theorem ready1_5_10 : c1_5_10.Ready 55 :=
  c1_5_10.fastReady_sound (d:=2) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_5_10x1_5 : Row.Valid 7 26 ⟨1,5,10⟩ :=
  Row.certify (d:=1) ready1_5_10 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
