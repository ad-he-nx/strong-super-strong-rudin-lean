/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_16 : Pattern := ⟨1,2,16,by decide,by decide,by decide⟩

theorem ready1_2_16 : c1_2_16.Ready 39 :=
  c1_2_16.fastReady_sound (d:=2) (g:=4) (j:=2) (L:=3) (mods:=[5, 8, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_16x1_5 : Row.Valid 7 26 ⟨1,2,16⟩ :=
  Row.certify (d:=1) ready1_2_16 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
