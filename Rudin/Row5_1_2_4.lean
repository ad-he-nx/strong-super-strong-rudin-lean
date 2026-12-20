/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_4 : Pattern := ⟨1,2,4,by decide,by decide,by decide⟩

theorem ready1_2_4 : c1_2_4.Ready 56 :=
  c1_2_4.fastReady_sound (d:=2) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_4x2_5 : Row.Valid 5 26 ⟨2,4,8⟩ :=
  Row.certify (d:=2) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x3_5 : Row.Valid 5 26 ⟨3,6,12⟩ :=
  Row.certify (d:=3) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x4_5 : Row.Valid 8 26 ⟨4,8,16⟩ :=
  Row.certify (d:=4) ready1_2_4 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
