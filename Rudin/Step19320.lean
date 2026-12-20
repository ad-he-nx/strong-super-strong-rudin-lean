/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st19320 : List Mask := [
  ⟨11,3,0x23b,0x68ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b4768ed1da3b⟩,
  ⟨13,7,0x161b,0x13ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e5⟩,
  ⟨17,15,0x1a317,0x3e8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317⟩,
  ⟨19,6,0x30af3,0xaf3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3⟩,
  ⟨29,5,0x13d122f3,0x27a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f39e89179cf448bce7a245e73d122f3⟩,
  ⟨31,9,0x121d47b7,0xb921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7⟩,
  ⟨37,31,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩]

theorem step19320 : run 19320 st19320 = true := by decide +kernel

end Rudin.Stencil
