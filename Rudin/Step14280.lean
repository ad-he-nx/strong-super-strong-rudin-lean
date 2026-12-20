/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st14280 : List Mask := [
  ⟨11,6,0x23b,0xb716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5b8b716e2dc5⟩,
  ⟨13,11,0x161b,0x13ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e5⟩,
  ⟨19,7,0x30af3,0xaf3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3⟩,
  ⟨23,15,0x5335f,0x50facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1⟩,
  ⟨29,17,0x13d122f3,0x185dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d⟩,
  ⟨31,14,0x121d47b7,0xb921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7⟩,
  ⟨37,18,0x165e211e9b,0x32a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee1654d0ef70b2a6877b8595343bdc2ca9a1dee165⟩]

theorem step14280 : run 14280 st14280 = true := by decide +kernel

end Rudin.Stencil
