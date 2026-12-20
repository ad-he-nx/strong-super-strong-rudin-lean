/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st9240 : List Mask := [
  ⟨13,4,0x161b,0x2c3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761bb0dd86ec3761b⟩,
  ⟨17,2,0x1a317,0x3e8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317d18be8c5f462fa317⟩,
  ⟨19,16,0x30af3,0xaf3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3615e6c2bcd8579b0af3⟩,
  ⟨23,19,0x5335f,0x50facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1f59943eb3287d6650facca1⟩,
  ⟨29,21,0x13d122f3,0x185dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d⟩,
  ⟨31,16,0x121d47b7,0xb921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7243a8f6e48751edc90ea3db921d47b7⟩,
  ⟨37,11,0x165e211e9b,0xdd978847a6ecbc423d3765e211e9bb2f108f4dd978847a6ecbc423d3765e211e9bb2f108f4dd978847a6ecbc423d3765e211e9b⟩]

theorem step9240 : run 9240 st9240 = true := by decide +kernel

end Rudin.Stencil
