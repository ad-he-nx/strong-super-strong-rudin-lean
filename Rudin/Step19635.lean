/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Stencil

@[expose] public section


namespace Rudin.Stencil

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def st19635 : List Mask := [
  ⟨13,8,0x161b,0x13ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e54f2a7953ca9e5⟩,
  ⟨19,12,0x30af3,0xf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d9ea1b3d4367a86cf50d⟩,
  ⟨23,13,0x5335f,0xaf85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f0a66be14cd7c299af85335f⟩,
  ⟨29,15,0x13d122f3,0x185dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d6176e86b0bb743585dba1ac2edd0d⟩,
  ⟨31,13,0x121d47b7,0x4ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849dbc57093b78ae1276f15c24ede2b849⟩,
  ⟨37,3,0x165e211e9b,0xdd978847a6ecbc423d3765e211e9bb2f108f4dd978847a6ecbc423d3765e211e9bb2f108f4dd978847a6ecbc423d3765e211e9b⟩]

theorem step19635 : run 19635 st19635 = true := by decide +kernel

end Rudin.Stencil
