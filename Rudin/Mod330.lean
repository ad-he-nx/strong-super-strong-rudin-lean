/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ShortModuli

@[expose] public section


namespace Rudin.Opposite
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem mod330 : atModulus 330 = true := by decide +kernel

end Rudin.Opposite
