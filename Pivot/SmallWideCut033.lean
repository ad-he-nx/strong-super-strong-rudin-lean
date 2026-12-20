module

public import Pivot.SmallWideNumber

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem branch52 : scan bans 97 3 false [12, 6, 0] 9381685081117600310552877935 = true := by decide +kernel

theorem branch229 : scan bans 103 4 false [15, 4, 2, 0] 77975860008897537393033215 = true := by decide +kernel

theorem branch71 : scan bans 95 4 false [18, 11, 5, 0] 605016312129525873901567 = true := by decide +kernel

end RudinSmall.Dual
