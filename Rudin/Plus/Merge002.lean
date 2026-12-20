module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge002.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group033
public import Rudin.Plus.Group034
public import Rudin.Plus.Group035
public import Rudin.Plus.Group036
public import Rudin.Plus.Group037
public import Rudin.Plus.Group038
public import Rudin.Plus.Group039
public import Rudin.Plus.Group040
public import Rudin.Plus.Group041
public import Rudin.Plus.Group042
public import Rudin.Plus.Group043
public import Rudin.Plus.Group044
public import Rudin.Plus.Group045
public import Rudin.Plus.Group046
public import Rudin.Plus.Group047
public import Rudin.Plus.Group048

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster002 : List (ℕ × ℕ × ℕ) :=
  [(1,6,10),
    (1,6,12),
    (1,6,13),
    (1,6,15),
    (1,6,16),
    (1,6,17),
    (1,6,18),
    (1,6,19),
    (1,6,22),
    (1,6,25),
    (1,6,26),
    (1,6,27),
    (1,6,29),
    (1,6,30),
    (1,6,31),
    (1,6,33),
    (1,6,37),
    (1,6,38),
    (1,6,40),
    (1,7,9),
    (1,7,10),
    (1,7,11),
    (1,7,12),
    (1,7,14),
    (1,7,15),
    (1,7,16),
    (1,7,17),
    (1,7,18),
    (1,7,21),
    (1,7,23),
    (1,7,25),
    (1,7,28),
    (1,7,30),
    (1,7,33),
    (1,7,36),
    (1,7,37),
    (1,7,38),
    (1,7,39),
    (1,8,10),
    (1,8,11),
    (1,8,12),
    (1,8,13),
    (1,8,14),
    (1,8,15),
    (1,8,17),
    (1,8,18),
    (1,8,19),
    (1,8,21),
    (1,8,22),
    (1,8,23),
    (1,8,25),
    (1,8,26),
    (1,8,27),
    (1,8,28),
    (1,8,34),
    (1,8,35),
    (1,8,36),
    (1,8,37),
    (1,9,11),
    (1,9,12),
    (1,9,13)]

theorem clear002 : TableClear roster002 :=
  ⟨RudinSmall.Plus.Early.core0097,
    RudinSmall.Plus.Early.core0098,
    RudinSmall.Plus.Early.core0099,
    RudinSmall.Plus.Early.core0100,
    RudinSmall.Plus.Early.core0101,
    RudinSmall.Plus.Early.core0102,
    RudinSmall.Plus.Early.core0103,
    RudinSmall.Plus.Early.core0104,
    RudinSmall.Plus.Early.core0105,
    RudinSmall.Plus.Early.core0106,
    RudinSmall.Plus.Early.core0107,
    RudinSmall.Plus.Early.core0108,
    RudinSmall.Plus.Early.core0109,
    RudinSmall.Plus.Early.core0110,
    RudinSmall.Plus.Early.core0111,
    RudinSmall.Plus.Early.core0112,
    RudinSmall.Plus.Early.core0113,
    RudinSmall.Plus.Early.core0114,
    RudinSmall.Plus.Early.core0115,
    RudinSmall.Plus.Early.core0116,
    RudinSmall.Plus.Early.core0117,
    RudinSmall.Plus.Early.core0118,
    RudinSmall.Plus.Early.core0119,
    RudinSmall.Plus.Early.core0120,
    RudinSmall.Plus.Early.core0121,
    RudinSmall.Plus.Early.core0122,
    RudinSmall.Plus.Early.core0123,
    RudinSmall.Plus.Early.core0124,
    RudinSmall.Plus.Early.core0125,
    RudinSmall.Plus.Early.core0126,
    RudinSmall.Plus.Early.core0127,
    RudinSmall.Plus.Early.core0128,
    RudinSmall.Plus.Early.core0129,
    RudinSmall.Plus.Early.core0130,
    RudinSmall.Plus.Early.core0131,
    RudinSmall.Plus.Early.core0132,
    RudinSmall.Plus.Early.core0133,
    RudinSmall.Plus.Early.core0134,
    RudinSmall.Plus.Early.core0135,
    RudinSmall.Plus.Early.core0136,
    RudinSmall.Plus.Early.core0137,
    RudinSmall.Plus.Early.core0138,
    RudinSmall.Plus.Early.core0139,
    RudinSmall.Plus.Early.core0140,
    RudinSmall.Plus.Early.core0141,
    RudinSmall.Plus.Early.core0142,
    RudinSmall.Plus.Early.core0143,
    RudinSmall.Plus.Early.core0144,
    RudinSmall.Plus.Early.core0145,
    RudinSmall.Plus.Early.core0146,
    RudinSmall.Plus.Early.core0147,
    RudinSmall.Plus.Early.core0148,
    RudinSmall.Plus.Early.core0149,
    RudinSmall.Plus.Early.core0150,
    RudinSmall.Plus.Early.core0151,
    RudinSmall.Plus.Early.core0152,
    RudinSmall.Plus.Early.core0153,
    RudinSmall.Plus.Early.core0154,
    RudinSmall.Plus.Early.core0155,
    RudinSmall.Plus.Early.core0156,
    RudinSmall.Plus.Early.core0157, True.intro⟩

theorem packed002 : PackedOK (tableBits roster002) :=
  TableClear.packed clear002


end RudinSmall.Plus.Dual
