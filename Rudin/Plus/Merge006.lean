module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge006.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group097
public import Rudin.Plus.Group098
public import Rudin.Plus.Group099
public import Rudin.Plus.Group100
public import Rudin.Plus.Group101
public import Rudin.Plus.Group102
public import Rudin.Plus.Group103
public import Rudin.Plus.Group104
public import Rudin.Plus.Group105
public import Rudin.Plus.Group106
public import Rudin.Plus.Group107
public import Rudin.Plus.Group108
public import Rudin.Plus.Group109
public import Rudin.Plus.Group110
public import Rudin.Plus.Group111
public import Rudin.Plus.Group112

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster006 : List (ℕ × ℕ × ℕ) :=
  [(2,5,10),
    (2,5,11),
    (2,5,12),
    (2,5,13),
    (2,5,15),
    (2,5,16),
    (2,5,17),
    (2,5,18),
    (2,5,19),
    (2,5,21),
    (2,5,23),
    (2,5,24),
    (2,5,25),
    (2,5,27),
    (2,5,28),
    (2,5,29),
    (2,5,30),
    (2,5,32),
    (2,5,33),
    (2,5,34),
    (2,5,37),
    (2,5,38),
    (2,5,39),
    (2,6,9),
    (2,6,11),
    (2,6,15),
    (2,6,17),
    (2,6,21),
    (2,6,25),
    (2,6,27),
    (2,6,31),
    (2,6,35),
    (2,6,37),
    (2,7,10),
    (2,7,11),
    (2,7,14),
    (2,7,15),
    (2,7,16),
    (2,7,18),
    (2,7,20),
    (2,7,23),
    (2,7,24),
    (2,7,25),
    (2,7,27),
    (2,7,31),
    (2,7,32),
    (2,7,34),
    (2,7,36),
    (2,7,37),
    (2,8,15),
    (2,8,17),
    (2,8,21),
    (2,8,23),
    (2,8,27),
    (2,8,29),
    (2,8,35),
    (2,8,39),
    (2,9,12),
    (2,9,13),
    (2,9,14),
    (2,9,15),
    (2,9,17),
    (2,9,18),
    (2,9,19),
    (2,9,23),
    (2,9,25),
    (2,9,26),
    (2,9,28),
    (2,9,29),
    (2,9,30),
    (2,9,31),
    (2,9,32),
    (2,9,36),
    (2,9,37),
    (2,10,15),
    (2,10,23),
    (2,10,25),
    (2,10,27),
    (2,10,29),
    (2,10,33),
    (2,11,14),
    (2,11,16),
    (2,11,18)]

theorem clear006 : TableClear roster006 :=
  ⟨RudinSmall.Plus.Early.core0449,
    RudinSmall.Plus.Early.core0450,
    RudinSmall.Plus.Early.core0451,
    RudinSmall.Plus.Early.core0452,
    RudinSmall.Plus.Early.core0453,
    RudinSmall.Plus.Early.core0454,
    RudinSmall.Plus.Early.core0455,
    RudinSmall.Plus.Early.core0456,
    RudinSmall.Plus.Early.core0457,
    RudinSmall.Plus.Early.core0458,
    RudinSmall.Plus.Early.core0459,
    RudinSmall.Plus.Early.core0460,
    RudinSmall.Plus.Early.core0461,
    RudinSmall.Plus.Early.core0462,
    RudinSmall.Plus.Early.core0463,
    RudinSmall.Plus.Early.core0464,
    RudinSmall.Plus.Early.core0465,
    RudinSmall.Plus.Early.core0466,
    RudinSmall.Plus.Early.core0467,
    RudinSmall.Plus.Early.core0468,
    RudinSmall.Plus.Early.core0469,
    RudinSmall.Plus.Early.core0470,
    RudinSmall.Plus.Early.core0471,
    RudinSmall.Plus.Early.core0472,
    RudinSmall.Plus.Early.core0473,
    RudinSmall.Plus.Early.core0474,
    RudinSmall.Plus.Early.core0475,
    RudinSmall.Plus.Early.core0476,
    RudinSmall.Plus.Early.core0477,
    RudinSmall.Plus.Early.core0478,
    RudinSmall.Plus.Early.core0479,
    RudinSmall.Plus.Early.core0480,
    RudinSmall.Plus.Early.core0481,
    RudinSmall.Plus.Early.core0482,
    RudinSmall.Plus.Early.core0483,
    RudinSmall.Plus.Early.core0484,
    RudinSmall.Plus.Early.core0485,
    RudinSmall.Plus.Early.core0486,
    RudinSmall.Plus.Early.core0487,
    RudinSmall.Plus.Early.core0488,
    RudinSmall.Plus.Early.core0489,
    RudinSmall.Plus.Early.core0490,
    RudinSmall.Plus.Early.core0491,
    RudinSmall.Plus.Early.core0492,
    RudinSmall.Plus.Early.core0493,
    RudinSmall.Plus.Early.core0494,
    RudinSmall.Plus.Early.core0495,
    RudinSmall.Plus.Early.core0496,
    RudinSmall.Plus.Early.core0497,
    RudinSmall.Plus.Early.core0498,
    RudinSmall.Plus.Early.core0499,
    RudinSmall.Plus.Early.core0500,
    RudinSmall.Plus.Early.core0501,
    RudinSmall.Plus.Early.core0502,
    RudinSmall.Plus.Early.core0503,
    RudinSmall.Plus.Early.core0504,
    RudinSmall.Plus.Early.core0505,
    RudinSmall.Plus.Early.core0506,
    RudinSmall.Plus.Early.core0507,
    RudinSmall.Plus.Early.core0508,
    RudinSmall.Plus.Early.core0509,
    RudinSmall.Plus.Early.core0510,
    RudinSmall.Plus.Early.core0511,
    RudinSmall.Plus.Early.core0512,
    RudinSmall.Plus.Early.core0513,
    RudinSmall.Plus.Early.core0514,
    RudinSmall.Plus.Early.core0515,
    RudinSmall.Plus.Early.core0516,
    RudinSmall.Plus.Early.core0517,
    RudinSmall.Plus.Early.core0518,
    RudinSmall.Plus.Early.core0519,
    RudinSmall.Plus.Early.core0520,
    RudinSmall.Plus.Early.core0521,
    RudinSmall.Plus.Early.core0522,
    RudinSmall.Plus.Early.core0523,
    RudinSmall.Plus.Early.core0524,
    RudinSmall.Plus.Early.core0525,
    RudinSmall.Plus.Early.core0526,
    RudinSmall.Plus.Early.core0527,
    RudinSmall.Plus.Early.core0528,
    RudinSmall.Plus.Early.core0529,
    RudinSmall.Plus.Early.core0530,
    RudinSmall.Plus.Early.core0531, True.intro⟩

theorem packed006 : PackedOK (tableBits roster006) :=
  TableClear.packed clear006


end RudinSmall.Plus.Dual
