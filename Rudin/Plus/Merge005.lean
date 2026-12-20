module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge005.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group081
public import Rudin.Plus.Group082
public import Rudin.Plus.Group083
public import Rudin.Plus.Group084
public import Rudin.Plus.Group085
public import Rudin.Plus.Group086
public import Rudin.Plus.Group087
public import Rudin.Plus.Group088
public import Rudin.Plus.Group089
public import Rudin.Plus.Group090
public import Rudin.Plus.Group091
public import Rudin.Plus.Group092
public import Rudin.Plus.Group093
public import Rudin.Plus.Group094
public import Rudin.Plus.Group095
public import Rudin.Plus.Group096

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster005 : List (ℕ × ℕ × ℕ) :=
  [(1,26,35),
    (1,27,29),
    (1,27,31),
    (1,27,32),
    (1,27,35),
    (1,27,36),
    (1,27,39),
    (1,28,30),
    (1,28,31),
    (1,28,32),
    (1,28,33),
    (1,28,34),
    (1,28,36),
    (1,29,33),
    (1,29,35),
    (1,29,36),
    (1,29,37),
    (1,29,38),
    (1,29,39),
    (1,30,32),
    (1,30,33),
    (1,30,36),
    (1,30,37),
    (1,30,38),
    (1,30,39),
    (1,31,36),
    (1,31,39),
    (1,32,37),
    (1,32,38),
    (1,32,39),
    (1,33,35),
    (1,33,36),
    (1,33,39),
    (1,34,36),
    (1,34,37),
    (1,35,37),
    (1,35,39),
    (1,36,38),
    (1,37,39),
    (2,3,6),
    (2,3,7),
    (2,3,8),
    (2,3,9),
    (2,3,10),
    (2,3,11),
    (2,3,12),
    (2,3,13),
    (2,3,14),
    (2,3,15),
    (2,3,16),
    (2,3,17),
    (2,3,18),
    (2,3,20),
    (2,3,23),
    (2,3,27),
    (2,3,29),
    (2,3,30),
    (2,3,31),
    (2,3,32),
    (2,3,33),
    (2,3,35),
    (2,4,7),
    (2,4,9),
    (2,4,13),
    (2,4,17),
    (2,4,21),
    (2,4,27),
    (2,4,29),
    (2,4,31),
    (2,4,33),
    (2,4,35),
    (2,4,39),
    (2,5,8),
    (2,5,9)]

theorem clear005 : TableClear roster005 :=
  ⟨RudinSmall.Plus.Early.core0375,
    RudinSmall.Plus.Early.core0376,
    RudinSmall.Plus.Early.core0377,
    RudinSmall.Plus.Early.core0378,
    RudinSmall.Plus.Early.core0379,
    RudinSmall.Plus.Early.core0380,
    RudinSmall.Plus.Early.core0381,
    RudinSmall.Plus.Early.core0382,
    RudinSmall.Plus.Early.core0383,
    RudinSmall.Plus.Early.core0384,
    RudinSmall.Plus.Early.core0385,
    RudinSmall.Plus.Early.core0386,
    RudinSmall.Plus.Early.core0387,
    RudinSmall.Plus.Early.core0388,
    RudinSmall.Plus.Early.core0389,
    RudinSmall.Plus.Early.core0390,
    RudinSmall.Plus.Early.core0391,
    RudinSmall.Plus.Early.core0392,
    RudinSmall.Plus.Early.core0393,
    RudinSmall.Plus.Early.core0394,
    RudinSmall.Plus.Early.core0395,
    RudinSmall.Plus.Early.core0396,
    RudinSmall.Plus.Early.core0397,
    RudinSmall.Plus.Early.core0398,
    RudinSmall.Plus.Early.core0399,
    RudinSmall.Plus.Early.core0400,
    RudinSmall.Plus.Early.core0401,
    RudinSmall.Plus.Early.core0402,
    RudinSmall.Plus.Early.core0403,
    RudinSmall.Plus.Early.core0404,
    RudinSmall.Plus.Early.core0405,
    RudinSmall.Plus.Early.core0406,
    RudinSmall.Plus.Early.core0407,
    RudinSmall.Plus.Early.core0408,
    RudinSmall.Plus.Early.core0409,
    RudinSmall.Plus.Early.core0410,
    RudinSmall.Plus.Early.core0411,
    RudinSmall.Plus.Early.core0412,
    RudinSmall.Plus.Early.core0413,
    RudinSmall.Plus.Early.core0414,
    RudinSmall.Plus.Early.core0415,
    RudinSmall.Plus.Early.core0416,
    RudinSmall.Plus.Early.core0417,
    RudinSmall.Plus.Early.core0418,
    RudinSmall.Plus.Early.core0419,
    RudinSmall.Plus.Early.core0420,
    RudinSmall.Plus.Early.core0421,
    RudinSmall.Plus.Early.core0422,
    RudinSmall.Plus.Early.core0423,
    RudinSmall.Plus.Early.core0424,
    RudinSmall.Plus.Early.core0425,
    RudinSmall.Plus.Early.core0426,
    RudinSmall.Plus.Early.core0427,
    RudinSmall.Plus.Early.core0428,
    RudinSmall.Plus.Early.core0429,
    RudinSmall.Plus.Early.core0430,
    RudinSmall.Plus.Early.core0431,
    RudinSmall.Plus.Early.core0432,
    RudinSmall.Plus.Early.core0433,
    RudinSmall.Plus.Early.core0434,
    RudinSmall.Plus.Early.core0435,
    RudinSmall.Plus.Early.core0436,
    RudinSmall.Plus.Early.core0437,
    RudinSmall.Plus.Early.core0438,
    RudinSmall.Plus.Early.core0439,
    RudinSmall.Plus.Early.core0440,
    RudinSmall.Plus.Early.core0441,
    RudinSmall.Plus.Early.core0442,
    RudinSmall.Plus.Early.core0443,
    RudinSmall.Plus.Early.core0444,
    RudinSmall.Plus.Early.core0445,
    RudinSmall.Plus.Early.core0446,
    RudinSmall.Plus.Early.core0447,
    RudinSmall.Plus.Early.core0448, True.intro⟩

theorem packed005 : PackedOK (tableBits roster005) :=
  TableClear.packed clear005


end RudinSmall.Plus.Dual
