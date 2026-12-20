module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideMerge008.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Pack
public import Rudin.Plus.Group129
public import Rudin.Plus.Group130
public import Rudin.Plus.Group131
public import Rudin.Plus.Group132
public import Rudin.Plus.Group133
public import Rudin.Plus.Group134
public import Rudin.Plus.Group135
public import Rudin.Plus.Group136
public import Rudin.Plus.Group137
public import Rudin.Plus.Group138
public import Rudin.Plus.Group139
public import Rudin.Plus.Group140
public import Rudin.Plus.Group141
public import Rudin.Plus.Group142
public import Rudin.Plus.Group143
public import Rudin.Plus.Group144

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000
namespace RudinSmall.Plus.Dual

def roster008 : List (ℕ × ℕ × ℕ) :=
  [(2,33,39),
    (2,35,38),
    (2,35,45),
    (3,4,8),
    (3,4,9),
    (3,4,10),
    (3,4,11),
    (3,4,12),
    (3,4,13),
    (3,4,14),
    (3,4,15),
    (3,4,16),
    (3,4,17),
    (3,4,18),
    (3,4,19),
    (3,4,20),
    (3,4,21),
    (3,4,22),
    (3,4,23),
    (3,4,24),
    (3,4,25),
    (3,4,26),
    (3,4,27),
    (3,4,28),
    (3,4,29),
    (3,4,31),
    (3,4,36),
    (3,5,9),
    (3,5,10),
    (3,5,11),
    (3,5,12),
    (3,5,14),
    (3,5,15),
    (3,5,17),
    (3,5,18),
    (3,5,19),
    (3,5,21),
    (3,5,23),
    (3,5,25),
    (3,5,26),
    (3,5,27),
    (3,5,28),
    (3,5,30),
    (3,5,32),
    (3,5,35),
    (3,5,38),
    (3,6,11),
    (3,6,13),
    (3,6,14),
    (3,6,16),
    (3,6,19),
    (3,6,20),
    (3,6,23),
    (3,6,25),
    (3,6,31),
    (3,6,32),
    (3,6,34),
    (3,6,37),
    (3,6,38),
    (3,7,11),
    (3,7,12),
    (3,7,13),
    (3,7,15),
    (3,7,16),
    (3,7,19),
    (3,7,20),
    (3,7,21),
    (3,7,22),
    (3,7,23),
    (3,7,24)]

theorem clear008 : TableClear roster008 :=
  ⟨RudinSmall.Plus.Early.core0656,
    RudinSmall.Plus.Early.core0657,
    RudinSmall.Plus.Early.core0658,
    RudinSmall.Plus.Early.core0659,
    RudinSmall.Plus.Early.core0660,
    RudinSmall.Plus.Early.core0661,
    RudinSmall.Plus.Early.core0662,
    RudinSmall.Plus.Early.core0663,
    RudinSmall.Plus.Early.core0664,
    RudinSmall.Plus.Early.core0665,
    RudinSmall.Plus.Early.core0666,
    RudinSmall.Plus.Early.core0667,
    RudinSmall.Plus.Early.core0668,
    RudinSmall.Plus.Early.core0669,
    RudinSmall.Plus.Early.core0670,
    RudinSmall.Plus.Early.core0671,
    RudinSmall.Plus.Early.core0672,
    RudinSmall.Plus.Early.core0673,
    RudinSmall.Plus.Early.core0674,
    RudinSmall.Plus.Early.core0675,
    RudinSmall.Plus.Early.core0676,
    RudinSmall.Plus.Early.core0677,
    RudinSmall.Plus.Early.core0678,
    RudinSmall.Plus.Early.core0679,
    RudinSmall.Plus.Early.core0680,
    RudinSmall.Plus.Early.core0681,
    RudinSmall.Plus.Early.core0682,
    RudinSmall.Plus.Early.core0683,
    RudinSmall.Plus.Early.core0684,
    RudinSmall.Plus.Early.core0685,
    RudinSmall.Plus.Early.core0686,
    RudinSmall.Plus.Early.core0687,
    RudinSmall.Plus.Early.core0688,
    RudinSmall.Plus.Early.core0689,
    RudinSmall.Plus.Early.core0690,
    RudinSmall.Plus.Early.core0691,
    RudinSmall.Plus.Early.core0692,
    RudinSmall.Plus.Early.core0693,
    RudinSmall.Plus.Early.core0694,
    RudinSmall.Plus.Early.core0695,
    RudinSmall.Plus.Early.core0696,
    RudinSmall.Plus.Early.core0697,
    RudinSmall.Plus.Early.core0698,
    RudinSmall.Plus.Early.core0699,
    RudinSmall.Plus.Early.core0700,
    RudinSmall.Plus.Early.core0701,
    RudinSmall.Plus.Early.core0702,
    RudinSmall.Plus.Early.core0703,
    RudinSmall.Plus.Early.core0704,
    RudinSmall.Plus.Early.core0705,
    RudinSmall.Plus.Early.core0706,
    RudinSmall.Plus.Early.core0707,
    RudinSmall.Plus.Early.core0708,
    RudinSmall.Plus.Early.core0709,
    RudinSmall.Plus.Early.core0710,
    RudinSmall.Plus.Early.core0711,
    RudinSmall.Plus.Early.core0712,
    RudinSmall.Plus.Early.core0713,
    RudinSmall.Plus.Early.core0714,
    RudinSmall.Plus.Early.core0715,
    RudinSmall.Plus.Early.core0716,
    RudinSmall.Plus.Early.core0717,
    RudinSmall.Plus.Early.core0718,
    RudinSmall.Plus.Early.core0719,
    RudinSmall.Plus.Early.core0720,
    RudinSmall.Plus.Early.core0721,
    RudinSmall.Plus.Early.core0722,
    RudinSmall.Plus.Early.core0723,
    RudinSmall.Plus.Early.core0724,
    RudinSmall.Plus.Early.core0725, True.intro⟩

theorem packed008 : PackedOK (tableBits roster008) :=
  TableClear.packed clear008


end RudinSmall.Plus.Dual
