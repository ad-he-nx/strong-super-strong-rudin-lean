module

public import Rudin.Plus.Corner
public import Rudin.Plus.Corner00
public import Rudin.Plus.Corner01
public import Rudin.Plus.Corner02
public import Rudin.Plus.Corner03
public import Rudin.Plus.Corner04
public import Rudin.Plus.Corner05
public import Rudin.Plus.Corner06
public import Rudin.Plus.Corner07
public import Rudin.Plus.Corner08
public import Rudin.Plus.Corner09
public import Rudin.Plus.Corner10
public import Rudin.Plus.Corner11
public import Rudin.Plus.Corner12
public import Rudin.Plus.Corner13
public import Rudin.Plus.Corner14
public import Rudin.Plus.Corner15

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Plus.Corner
open RudinSmall.Dual (bans)

theorem sum0 : probe bans 102 1 [0] 2535301200456458802993406410751 = true :=
  join piece0 piece1 (by decide +kernel)

theorem sum1 : probe bans 103 1 [0] 5070602400912917605986812821503 = true :=
  join sum0 piece2 (by decide +kernel)

theorem sum2 : probe bans 101 2 [7, 0] 1267650600228229401496703205375 = true :=
  join piece3 piece4 (by decide +kernel)

theorem sum3 : probe bans 102 2 [7, 0] 2535301200456458802993406410751 = true :=
  join sum2 piece5 (by decide +kernel)

theorem sum4 : probe bans 103 2 [7, 0] 5070602400912917605986812821503 = true :=
  join sum3 piece6 (by decide +kernel)

theorem sum5 : probe bans 104 1 [0] 10141204801825835211973625643007 = true :=
  join sum1 sum4 (by decide +kernel)

theorem sum6 : probe bans 105 1 [0] 20282409603651670423947251286015 = true :=
  join sum5 piece7 (by decide +kernel)

theorem sum7 : probe bans 101 2 [5, 0] 1267650600228229401496703205375 = true :=
  join piece8 piece9 (by decide +kernel)

theorem sum8 : probe bans 102 2 [5, 0] 2535301200456458802993406410751 = true :=
  join sum7 piece10 (by decide +kernel)

theorem sum9 : probe bans 103 2 [5, 0] 5070602400912917605986812821503 = true :=
  join sum8 piece11 (by decide +kernel)

theorem sum10 : probe bans 104 2 [5, 0] 10141204801825835211973625643007 = true :=
  join sum9 piece12 (by decide +kernel)

theorem sum11 : probe bans 105 2 [5, 0] 20282409603651670423947251286015 = true :=
  join sum10 piece13 (by decide +kernel)

theorem sum12 : probe bans 106 1 [0] 40564819207303340847894502572031 = true :=
  join sum6 sum11 (by decide +kernel)

theorem sum13 : probe bans 102 2 [4, 0] 2535301200456458802993406410751 = true :=
  join piece14 piece15 (by decide +kernel)

theorem sum14 : probe bans 103 2 [4, 0] 5070602400912917605986812821503 = true :=
  join sum13 piece16 (by decide +kernel)

theorem sum15 : probe bans 104 2 [4, 0] 10141204801825835211973625643007 = true :=
  join sum14 piece17 (by decide +kernel)

theorem sum16 : probe bans 105 2 [4, 0] 20282409603651670423947251286015 = true :=
  join sum15 piece18 (by decide +kernel)

theorem sum17 : probe bans 106 2 [4, 0] 40564819207303340847894502572031 = true :=
  join sum16 piece19 (by decide +kernel)

theorem sum18 : probe bans 107 1 [0] 81129638414606681695789005144063 = true :=
  join sum12 sum17 (by decide +kernel)

theorem sum19 : probe bans 103 2 [3, 0] 5070602400912917605986812821503 = true :=
  join piece20 piece21 (by decide +kernel)

theorem sum20 : probe bans 104 2 [3, 0] 10141204801825835211973625643007 = true :=
  join sum19 piece22 (by decide +kernel)

theorem sum21 : probe bans 105 2 [3, 0] 20282409603651670423947251286015 = true :=
  join sum20 piece23 (by decide +kernel)

theorem sum22 : probe bans 106 2 [3, 0] 40564819207303340847894502572031 = true :=
  join sum21 piece24 (by decide +kernel)

theorem sum23 : probe bans 107 2 [3, 0] 81129638414606681695789005144063 = true :=
  join sum22 piece25 (by decide +kernel)

theorem sum24 : probe bans 108 1 [0] 162259276829213363391578010288127 = true :=
  join sum18 sum23 (by decide +kernel)

theorem sum25 : probe bans 100 2 [2, 0] 633825300114114700748351602687 = true :=
  join piece26 piece27 (by decide +kernel)

theorem sum26 : probe bans 101 2 [2, 0] 1267650600228229401496703205375 = true :=
  join sum25 piece28 (by decide +kernel)

theorem sum27 : probe bans 102 2 [2, 0] 2535301200456458802993406410751 = true :=
  join sum26 piece29 (by decide +kernel)

theorem sum28 : probe bans 103 2 [2, 0] 5070602400912917605986812821503 = true :=
  join sum27 piece30 (by decide +kernel)

theorem sum29 : probe bans 104 2 [2, 0] 10141204801825835211973625643007 = true :=
  join sum28 piece31 (by decide +kernel)

theorem sum30 : probe bans 105 2 [2, 0] 20282409603651670423947251286015 = true :=
  join sum29 piece32 (by decide +kernel)

theorem sum31 : probe bans 106 2 [2, 0] 40564819207303340847894502572031 = true :=
  join sum30 piece33 (by decide +kernel)

theorem sum32 : probe bans 107 2 [2, 0] 81129638414606681695789005144063 = true :=
  join sum31 piece34 (by decide +kernel)

theorem sum33 : probe bans 108 2 [2, 0] 162259276829213363391578010288127 = true :=
  join sum32 piece35 (by decide +kernel)

theorem sum34 : probe bans 109 1 [0] 324518553658426726783156020576255 = true :=
  join sum24 sum33 (by decide +kernel)

theorem sum35 : probe bans 97 2 [1, 0] 79228162514264337593543950335 = true :=
  join piece36 piece37 (by decide +kernel)

theorem sum36 : probe bans 98 2 [1, 0] 158456325028528675187087900671 = true :=
  join sum35 piece38 (by decide +kernel)

theorem sum37 : probe bans 99 2 [1, 0] 316912650057057350374175801343 = true :=
  join sum36 piece39 (by decide +kernel)

theorem sum38 : probe bans 100 2 [1, 0] 633825300114114700748351602687 = true :=
  join sum37 piece40 (by decide +kernel)

theorem sum39 : probe bans 101 2 [1, 0] 1267650600228229401496703205375 = true :=
  join sum38 piece41 (by decide +kernel)

theorem sum40 : probe bans 102 2 [1, 0] 2535301200456458802993406410751 = true :=
  join sum39 piece42 (by decide +kernel)

theorem sum41 : probe bans 103 2 [1, 0] 5070602400912917605986812821503 = true :=
  join sum40 piece43 (by decide +kernel)

theorem sum42 : probe bans 104 2 [1, 0] 10141204801825835211973625643007 = true :=
  join sum41 piece44 (by decide +kernel)

theorem sum43 : probe bans 105 2 [1, 0] 20282409603651670423947251286015 = true :=
  join sum42 piece45 (by decide +kernel)

theorem sum44 : probe bans 106 2 [1, 0] 40564819207303340847894502572031 = true :=
  join sum43 piece46 (by decide +kernel)

theorem sum45 : probe bans 107 2 [1, 0] 81129638414606681695789005144063 = true :=
  join sum44 piece47 (by decide +kernel)

theorem sum46 : probe bans 108 2 [1, 0] 162259276829213363391578010288127 = true :=
  join sum45 piece48 (by decide +kernel)

theorem sum47 : probe bans 109 2 [1, 0] 324518553658426726783156020576255 = true :=
  join sum46 piece49 (by decide +kernel)

theorem sum48 : probe bans 110 1 [0] 649037107316853453566312041152511 = true :=
  join sum34 sum47 (by decide +kernel)

theorem allDone : finished bans = true := sum48

end RudinSmall.Plus.Corner
