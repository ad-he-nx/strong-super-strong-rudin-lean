module

public import Pivot.SmallWideCut000
public import Pivot.SmallWideCut001
public import Pivot.SmallWideCut002
public import Pivot.SmallWideCut003
public import Pivot.SmallWideCut004
public import Pivot.SmallWideCut005
public import Pivot.SmallWideCut006
public import Pivot.SmallWideCut007
public import Pivot.SmallWideCut008
public import Pivot.SmallWideCut009
public import Pivot.SmallWideCut010
public import Pivot.SmallWideCut011
public import Pivot.SmallWideCut012
public import Pivot.SmallWideCut013
public import Pivot.SmallWideCut014
public import Pivot.SmallWideCut015
public import Pivot.SmallWideCut016
public import Pivot.SmallWideCut017
public import Pivot.SmallWideCut018
public import Pivot.SmallWideCut019
public import Pivot.SmallWideCut020
public import Pivot.SmallWideCut021
public import Pivot.SmallWideCut022
public import Pivot.SmallWideCut023
public import Pivot.SmallWideCut024
public import Pivot.SmallWideCut025
public import Pivot.SmallWideCut026
public import Pivot.SmallWideCut027
public import Pivot.SmallWideCut028
public import Pivot.SmallWideCut029
public import Pivot.SmallWideCut030
public import Pivot.SmallWideCut031
public import Pivot.SmallWideCut032
public import Pivot.SmallWideCut033
public import Pivot.SmallWideCut034
public import Pivot.SmallWideCut035
public import Pivot.SmallWideCut036
public import Pivot.SmallWideCut037
public import Pivot.SmallWideCut038
public import Pivot.SmallWideCut039
public import Pivot.SmallWideCut040
public import Pivot.SmallWideCut041
public import Pivot.SmallWideCut042
public import Pivot.SmallWideCut043
public import Pivot.SmallWideCut044
public import Pivot.SmallWideCut045
public import Pivot.SmallWideCut046
public import Pivot.SmallWideCut047
public import Pivot.SmallWideCut048
public import Pivot.SmallWideCut049
public import Pivot.SmallWideCut050
public import Pivot.SmallWideCut051
public import Pivot.SmallWideCut052
public import Pivot.SmallWideCut053
public import Pivot.SmallWideCut054
public import Pivot.SmallWideCut055
public import Pivot.SmallWideCut056
public import Pivot.SmallWideCut057
public import Pivot.SmallWideCut058
public import Pivot.SmallWideCut059
public import Pivot.SmallWideCut060
public import Pivot.SmallWideCut061
public import Pivot.SmallWideCut062
public import Pivot.SmallWideCut063
public import Pivot.SmallWideCut064
public import Pivot.SmallWideCut065
public import Pivot.SmallWideCut066
public import Pivot.SmallWideCut067
public import Pivot.SmallWideCut068
public import Pivot.SmallWideCut069
public import Pivot.SmallWideCut070
public import Pivot.SmallWideCut071
public import Pivot.SmallWideCut072
public import Pivot.SmallWideCut073
public import Pivot.SmallWideCut074
public import Pivot.SmallWideCut075
public import Pivot.SmallWideCut076
public import Pivot.SmallWideCut077
public import Pivot.SmallWideCut078
public import Pivot.SmallWideCut079
public import Pivot.SmallWideCut080
public import Pivot.SmallWideCut081
public import Pivot.SmallWideCut082
public import Pivot.SmallWideCut083
public import Pivot.SmallWideCut084
public import Pivot.SmallWideCut085
public import Pivot.SmallWideCut086
public import Pivot.SmallWideCut087
public import Pivot.SmallWideCut088
public import Pivot.SmallWideCut089
public import Pivot.SmallWideCut090
public import Pivot.SmallWideCut091
public import Pivot.SmallWideCut092
public import Pivot.SmallWideCut093
public import Pivot.SmallWideCut094
public import Pivot.SmallWideCut095
public import Pivot.SmallWideCut096
public import Pivot.SmallWideCut097

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 50000000
namespace RudinSmall.Dual

theorem union0 : scan bans 96 2 false [10, 0] 39614081257132168796771975167 = true :=
  join branch1 branch2 (by decide +kernel)

theorem union1 : scan bans 97 2 false [10, 0] 79228162514264337593543950335 = true :=
  join union0 branch3 (by decide +kernel)

theorem union2 : scan bans 98 2 false [10, 0] 158456325028528675187087900671 = true :=
  join union1 branch4 (by decide +kernel)

theorem union3 : scan bans 99 2 false [10, 0] 316912650057057350374175801343 = true :=
  join union2 branch5 (by decide +kernel)

theorem union4 : scan bans 100 2 false [10, 0] 633825300114114700748351602687 = true :=
  join union3 branch6 (by decide +kernel)

theorem union5 : scan bans 101 1 false [0] 1267650600228229401496703205375 = true :=
  join branch0 union4 (by decide +kernel)

theorem union6 : scan bans 94 2 false [9, 0] 9903520314283042199192993791 = true :=
  join branch7 branch8 (by decide +kernel)

theorem union7 : scan bans 95 2 false [9, 0] 19807040628566084398385987583 = true :=
  join union6 branch9 (by decide +kernel)

theorem union8 : scan bans 96 2 false [9, 0] 39614081257132168796771975167 = true :=
  join union7 branch10 (by decide +kernel)

theorem union9 : scan bans 97 2 false [9, 0] 79228162514264337593543950335 = true :=
  join union8 branch11 (by decide +kernel)

theorem union10 : scan bans 98 2 false [9, 0] 158456325028528675187087900671 = true :=
  join union9 branch12 (by decide +kernel)

theorem union11 : scan bans 99 2 false [9, 0] 316912650057057350374175801343 = true :=
  join union10 branch13 (by decide +kernel)

theorem union12 : scan bans 100 2 false [9, 0] 633825300114114700748351602687 = true :=
  join union11 branch14 (by decide +kernel)

theorem union13 : scan bans 101 2 false [9, 0] 1267650600228229401496703205375 = true :=
  join union12 branch15 (by decide +kernel)

theorem union14 : scan bans 102 1 false [0] 2535301200456458802993406410751 = true :=
  join union5 union13 (by decide +kernel)

theorem union15 : scan bans 94 2 false [8, 0] 9903520314283042199192993791 = true :=
  join branch16 branch17 (by decide +kernel)

theorem union16 : scan bans 95 2 false [8, 0] 19807040628566084398385987583 = true :=
  join union15 branch18 (by decide +kernel)

theorem union17 : scan bans 96 2 false [8, 0] 39614081257132168796771975167 = true :=
  join union16 branch19 (by decide +kernel)

theorem union18 : scan bans 97 2 false [8, 0] 79228162514264337593543950335 = true :=
  join union17 branch20 (by decide +kernel)

theorem union19 : scan bans 98 2 false [8, 0] 158456325028528675187087900671 = true :=
  join union18 branch21 (by decide +kernel)

theorem union20 : scan bans 99 2 false [8, 0] 316912650057057350374175801343 = true :=
  join union19 branch22 (by decide +kernel)

theorem union21 : scan bans 100 2 false [8, 0] 633825300114114700748351602687 = true :=
  join union20 branch23 (by decide +kernel)

theorem union22 : scan bans 101 2 false [8, 0] 1267650600228229401496703205375 = true :=
  join union21 branch24 (by decide +kernel)

theorem union23 : scan bans 102 2 false [8, 0] 2535301200456458802993406410751 = true :=
  join union22 branch25 (by decide +kernel)

theorem union24 : scan bans 103 1 false [0] 5070602400912917605986812821503 = true :=
  join union14 union23 (by decide +kernel)

theorem union25 : scan bans 93 2 false [7, 0] 4951760157141521099596496895 = true :=
  join branch26 branch27 (by decide +kernel)

theorem union26 : scan bans 94 2 false [7, 0] 9903520314283042199192993791 = true :=
  join union25 branch28 (by decide +kernel)

theorem union27 : scan bans 95 2 false [7, 0] 19807040628566084398385987583 = true :=
  join union26 branch29 (by decide +kernel)

theorem union28 : scan bans 96 2 false [7, 0] 39614081257132168796771975167 = true :=
  join union27 branch30 (by decide +kernel)

theorem union29 : scan bans 97 2 false [7, 0] 79228162514264337593543950335 = true :=
  join union28 branch31 (by decide +kernel)

theorem union30 : scan bans 98 2 false [7, 0] 158456325028528675187087900671 = true :=
  join union29 branch32 (by decide +kernel)

theorem union31 : scan bans 99 2 false [7, 0] 316912650057057350374175801343 = true :=
  join union30 branch33 (by decide +kernel)

theorem union32 : scan bans 97 3 false [11, 7, 0] 3850559781142493554093850623 = true :=
  join branch34 branch35 (by decide +kernel)

theorem union33 : scan bans 98 3 false [11, 7, 0] 43464641038274662350865825791 = true :=
  join union32 branch36 (by decide +kernel)

theorem union34 : scan bans 99 3 false [11, 7, 0] 122692803552538999944409776127 = true :=
  join union33 branch37 (by decide +kernel)

theorem union35 : scan bans 100 2 false [7, 0] 633825300114114700748351602687 = true :=
  join union31 union34 (by decide +kernel)

theorem union36 : scan bans 99 3 false [10, 7, 0] 6046541656498708079842426879 = true :=
  join branch38 branch39 (by decide +kernel)

theorem union37 : scan bans 100 3 false [10, 7, 0] 322959191713556058454018228223 = true :=
  join union36 branch40 (by decide +kernel)

theorem union38 : scan bans 101 2 false [7, 0] 1267650600228229401496703205375 = true :=
  join union35 union37 (by decide +kernel)

theorem union39 : scan bans 102 2 false [7, 0] 2535301200456458802993406410751 = true :=
  join union38 branch41 (by decide +kernel)

theorem union40 : scan bans 103 2 false [7, 0] 5070602400912917605986812821503 = true :=
  join union39 branch42 (by decide +kernel)

theorem union41 : scan bans 104 1 false [0] 10141204801825835211973625643007 = true :=
  join union24 union40 (by decide +kernel)

theorem union42 : scan bans 92 2 false [6, 0] 2475880078570760549798248447 = true :=
  join branch43 branch44 (by decide +kernel)

theorem union43 : scan bans 93 2 false [6, 0] 4951760157141521099596496895 = true :=
  join union42 branch45 (by decide +kernel)

theorem union44 : scan bans 94 2 false [6, 0] 9903520314283042199192993791 = true :=
  join union43 branch46 (by decide +kernel)

theorem union45 : scan bans 95 2 false [6, 0] 19807040628566084398385987583 = true :=
  join union44 branch47 (by decide +kernel)

theorem union46 : scan bans 96 2 false [6, 0] 39614081257132168796771975167 = true :=
  join union45 branch48 (by decide +kernel)

theorem union47 : scan bans 97 2 false [6, 0] 79228162514264337593543950335 = true :=
  join union46 branch49 (by decide +kernel)

theorem union48 : scan bans 97 3 false [13, 6, 0] 6872458761928573962080485375 = true :=
  join branch50 branch51 (by decide +kernel)

theorem union49 : scan bans 98 2 false [6, 0] 158456325028528675187087900671 = true :=
  join union47 union48 (by decide +kernel)

theorem union50 : scan bans 98 3 false [12, 6, 0] 88609847595381937904096828271 = true :=
  join branch52 branch53 (by decide +kernel)

theorem union51 : scan bans 99 2 false [6, 0] 316912650057057350374175801343 = true :=
  join union49 union50 (by decide +kernel)

theorem union52 : scan bans 100 2 false [6, 0] 633825300114114700748351602687 = true :=
  join union51 branch54 (by decide +kernel)

theorem union53 : scan bans 101 2 false [6, 0] 1267650600228229401496703205375 = true :=
  join union52 branch55 (by decide +kernel)

theorem union54 : scan bans 101 3 false [9, 6, 0] 105389778693397250546496625647 = true :=
  join branch56 branch57 (by decide +kernel)

theorem union55 : scan bans 102 2 false [6, 0] 2535301200456458802993406410751 = true :=
  join union53 union54 (by decide +kernel)

theorem union56 : scan bans 103 2 false [6, 0] 5070602400912917605986812821503 = true :=
  join union55 branch58 (by decide +kernel)

theorem union57 : scan bans 103 3 false [7, 6, 0] 120160585641827604527212134399 = true :=
  join branch59 branch60 (by decide +kernel)

theorem union58 : scan bans 104 2 false [6, 0] 10141204801825835211973625643007 = true :=
  join union56 union57 (by decide +kernel)

theorem union59 : scan bans 105 1 false [0] 20282409603651670423947251286015 = true :=
  join union41 union58 (by decide +kernel)

theorem union60 : scan bans 93 2 false [5, 0] 4951760157141521099596496895 = true :=
  join branch61 branch62 (by decide +kernel)

theorem union61 : scan bans 94 2 false [5, 0] 9903520314283042199192993791 = true :=
  join union60 branch63 (by decide +kernel)

theorem union62 : scan bans 95 2 false [5, 0] 19807040628566084398385987583 = true :=
  join union61 branch64 (by decide +kernel)

theorem union63 : scan bans 96 2 false [5, 0] 39614081257132168796771975167 = true :=
  join union62 branch65 (by decide +kernel)

theorem union64 : scan bans 97 2 false [5, 0] 79228162514264337593543950335 = true :=
  join union63 branch66 (by decide +kernel)

theorem union65 : scan bans 98 2 false [5, 0] 158456325028528675187087900671 = true :=
  join union64 branch67 (by decide +kernel)

theorem union66 : scan bans 98 3 false [12, 5, 0] 26239030101537957942449405951 = true :=
  join branch68 branch69 (by decide +kernel)

theorem union67 : scan bans 99 2 false [5, 0] 316912650057057350374175801343 = true :=
  join union65 union66 (by decide +kernel)

theorem union68 : scan bans 96 3 false [11, 5, 0] 2643677565623326218353901567 = true :=
  join branch70 branch71 (by decide +kernel)

theorem union69 : scan bans 97 3 false [11, 5, 0] 7595437722764847317950398463 = true :=
  join union68 branch72 (by decide +kernel)

theorem union70 : scan bans 98 3 false [11, 5, 0] 17498958037047889517143392255 = true :=
  join union69 branch73 (by decide +kernel)

theorem union71 : scan bans 99 3 false [11, 5, 0] 96727120551312227110687342591 = true :=
  join union70 branch74 (by decide +kernel)

theorem union72 : scan bans 100 2 false [5, 0] 633825300114114700748351602687 = true :=
  join union67 union71 (by decide +kernel)

theorem union73 : scan bans 100 3 false [10, 5, 0] 578312756394830429842659327471 = true :=
  join branch75 branch76 (by decide +kernel)

theorem union74 : scan bans 101 2 false [5, 0] 1267650600228229401496703205375 = true :=
  join union72 union73 (by decide +kernel)

theorem union75 : scan bans 102 2 false [5, 0] 2535301200456458802993406410751 = true :=
  join union74 branch77 (by decide +kernel)

theorem union76 : scan bans 101 3 false [8, 5, 0] 90604460250067763937056653311 = true :=
  join branch78 branch79 (by decide +kernel)

theorem union77 : scan bans 102 3 false [8, 5, 0] 1358255060478297165433759858687 = true :=
  join union76 branch80 (by decide +kernel)

theorem union78 : scan bans 103 2 false [5, 0] 5070602400912917605986812821503 = true :=
  join union75 union77 (by decide +kernel)

theorem union79 : scan bans 100 3 false [7, 5, 0] 130017374597987789434781695 = true :=
  join branch81 branch82 (by decide +kernel)

theorem union80 : scan bans 101 3 false [7, 5, 0] 19937058003164072187820769279 = true :=
  join union79 branch83 (by decide +kernel)

theorem union81 : scan bans 102 3 false [7, 5, 0] 178393383031692747374908669951 = true :=
  join union80 branch84 (by decide +kernel)

theorem union82 : scan bans 103 3 false [7, 5, 0] 495306033088750097749084471295 = true :=
  join union81 branch85 (by decide +kernel)

theorem union83 : scan bans 104 2 false [5, 0] 10141204801825835211973625643007 = true :=
  join union78 union82 (by decide +kernel)

theorem union84 : scan bans 105 2 false [5, 0] 20282409603651670423947251286015 = true :=
  join union83 branch86 (by decide +kernel)

theorem union85 : scan bans 106 1 false [0] 40564819207303340847894502572031 = true :=
  join union59 union84 (by decide +kernel)

theorem union86 : scan bans 93 2 false [4, 0] 4951760157141521099596496895 = true :=
  join branch87 branch88 (by decide +kernel)

theorem union87 : scan bans 94 2 false [4, 0] 9903520314283042199192993791 = true :=
  join union86 branch89 (by decide +kernel)

theorem union88 : scan bans 95 2 false [4, 0] 19807040628566084398385987583 = true :=
  join union87 branch90 (by decide +kernel)

theorem union89 : scan bans 96 2 false [4, 0] 39614081257132168796771975167 = true :=
  join union88 branch91 (by decide +kernel)

theorem union90 : scan bans 97 2 false [4, 0] 79228162514264337593543950335 = true :=
  join union89 branch92 (by decide +kernel)

theorem union91 : scan bans 98 2 false [4, 0] 158456325028528675187087900671 = true :=
  join union90 branch93 (by decide +kernel)

theorem union92 : scan bans 99 2 false [4, 0] 316912650057057350374175801343 = true :=
  join union91 branch94 (by decide +kernel)

theorem union93 : scan bans 95 3 false [11, 4, 0] 1617734002486930056388018175 = true :=
  join branch95 branch96 (by decide +kernel)

theorem union94 : scan bans 96 3 false [11, 4, 0] 4093614081057690606186266623 = true :=
  join union93 branch97 (by decide +kernel)

theorem union95 : scan bans 97 3 false [11, 4, 0] 9045374238199211705782763519 = true :=
  join union94 branch98 (by decide +kernel)

theorem union96 : scan bans 98 3 false [11, 4, 0] 28852414866765296104168751103 = true :=
  join union95 branch99 (by decide +kernel)

theorem union97 : scan bans 99 3 false [11, 4, 0] 68466496123897464900940726271 = true :=
  join union96 branch100 (by decide +kernel)

theorem union98 : scan bans 100 2 false [4, 0] 633825300114114700748351602687 = true :=
  join union92 union97 (by decide +kernel)

theorem union99 : scan bans 99 3 false [10, 4, 0] 5342343387437281944312741887 = true :=
  join branch101 branch102 (by decide +kernel)

theorem union100 : scan bans 100 3 false [10, 4, 0] 44956424644569450741084717055 = true :=
  join union99 branch103 (by decide +kernel)

theorem union101 : scan bans 101 2 false [4, 0] 1267650600228229401496703205375 = true :=
  join union98 union100 (by decide +kernel)

theorem union102 : scan bans 99 3 false [9, 4, 0] 5137644307823477509320605695 = true :=
  join branch104 branch105 (by decide +kernel)

theorem union103 : scan bans 100 3 false [9, 4, 0] 15041164622106519708513599487 = true :=
  join union102 branch106 (by decide +kernel)

theorem union104 : scan bans 101 3 false [9, 4, 0] 94269327136370857302057549823 = true :=
  join union103 branch107 (by decide +kernel)

theorem union105 : scan bans 102 2 false [4, 0] 2535301200456458802993406410751 = true :=
  join union101 union104 (by decide +kernel)

theorem union106 : scan bans 101 3 false [8, 4, 0] 6345372232579857670960307709 = true :=
  join branch108 branch109 (by decide +kernel)

theorem union107 : scan bans 102 3 false [8, 4, 0] 164801697261108532858048208381 = true :=
  join union106 branch110 (by decide +kernel)

theorem union108 : scan bans 103 2 false [4, 0] 5070602400912917605986812821503 = true :=
  join union105 union107 (by decide +kernel)

theorem union109 : scan bans 103 3 false [7, 4, 0] 1030595022105933898739284443135 = true :=
  join branch111 branch112 (by decide +kernel)

theorem union110 : scan bans 104 2 false [4, 0] 10141204801825835211973625643007 = true :=
  join union108 union109 (by decide +kernel)

theorem union111 : scan bans 102 3 false [6, 4, 0] 407416846384884561110630399 = true :=
  join branch113 branch114 (by decide +kernel)

theorem union112 : scan bans 103 3 false [6, 4, 0] 317320066903442234935286431743 = true :=
  join union111 branch115 (by decide +kernel)

theorem union113 : scan bans 104 3 false [6, 4, 0] 951145367017556935683638034431 = true :=
  join union112 branch116 (by decide +kernel)

theorem union114 : scan bans 105 2 false [4, 0] 20282409603651670423947251286015 = true :=
  join union110 union113 (by decide +kernel)

theorem union115 : scan bans 104 3 false [5, 4, 0] 4968687479799367342864990207 = true :=
  join branch117 branch118 (by decide +kernel)

theorem union116 : scan bans 105 3 false [5, 4, 0] 1272619287708028768839568195583 = true :=
  join union115 branch119 (by decide +kernel)

theorem union117 : scan bans 106 2 false [4, 0] 40564819207303340847894502572031 = true :=
  join union114 union116 (by decide +kernel)

theorem union118 : scan bans 107 1 false [0] 81129638414606681695789005144063 = true :=
  join union85 union117 (by decide +kernel)

theorem union119 : scan bans 93 2 false [3, 0] 4951760157141521099596496895 = true :=
  join branch120 branch121 (by decide +kernel)

theorem union120 : scan bans 91 3 false [17, 3, 0] 267569284919394097808015359 = true :=
  join branch122 branch123 (by decide +kernel)

theorem union121 : scan bans 92 3 false [17, 3, 0] 886539304562084235257577471 = true :=
  join union120 branch124 (by decide +kernel)

theorem union122 : scan bans 93 3 false [17, 3, 0] 3362419383132844785055825919 = true :=
  join union121 branch125 (by decide +kernel)

theorem union123 : scan bans 94 2 false [3, 0] 9903520314283042199192993791 = true :=
  join union119 union122 (by decide +kernel)

theorem union124 : scan bans 95 2 false [3, 0] 19807040628566084398385987583 = true :=
  join union123 branch126 (by decide +kernel)

theorem union125 : scan bans 96 2 false [3, 0] 39614081257132168796771975167 = true :=
  join union124 branch127 (by decide +kernel)

theorem union126 : scan bans 94 3 false [14, 3, 0] 8137182883313170147220389887 = true :=
  join branch128 branch129 (by decide +kernel)

theorem union127 : scan bans 95 3 false [14, 3, 0] 18040703197596212346413383679 = true :=
  join union126 branch130 (by decide +kernel)

theorem union128 : scan bans 96 3 false [14, 3, 0] 37847743826162296744799371263 = true :=
  join union127 branch131 (by decide +kernel)

theorem union129 : scan bans 97 2 false [3, 0] 79228162514264337593543950335 = true :=
  join union125 union128 (by decide +kernel)

theorem union130 : scan bans 96 3 false [13, 3, 0] 11041355628864551734852190207 = true :=
  join branch132 branch133 (by decide +kernel)

theorem union131 : scan bans 97 3 false [13, 3, 0] 30848396257430636133238177791 = true :=
  join union130 branch134 (by decide +kernel)

theorem union132 : scan bans 98 2 false [3, 0] 158456325028528675187087900671 = true :=
  join union129 union131 (by decide +kernel)

theorem union133 : scan bans 97 3 false [12, 3, 0] 5219349493378347089492630511 = true :=
  join branch135 branch136 (by decide +kernel)

theorem union134 : scan bans 98 3 false [12, 3, 0] 25026390121944431487878618095 = true :=
  join union133 branch137 (by decide +kernel)

theorem union135 : scan bans 99 2 false [3, 0] 316912650057057350374175801343 = true :=
  join union132 union134 (by decide +kernel)

theorem union136 : scan bans 98 3 false [11, 3, 0] 41192965531156150999398219775 = true :=
  join branch138 branch139 (by decide +kernel)

theorem union137 : scan bans 99 3 false [11, 3, 0] 120421128045420488592942170111 = true :=
  join union136 branch140 (by decide +kernel)

theorem union138 : scan bans 100 2 false [3, 0] 633825300114114700748351602687 = true :=
  join union135 union137 (by decide +kernel)

theorem union139 : scan bans 99 3 false [10, 3, 0] 60310985736264277660645982207 = true :=
  join branch141 branch142 (by decide +kernel)

theorem union140 : scan bans 99 4 false [13, 10, 3, 0] 657658597349410064568418303 = true :=
  join branch143 branch144 (by decide +kernel)

theorem union141 : scan bans 100 3 false [10, 3, 0] 139539148250528615254189932543 = true :=
  join union139 union140 (by decide +kernel)

theorem union142 : scan bans 101 2 false [3, 0] 1267650600228229401496703205375 = true :=
  join union138 union141 (by decide +kernel)

theorem union143 : scan bans 99 3 false [9, 3, 0] 1344820176954162781256932335 = true :=
  join branch145 branch146 (by decide +kernel)

theorem union144 : scan bans 100 3 false [9, 3, 0] 159801145205482837968344833007 = true :=
  join union143 branch147 (by decide +kernel)

theorem union145 : scan bans 101 3 false [9, 3, 0] 476713795262540188342520634351 = true :=
  join union144 branch148 (by decide +kernel)

theorem union146 : scan bans 102 2 false [3, 0] 2535301200456458802993406410751 = true :=
  join union142 union145 (by decide +kernel)

theorem union147 : scan bans 99 3 false [8, 3, 0] 195001859768756977220452351 = true :=
  join branch149 branch150 (by decide +kernel)

theorem union148 : scan bans 100 3 false [8, 3, 0] 39809083116900925773992427519 = true :=
  join union147 branch151 (by decide +kernel)

theorem union149 : scan bans 101 3 false [8, 3, 0] 119037245631165263367536377855 = true :=
  join union148 branch152 (by decide +kernel)

theorem union150 : scan bans 102 3 false [8, 3, 0] 435949895688222613741712179199 = true :=
  join union149 branch153 (by decide +kernel)

theorem union151 : scan bans 103 2 false [3, 0] 5070602400912917605986812821503 = true :=
  join union146 union150 (by decide +kernel)

theorem union152 : scan bans 101 3 false [7, 3, 0] 7448574486330842786627059711 = true :=
  join branch154 branch155 (by decide +kernel)

theorem union153 : scan bans 102 3 false [7, 3, 0] 47062655743463011583399034879 = true :=
  join union152 branch156 (by decide +kernel)

theorem union154 : scan bans 103 3 false [7, 3, 0] 680887955857577712331750637567 = true :=
  join union153 branch157 (by decide +kernel)

theorem union155 : scan bans 104 2 false [3, 0] 10141204801825835211973625643007 = true :=
  join union151 union154 (by decide +kernel)

theorem union156 : scan bans 103 3 false [6, 3, 0] 638945130324800010190222515197 = true :=
  join branch158 branch159 (by decide +kernel)

theorem union157 : scan bans 104 3 false [6, 3, 0] 1906595730553029411686925720573 = true :=
  join union156 branch160 (by decide +kernel)

theorem union158 : scan bans 105 2 false [3, 0] 20282409603651670423947251286015 = true :=
  join union155 union157 (by decide +kernel)

theorem union159 : scan bans 99 4 false [22, 5, 3, 0] 1248328064956072776957951 = true :=
  join branch162 branch163 (by decide +kernel)

theorem union160 : scan bans 100 4 false [22, 5, 3, 0] 39933954292624206367555583 = true :=
  join union159 branch164 (by decide +kernel)

theorem union161 : scan bans 101 3 false [5, 3, 0] 195069153491137869664747519 = true :=
  join branch161 union160 (by decide +kernel)

theorem union162 : scan bans 102 3 false [5, 3, 0] 814039173133828007114309631 = true :=
  join union161 branch165 (by decide +kernel)

theorem union163 : scan bans 103 3 false [5, 3, 0] 10717559487416870206307303423 = true :=
  join union162 branch166 (by decide +kernel)

theorem union164 : scan bans 104 3 false [5, 3, 0] 89945722001681207799851253759 = true :=
  join union163 branch167 (by decide +kernel)

theorem union165 : scan bans 105 3 false [5, 3, 0] 2625246922458140010793257664511 = true :=
  join union164 branch168 (by decide +kernel)

theorem union166 : scan bans 106 2 false [3, 0] 40564819207303340847894502572031 = true :=
  join union158 union165 (by decide +kernel)

theorem union167 : scan bans 107 2 false [3, 0] 81129638414606681695789005144063 = true :=
  join union166 branch169 (by decide +kernel)

theorem union168 : scan bans 108 1 false [0] 162259276829213363391578010288127 = true :=
  join union118 union167 (by decide +kernel)

theorem union169 : scan bans 92 2 false [2, 0] 2475880078570760549798248447 = true :=
  join branch170 branch171 (by decide +kernel)

theorem union170 : scan bans 93 2 false [2, 0] 4951760157141521099596496895 = true :=
  join union169 branch172 (by decide +kernel)

theorem union171 : scan bans 94 2 false [2, 0] 9903520314283042199192993791 = true :=
  join union170 branch173 (by decide +kernel)

theorem union172 : scan bans 95 2 false [2, 0] 19807040628566084398385987583 = true :=
  join union171 branch174 (by decide +kernel)

theorem union173 : scan bans 93 3 false [15, 2, 0] 1503706560799938885646811135 = true :=
  join branch175 branch176 (by decide +kernel)

theorem union174 : scan bans 94 3 false [15, 2, 0] 3979586639370699435445059583 = true :=
  join union173 branch177 (by decide +kernel)

theorem union175 : scan bans 95 3 false [15, 2, 0] 8931346796512220535041556479 = true :=
  join union174 branch178 (by decide +kernel)

theorem union176 : scan bans 96 2 false [2, 0] 39614081257132168796771975167 = true :=
  join union172 union175 (by decide +kernel)

theorem union177 : scan bans 96 3 false [14, 2, 0] 11157581174765954218768465919 = true :=
  join branch179 branch180 (by decide +kernel)

theorem union178 : scan bans 97 2 false [2, 0] 79228162514264337593543950335 = true :=
  join union176 union177 (by decide +kernel)

theorem union179 : scan bans 92 3 false [13, 2, 0] 100301883504530546927599615 = true :=
  join branch181 branch182 (by decide +kernel)

theorem union180 : scan bans 93 3 false [13, 2, 0] 409786893325875615652380671 = true :=
  join union179 branch183 (by decide +kernel)

theorem union181 : scan bans 94 3 false [13, 2, 0] 1647726932611255890551504895 = true :=
  join union180 branch184 (by decide +kernel)

theorem union182 : scan bans 95 3 false [13, 2, 0] 11551247246894298089744498687 = true :=
  join union181 branch185 (by decide +kernel)

theorem union183 : scan bans 96 3 false [13, 2, 0] 31358287875460382488130486271 = true :=
  join union182 branch186 (by decide +kernel)

theorem union184 : scan bans 97 3 false [13, 2, 0] 70972369132592551284902461439 = true :=
  join union183 branch187 (by decide +kernel)

theorem union185 : scan bans 98 2 false [2, 0] 158456325028528675187087900671 = true :=
  join union178 union184 (by decide +kernel)

theorem union186 : scan bans 98 3 false [12, 2, 0] 138808052684646852483956604927 = true :=
  join branch188 branch189 (by decide +kernel)

theorem union187 : scan bans 99 2 false [2, 0] 316912650057057350374175801343 = true :=
  join union185 union186 (by decide +kernel)

theorem union188 : scan bans 94 3 false [11, 2, 0] 42141217901507996475719679 = true :=
  join branch190 branch191 (by decide +kernel)

theorem union189 : scan bans 95 3 false [11, 2, 0] 119512470356844263656914943 = true :=
  join union188 branch192 (by decide +kernel)

theorem union190 : scan bans 96 3 false [11, 2, 0] 1357452509642224538556039167 = true :=
  join union189 branch193 (by decide +kernel)

theorem union191 : scan bans 97 3 false [11, 2, 0] 6309212666783745638152536063 = true :=
  join union190 branch194 (by decide +kernel)

theorem union192 : scan bans 98 3 false [11, 2, 0] 26116253295349830036538523647 = true :=
  join union191 branch195 (by decide +kernel)

theorem union193 : scan bans 99 3 false [11, 2, 0] 105344415809614167630082473983 = true :=
  join union192 branch196 (by decide +kernel)

theorem union194 : scan bans 100 2 false [2, 0] 633825300114114700748351602687 = true :=
  join union187 union193 (by decide +kernel)

theorem union195 : scan bans 99 3 false [10, 2, 0] 125342370496532645854104780799 = true :=
  join branch197 branch198 (by decide +kernel)

theorem union196 : scan bans 100 3 false [10, 2, 0] 283798695525061321041192681471 = true :=
  join union195 branch199 (by decide +kernel)

theorem union197 : scan bans 101 2 false [2, 0] 1267650600228229401496703205375 = true :=
  join union194 union196 (by decide +kernel)

theorem union198 : scan bans 101 3 false [9, 2, 0] 327943026183849230183906148351 = true :=
  join branch200 branch201 (by decide +kernel)

theorem union199 : scan bans 102 2 false [2, 0] 2535301200456458802993406410751 = true :=
  join union197 union198 (by decide +kernel)

theorem union200 : scan bans 98 3 false [8, 2, 0] 1414986684461050350658387967 = true :=
  join branch202 branch203 (by decide +kernel)

theorem union201 : scan bans 99 3 false [8, 2, 0] 3890866763031810900456636415 = true :=
  join union200 branch204 (by decide +kernel)

theorem union202 : scan bans 100 3 false [8, 2, 0] 83119029277296148494000586751 = true :=
  join union201 branch205 (by decide +kernel)

theorem union203 : scan bans 101 3 false [8, 2, 0] 400031679334353498868176388095 = true :=
  join union202 branch206 (by decide +kernel)

theorem union204 : scan bans 102 3 false [8, 2, 0] 1033856979448468199616527990783 = true :=
  join union203 branch207 (by decide +kernel)

theorem union205 : scan bans 103 2 false [2, 0] 5070602400912917605986812821503 = true :=
  join union199 union204 (by decide +kernel)

theorem union206 : scan bans 97 3 false [7, 2, 0] 168744321532381032420999167 = true :=
  join branch208 branch209 (by decide +kernel)

theorem union207 : scan bans 98 3 false [7, 2, 0] 478229331353726101145780223 = true :=
  join union206 branch210 (by decide +kernel)

theorem union208 : scan bans 99 3 false [7, 2, 0] 1716169370639106376044904447 = true :=
  join union207 branch211 (by decide +kernel)

theorem union209 : scan bans 100 3 false [7, 2, 0] 6667929527780627475641401343 = true :=
  join union208 branch212 (by decide +kernel)

theorem union210 : scan bans 100 4 false [13, 7, 2, 0] 1240358481220419891954188287 = true :=
  join branch213 branch214 (by decide +kernel)

theorem union211 : scan bans 101 3 false [7, 2, 0] 85896092042044965069185351679 = true :=
  join union209 union210 (by decide +kernel)

theorem union212 : scan bans 102 3 false [7, 2, 0] 244352417070573640256273252351 = true :=
  join union211 branch215 (by decide +kernel)

theorem union213 : scan bans 103 3 false [7, 2, 0] 1512003017298803041752976457727 = true :=
  join union212 branch216 (by decide +kernel)

theorem union214 : scan bans 104 2 false [2, 0] 10141204801825835211973625643007 = true :=
  join union205 union213 (by decide +kernel)

theorem union215 : scan bans 100 4 false [19, 6, 2, 0] 3022855809046662889865215 = true :=
  join branch218 branch219 (by decide +kernel)

theorem union216 : scan bans 101 3 false [6, 2, 0] 1319658181052397781746974719 = true :=
  join branch217 union215 (by decide +kernel)

theorem union217 : scan bans 102 3 false [6, 2, 0] 80547820695316735375290925055 = true :=
  join union216 branch220 (by decide +kernel)

theorem union218 : scan bans 103 3 false [6, 2, 0] 2615849021151775538368697335807 = true :=
  join union217 branch221 (by decide +kernel)

theorem union219 : scan bans 103 4 false [7, 6, 2, 0] 1240962895094426937788989439 = true :=
  join branch222 branch223 (by decide +kernel)

theorem union220 : scan bans 104 3 false [6, 2, 0] 7686451422064693144355510157311 = true :=
  join union218 union219 (by decide +kernel)

theorem union221 : scan bans 105 2 false [2, 0] 20282409603651670423947251286015 = true :=
  join union214 union220 (by decide +kernel)

theorem union222 : scan bans 105 3 false [5, 2, 0] 5111000197847405476081370660863 = true :=
  join branch224 branch225 (by decide +kernel)

theorem union223 : scan bans 106 2 false [2, 0] 40564819207303340847894502572031 = true :=
  join union221 union222 (by decide +kernel)

theorem union224 : scan bans 102 3 false [4, 2, 0] 136018761597753526067396607 = true :=
  join branch226 branch227 (by decide +kernel)

theorem union225 : scan bans 103 3 false [4, 2, 0] 1373958800883133800966520831 = true :=
  join union224 branch228 (by decide +kernel)

theorem union226 : scan bans 104 3 false [4, 2, 0] 21180999429449218199352508415 = true :=
  join union225 branch229 (by decide +kernel)

theorem union227 : scan bans 105 3 false [4, 2, 0] 338093649486506568573528309759 = true :=
  join union226 branch230 (by decide +kernel)

theorem union228 : scan bans 106 3 false [4, 2, 0] 10479298451312341780547153952767 = true :=
  join union227 branch231 (by decide +kernel)

theorem union229 : scan bans 107 2 false [2, 0] 81129638414606681695789005144063 = true :=
  join union223 union228 (by decide +kernel)

theorem union230 : scan bans 101 4 false [25, 3, 2, 0] 2426115780574280228536319 = true :=
  join branch233 branch234 (by decide +kernel)

theorem union231 : scan bans 102 3 false [3, 2, 0] 31488739707774794284924927 = true :=
  join branch232 union230 (by decide +kernel)

theorem union232 : scan bans 103 3 false [3, 2, 0] 70174365935442927875522559 = true :=
  join union231 branch235 (by decide +kernel)

theorem union233 : scan bans 104 3 false [3, 2, 0] 224916870846115462237913087 = true :=
  join union232 branch236 (by decide +kernel)

theorem union234 : scan bans 105 3 false [3, 2, 0] 534401880667460530962694143 = true :=
  join union233 branch237 (by decide +kernel)

theorem union235 : scan bans 104 4 false [19, 3, 2, 0] 9674358035968826925907967 = true :=
  join branch238 branch239 (by decide +kernel)

theorem union236 : scan bans 105 4 false [19, 3, 2, 0] 319159367857313895650689023 = true :=
  join union235 branch240 (by decide +kernel)

theorem union237 : scan bans 106 3 false [3, 2, 0] 1772341919952840805861818367 = true :=
  join union234 union236 (by decide +kernel)

theorem union238 : scan bans 107 3 false [3, 2, 0] 20284181945571623264753113104383 = true :=
  join union237 branch241 (by decide +kernel)

theorem union239 : scan bans 108 2 false [2, 0] 162259276829213363391578010288127 = true :=
  join union229 union238 (by decide +kernel)

theorem union240 : scan bans 109 1 false [0] 324518553658426726783156020576255 = true :=
  join union168 union239 (by decide +kernel)

theorem union241 : scan bans 92 2 false [1, 0] 2475880078570760549798248447 = true :=
  join branch242 branch243 (by decide +kernel)

theorem union242 : scan bans 93 2 false [1, 0] 4951760157141521099596496895 = true :=
  join union241 branch244 (by decide +kernel)

theorem union243 : scan bans 93 3 false [17, 1, 0] 3926942878411289348014079999 = true :=
  join branch245 branch246 (by decide +kernel)

theorem union244 : scan bans 94 2 false [1, 0] 9903520314283042199192993791 = true :=
  join union242 union243 (by decide +kernel)

theorem union245 : scan bans 94 3 false [16, 1, 0] 6297760928062786748509323263 = true :=
  join branch247 branch248 (by decide +kernel)

theorem union246 : scan bans 95 2 false [1, 0] 19807040628566084398385987583 = true :=
  join union244 union245 (by decide +kernel)

theorem union247 : scan bans 95 3 false [15, 1, 0] 17418239807347819388916989951 = true :=
  join branch249 branch250 (by decide +kernel)

theorem union248 : scan bans 96 2 false [1, 0] 39614081257132168796771975167 = true :=
  join union246 union247 (by decide +kernel)

theorem union249 : scan bans 93 3 false [14, 1, 0] 1109768519686384158037245951 = true :=
  join branch251 branch252 (by decide +kernel)

theorem union250 : scan bans 94 3 false [14, 1, 0] 2347708558971764432936370175 = true :=
  join union249 branch253 (by decide +kernel)

theorem union251 : scan bans 95 3 false [14, 1, 0] 4823588637542524982734618623 = true :=
  join union250 branch254 (by decide +kernel)

theorem union252 : scan bans 96 3 false [14, 1, 0] 24630629266108609381120606207 = true :=
  join union251 branch255 (by decide +kernel)

theorem union253 : scan bans 97 2 false [1, 0] 79228162514264337593543950335 = true :=
  join union248 union252 (by decide +kernel)

theorem union254 : scan bans 96 3 false [13, 1, 0] 5224135040253045420115099647 = true :=
  join branch256 branch257 (by decide +kernel)

theorem union255 : scan bans 97 3 false [13, 1, 0] 44838216297385214216887074815 = true :=
  join union254 branch258 (by decide +kernel)

theorem union256 : scan bans 98 2 false [1, 0] 158456325028528675187087900671 = true :=
  join union253 union255 (by decide +kernel)

theorem union257 : scan bans 95 3 false [12, 1, 0] 2493923060310184746748477439 = true :=
  join branch259 branch260 (by decide +kernel)

theorem union258 : scan bans 96 3 false [12, 1, 0] 22300963688876269145134465023 = true :=
  join union257 branch261 (by decide +kernel)

theorem union259 : scan bans 97 3 false [12, 1, 0] 61915044946008437941906440191 = true :=
  join union258 branch262 (by decide +kernel)

theorem union260 : scan bans 98 3 false [12, 1, 0] 141143207460272775535450390527 = true :=
  join union259 branch263 (by decide +kernel)

theorem union261 : scan bans 99 2 false [1, 0] 316912650057057350374175801343 = true :=
  join union256 union260 (by decide +kernel)

theorem union262 : scan bans 95 3 false [11, 1, 0] 406866699952031098793361407 = true :=
  join branch264 branch265 (by decide +kernel)

theorem union263 : scan bans 96 3 false [11, 1, 0] 1025836719594721236242923519 = true :=
  join union262 branch266 (by decide +kernel)

theorem union264 : scan bans 97 3 false [11, 1, 0] 3501716798165481786041171967 = true :=
  join union263 branch267 (by decide +kernel)

theorem union265 : scan bans 98 3 false [11, 1, 0] 82729879312429819379585122303 = true :=
  join union264 branch268 (by decide +kernel)

theorem union266 : scan bans 99 3 false [11, 1, 0] 241186204340958494566673022975 = true :=
  join union265 branch269 (by decide +kernel)

theorem union267 : scan bans 100 2 false [1, 0] 633825300114114700748351602687 = true :=
  join union261 union266 (by decide +kernel)

theorem union268 : scan bans 99 3 false [10, 1, 0] 44729663259043489682359844863 = true :=
  join branch270 branch271 (by decide +kernel)

theorem union269 : scan bans 100 3 false [10, 1, 0] 361642313316100840056535646207 = true :=
  join union268 branch272 (by decide +kernel)

theorem union270 : scan bans 101 2 false [1, 0] 1267650600228229401496703205375 = true :=
  join union267 union269 (by decide +kernel)

theorem union271 : scan bans 98 3 false [9, 1, 0] 261214750520882631467335679 = true :=
  join branch273 branch274 (by decide +kernel)

theorem union272 : scan bans 99 3 false [9, 1, 0] 1499154789806262906366459903 = true :=
  join union271 branch275 (by decide +kernel)

theorem union273 : scan bans 100 3 false [9, 1, 0] 11402675104089305105559453695 = true :=
  join union272 branch276 (by decide +kernel)

theorem union274 : scan bans 101 3 false [9, 1, 0] 645227975218204005853911056383 = true :=
  join union273 branch277 (by decide +kernel)

theorem union275 : scan bans 102 2 false [1, 0] 2535301200456458802993406410751 = true :=
  join union270 union274 (by decide +kernel)

theorem union276 : scan bans 100 3 false [8, 1, 0] 660002662012344484711366655 = true :=
  join branch278 branch279 (by decide +kernel)

theorem union277 : scan bans 101 3 false [8, 1, 0] 10563522976295386683904360447 = true :=
  join union276 branch280 (by decide +kernel)

theorem union278 : scan bans 102 3 false [8, 1, 0] 1278214123204524788180607565823 = true :=
  join union277 branch281 (by decide +kernel)

theorem union279 : scan bans 103 2 false [1, 0] 5070602400912917605986812821503 = true :=
  join union275 union278 (by decide +kernel)

theorem union280 : scan bans 97 3 false [7, 1, 0] 16227231826760818365562879 = true :=
  join branch282 branch283 (by decide +kernel)

theorem union281 : scan bans 98 3 false [7, 1, 0] 54912858054428951956160511 = true :=
  join union280 branch284 (by decide +kernel)

theorem union282 : scan bans 99 3 false [7, 1, 0] 209655362965101486318551039 = true :=
  join union281 branch285 (by decide +kernel)

theorem union283 : scan bans 97 4 false [20, 7, 1, 0] 1663453593590832526524415 = true :=
  join branch286 branch287 (by decide +kernel)

theorem union284 : scan bans 98 4 false [20, 7, 1, 0] 6499156872049349225349119 = true :=
  join union283 branch288 (by decide +kernel)

theorem union285 : scan bans 99 4 false [20, 7, 1, 0] 16170563428966382622998527 = true :=
  join union284 branch289 (by decide +kernel)

theorem union286 : scan bans 100 3 false [7, 1, 0] 828625382607791623768113151 = true :=
  join union282 union285 (by decide +kernel)

theorem union287 : scan bans 101 3 false [7, 1, 0] 2066565421893171898667237375 = true :=
  join union286 branch290 (by decide +kernel)

theorem union288 : scan bans 102 3 false [7, 1, 0] 81294727936157509492211187711 = true :=
  join union287 branch291 (by decide +kernel)

theorem union289 : scan bans 100 4 false [8, 7, 1, 0] 302821750714015999328255 = true :=
  join branch292 branch293 (by decide +kernel)

theorem union290 : scan bans 101 4 false [8, 7, 1, 0] 1511747570328645174034431 = true :=
  join union289 branch294 (by decide +kernel)

theorem union291 : scan bans 102 4 false [8, 7, 1, 0] 620481767213018782623596543 = true :=
  join union290 branch295 (by decide +kernel)

theorem union292 : scan bans 103 3 false [7, 1, 0] 2616595928392616312485617598463 = true :=
  join union288 union291 (by decide +kernel)

theorem union293 : scan bans 104 2 false [1, 0] 10141204801825835211973625643007 = true :=
  join union279 union292 (by decide +kernel)

theorem union294 : scan bans 99 3 false [6, 1, 0] 118693730067876738917990399 = true :=
  join branch296 branch297 (by decide +kernel)

theorem union295 : scan bans 100 3 false [6, 1, 0] 428178739889221807642771455 = true :=
  join union294 branch298 (by decide +kernel)

theorem union296 : scan bans 101 3 false [6, 1, 0] 1047148759531911945092333567 = true :=
  join union295 branch299 (by decide +kernel)

theorem union297 : scan bans 102 3 false [6, 1, 0] 40661230016664080741864308735 = true :=
  join union296 branch300 (by decide +kernel)

theorem union298 : scan bans 101 4 false [11, 6, 1, 0] 58134616701648997703415 = true :=
  join branch301 branch302 (by decide +kernel)

theorem union299 : scan bans 102 4 false [11, 6, 1, 0] 619028154259391786447265527 = true :=
  join union298 branch303 (by decide +kernel)

theorem union300 : scan bans 103 3 false [6, 1, 0] 357573880073721431116040110079 = true :=
  join union297 union299 (by decide +kernel)

theorem union301 : scan bans 104 3 false [6, 1, 0] 5428176280986639037102852931583 = true :=
  join union300 branch304 (by decide +kernel)

theorem union302 : scan bans 105 2 false [1, 0] 20282409603651670423947251286015 = true :=
  join union293 union301 (by decide +kernel)

theorem union303 : scan bans 99 3 false [5, 1, 0] 88047342481483817598058495 = true :=
  join branch305 branch306 (by decide +kernel)

theorem union304 : scan bans 99 4 false [22, 5, 1, 0] 9674948331779185631559679 = true :=
  join branch307 branch308 (by decide +kernel)

theorem union305 : scan bans 100 3 false [5, 1, 0] 242789847392156351960449023 = true :=
  join union303 union304 (by decide +kernel)

theorem union306 : scan bans 101 3 false [5, 1, 0] 552274857213501420685230079 = true :=
  join union305 branch309 (by decide +kernel)

theorem union307 : scan bans 102 3 false [5, 1, 0] 3028154935784261970483478527 = true :=
  join union306 branch310 (by decide +kernel)

theorem union308 : scan bans 103 3 false [5, 1, 0] 22835195564350346368869466111 = true :=
  join union307 branch311 (by decide +kernel)

theorem union309 : scan bans 103 4 false [7, 5, 1, 0] 9672287369432145781063679 = true :=
  join branch312 branch313 (by decide +kernel)

theorem union310 : scan bans 104 3 false [5, 1, 0] 5093437596477267952355682287615 = true :=
  join union308 union309 (by decide +kernel)

theorem union311 : scan bans 105 3 false [5, 1, 0] 15234642398303103164329307930623 = true :=
  join union310 branch314 (by decide +kernel)

theorem union312 : scan bans 106 2 false [1, 0] 40564819207303340847894502572031 = true :=
  join union302 union311 (by decide +kernel)

theorem union313 : scan bans 100 3 false [4, 1, 0] 101605846949612927712231423 = true :=
  join branch315 branch316 (by decide +kernel)

theorem union314 : scan bans 101 3 false [4, 1, 0] 2577485925520373477510479871 = true :=
  join union313 branch317 (by decide +kernel)

theorem union315 : scan bans 102 3 false [4, 1, 0] 12481006239803415676703473663 = true :=
  join union314 branch318 (by decide +kernel)

theorem union316 : scan bans 100 4 false [14, 4, 1, 0] 40718269031862616719359 = true :=
  join branch319 branch320 (by decide +kernel)

theorem union317 : scan bans 101 4 false [14, 4, 1, 0] 4876421547490379315544063 = true :=
  join union316 branch321 (by decide +kernel)

theorem union318 : scan bans 102 4 false [14, 4, 1, 0] 24219234661324446110842879 = true :=
  join union317 branch322 (by decide +kernel)

theorem union319 : scan bans 103 3 false [4, 1, 0] 52095087496935584473475448831 = true :=
  join union315 union318 (by decide +kernel)

theorem union320 : scan bans 101 4 false [11, 4, 1, 0] 1770887431076116955135 = true :=
  join branch323 branch324 (by decide +kernel)

theorem union321 : scan bans 102 4 false [11, 4, 1, 0] 39549819294033278664703 = true :=
  join union320 branch325 (by decide +kernel)

theorem union322 : scan bans 103 4 false [11, 4, 1, 0] 19382362933128100073963519 = true :=
  join union321 branch326 (by decide +kernel)

theorem union323 : scan bans 104 3 false [4, 1, 0] 369007737553992934847651250175 = true :=
  join union319 union322 (by decide +kernel)

theorem union324 : scan bans 105 3 false [4, 1, 0] 1636658337782222336344354455551 = true :=
  join union323 branch327 (by decide +kernel)

theorem union325 : scan bans 106 3 false [4, 1, 0] 21919067941433892760291605741567 = true :=
  join union324 branch328 (by decide +kernel)

theorem union326 : scan bans 107 2 false [1, 0] 81129638414606681695789005144063 = true :=
  join union312 union325 (by decide +kernel)

theorem union327 : scan bans 100 4 false [26, 3, 1, 0] 3967082993515681332330495 = true :=
  join branch330 branch331 (by decide +kernel)

theorem union328 : scan bans 101 3 false [3, 1, 0] 13647934283398454020407295 = true :=
  join branch329 union327 (by decide +kernel)

theorem union329 : scan bans 102 3 false [3, 1, 0] 323132944104743522745188351 = true :=
  join union328 branch332 (by decide +kernel)

theorem union330 : scan bans 102 4 false [20, 3, 1, 0] 1511452422423465821208575 = true :=
  join branch333 branch334 (by decide +kernel)

theorem union331 : scan bans 103 3 false [3, 1, 0] 942102963747433660194750463 = true :=
  join union329 union330 (by decide +kernel)

theorem union332 : scan bans 104 3 false [3, 1, 0] 5893863120888954759791247359 = true :=
  join union331 branch335 (by decide +kernel)

theorem union333 : scan bans 105 3 false [3, 1, 0] 25700903749455039158177234943 = true :=
  join union332 branch336 (by decide +kernel)

theorem union334 : scan bans 102 4 false [14, 3, 1, 0] 47518812733875804962815 = true :=
  join branch337 branch338 (by decide +kernel)

theorem union335 : scan bans 103 4 false [14, 3, 1, 0] 349750267637533098639359 = true :=
  join union334 branch339 (by decide +kernel)

theorem union336 : scan bans 104 4 false [14, 3, 1, 0] 619319769910327670548201471 = true :=
  join union335 branch340 (by decide +kernel)

theorem union337 : scan bans 105 4 false [14, 3, 1, 0] 20426360398476412068934189055 = true :=
  join union336 branch341 (by decide +kernel)

theorem union338 : scan bans 106 3 false [3, 1, 0] 65314985006587207954949210111 = true :=
  join union333 union337 (by decide +kernel)

theorem union339 : scan bans 107 3 false [3, 1, 0] 40630134192309928055849451782143 = true :=
  join union338 branch342 (by decide +kernel)

theorem union340 : scan bans 108 2 false [1, 0] 162259276829213363391578010288127 = true :=
  join union326 union339 (by decide +kernel)

theorem union341 : scan bans 102 4 false [23, 2, 1, 0] 7083549724304467820543 = true :=
  join branch344 branch345 (by decide +kernel)

theorem union342 : scan bans 103 3 false [2, 1, 0] 87408642414675698082906111 = true :=
  join branch343 union341 (by decide +kernel)

theorem union343 : scan bans 104 3 false [2, 1, 0] 242151147325348232445296639 = true :=
  join union342 branch346 (by decide +kernel)

theorem union344 : scan bans 105 3 false [2, 1, 0] 2718031225896108782243545087 = true :=
  join union343 branch347 (by decide +kernel)

theorem union345 : scan bans 104 4 false [15, 2, 1, 0] 9690591170753691331330047 = true :=
  join branch348 branch349 (by decide +kernel)

theorem union346 : scan bans 105 4 false [15, 2, 1, 0] 87061843626089958512525311 = true :=
  join union345 branch350 (by decide +kernel)

theorem union347 : scan bans 106 3 false [2, 1, 0] 22525071854462193180629532671 = true :=
  join union344 union346 (by decide +kernel)

theorem union348 : scan bans 106 4 false [12, 2, 1, 0] 321968711493462280634367 = true :=
  join branch351 branch352 (by decide +kernel)

theorem union349 : scan bans 107 3 false [2, 1, 0] 180981396882990868367717433343 = true :=
  join union347 union348 (by decide +kernel)

theorem union350 : scan bans 108 3 false [2, 1, 0] 81310619811489672564156722577407 = true :=
  join union349 branch353 (by decide +kernel)

theorem union351 : scan bans 109 2 false [1, 0] 324518553658426726783156020576255 = true :=
  join union340 union350 (by decide +kernel)

theorem union352 : scan bans 110 1 false [0] 649037107316853453566312041152511 = true :=
  join union240 union351 (by decide +kernel)

theorem allDone : starts bans = true := union352

end RudinSmall.Dual
