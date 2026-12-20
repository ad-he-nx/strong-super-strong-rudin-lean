/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanSweep
public import Rudin.SpanClass
public import Rudin.SpanBatch00
public import Rudin.SpanBatch01
public import Rudin.SpanBatch02
public import Rudin.SpanBatch03
public import Rudin.SpanBatch04
public import Rudin.SpanBatch05
public import Rudin.SpanBatch06
public import Rudin.SpanBatch07
public import Rudin.SpanBatch08
public import Rudin.SpanBatch09
public import Rudin.SpanBatch10
public import Rudin.SpanBatch11
public import Rudin.SpanBatch12
public import Rudin.SpanBatch13
public import Rudin.SpanBatch14
public import Rudin.SpanBatch15
public import Rudin.SpanBatch16

@[expose] public section


/-! Each theorem for a step checks the supplied square-residue
masks and every admissible first gap and root factorization. -/
namespace Rudin.Span
open RudinABC
namespace Sieve
set_option maxHeartbeats 3200000

theorem checked00 : Covered group00 := by
  intro q h
  simp only [group00,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok21840⟩
  · exact ⟨_,ok22440⟩
  · exact ⟨_,ok24024⟩
  · exact ⟨_,ok24360⟩
  · exact ⟨_,ok25080⟩
  · exact ⟨_,ok26040⟩
  · exact ⟨_,ok26520⟩
  · exact ⟨_,ok27720⟩
  · exact ⟨_,ok28560⟩
  · exact ⟨_,ok29640⟩

theorem checked01 : Covered group01 := by
  intro q h
  simp only [group01,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok30360⟩
  · exact ⟨_,ok31080⟩
  · exact ⟨_,ok31416⟩
  · exact ⟨_,ok31920⟩
  · exact ⟨_,ok32760⟩
  · exact ⟨_,ok34320⟩
  · exact ⟨_,ok34440⟩
  · exact ⟨_,ok35112⟩
  · exact ⟨_,ok35880⟩
  · exact ⟨_,ok36120⟩

theorem checked02 : Covered group02 := by
  intro q h
  simp only [group02,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok36960⟩
  · exact ⟨_,ok37128⟩
  · exact ⟨_,ok38280⟩
  · exact ⟨_,ok38640⟩
  · exact ⟨_,ok38760⟩
  · exact ⟨_,ok39480⟩
  · exact ⟨_,ok40920⟩
  · exact ⟨_,ok41496⟩
  · exact ⟨_,ok42504⟩
  · exact ⟨_,ok42840⟩

theorem checked03 : Covered group03 := by
  intro q h
  simp only [group03,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok43680⟩
  · exact ⟨_,ok44520⟩
  · exact ⟨_,ok44880⟩
  · exact ⟨_,ok45240⟩
  · exact ⟨_,ok46200⟩
  · exact ⟨_,ok46920⟩
  · exact ⟨_,ok47880⟩
  · exact ⟨_,ok48048⟩
  · exact ⟨_,ok48360⟩
  · exact ⟨_,ok48720⟩

theorem checked04 : Covered group04 := by
  intro q h
  simp only [group04,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok48840⟩
  · exact ⟨_,ok49560⟩
  · exact ⟨_,ok50160⟩
  · exact ⟨_,ok50232⟩
  · exact ⟨_,ok51240⟩
  · exact ⟨_,ok51480⟩
  · exact ⟨_,ok52080⟩
  · exact ⟨_,ok52440⟩
  · exact ⟨_,ok53040⟩
  · exact ⟨_,ok53592⟩

theorem checked05 : Covered group05 := by
  intro q h
  simp only [group05,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok54120⟩
  · exact ⟨_,ok54264⟩
  · exact ⟨_,ok54600⟩
  · exact ⟨_,ok55440⟩
  · exact ⟨_,ok56280⟩
  · exact ⟨_,ok56760⟩
  · exact ⟨_,ok57120⟩
  · exact ⟨_,ok57288⟩
  · exact ⟨_,ok57720⟩
  · exact ⟨_,ok57960⟩

theorem checked06 : Covered group06 := by
  intro q h
  simp only [group06,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok58344⟩
  · exact ⟨_,ok59160⟩
  · exact ⟨_,ok59280⟩
  · exact ⟨_,ok59640⟩
  · exact ⟨_,ok60720⟩
  · exact ⟨_,ok61320⟩
  · exact ⟨_,ok62040⟩
  · exact ⟨_,ok62160⟩
  · exact ⟨_,ok62832⟩
  · exact ⟨_,ok63240⟩

theorem checked07 : Covered group07 := by
  intro q h
  simp only [group07,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok63336⟩
  · exact ⟨_,ok63840⟩
  · exact ⟨_,ok63960⟩
  · exact ⟨_,ok64680⟩
  · exact ⟨_,ok65208⟩
  · exact ⟨_,ok65520⟩
  · exact ⟨_,ok65688⟩
  · exact ⟨_,ok66120⟩
  · exact ⟨_,ok66360⟩
  · exact ⟨_,ok67080⟩

theorem checked08 : Covered group08 := by
  intro q h
  simp only [group08,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok67320⟩
  · exact ⟨_,ok67704⟩
  · exact ⟨_,ok68376⟩
  · exact ⟨_,ok68640⟩
  · exact ⟨_,ok68880⟩
  · exact ⟨_,ok69720⟩
  · exact ⟨_,ok69960⟩
  · exact ⟨_,ok70224⟩
  · exact ⟨_,ok70680⟩
  · exact ⟨_,ok71400⟩

theorem checked09 : Covered group09 := by
  intro q h
  simp only [group09,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok71760⟩
  · exact ⟨_,ok72072⟩
  · exact ⟨_,ok72240⟩
  · exact ⟨_,ok73080⟩
  · exact ⟨_,ok73320⟩
  · exact ⟨_,ok73416⟩
  · exact ⟨_,ok73920⟩
  · exact ⟨_,ok74256⟩
  · exact ⟨_,ok74760⟩
  · exact ⟨_,ok75240⟩

theorem checked10 : Covered group10 := by
  intro q h
  simp only [group10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok75480⟩
  · exact ⟨_,ok75768⟩
  · exact ⟨_,ok76440⟩
  · exact ⟨_,ok76560⟩
  · exact ⟨_,ok77280⟩
  · exact ⟨_,ok77520⟩
  · exact ⟨_,ok77880⟩
  · exact ⟨_,ok78120⟩
  · exact ⟨_,ok78936⟩
  · exact ⟨_,ok78960⟩

theorem checked11 : Covered group11 := by
  intro q h
  simp only [group11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok79464⟩
  · exact ⟨_,ok79560⟩
  · exact ⟨_,ok79800⟩
  · exact ⟨_,ok80040⟩
  · exact ⟨_,ok80520⟩
  · exact ⟨_,ok80808⟩
  · exact ⟨_,ok81480⟩
  · exact ⟨_,ok81840⟩
  · exact ⟨_,ok82680⟩
  · exact ⟨_,ok82824⟩

theorem checked12 : Covered group12 := by
  intro q h
  simp only [group12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok82992⟩
  · exact ⟨_,ok83160⟩
  · exact ⟨_,ok83640⟩
  · exact ⟨_,ok84360⟩
  · exact ⟨_,ok84840⟩
  · exact ⟨_,ok85008⟩
  · exact ⟨_,ok85272⟩
  · exact ⟨_,ok85560⟩
  · exact ⟨_,ok85680⟩
  · exact ⟨_,ok85800⟩

theorem checked13 : Covered group13 := by
  intro q h
  simp only [group13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok86520⟩
  · exact ⟨_,ok86856⟩
  · exact ⟨_,ok87360⟩
  · exact ⟨_,ok87720⟩
  · exact ⟨_,ok88440⟩
  · exact ⟨_,ok88536⟩
  · exact ⟨_,ok88920⟩
  · exact ⟨_,ok89040⟩
  · exact ⟨_,ok89544⟩
  · exact ⟨_,ok89760⟩

theorem checked14 : Covered group14 := by
  intro q h
  simp only [group14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok89880⟩
  · exact ⟨_,ok90480⟩
  · exact ⟨_,ok91080⟩
  · exact ⟨_,ok91560⟩
  · exact ⟨_,ok92040⟩
  · exact ⟨_,ok92400⟩
  · exact ⟨_,ok92568⟩
  · exact ⟨_,ok93240⟩
  · exact ⟨_,ok93480⟩
  · exact ⟨_,ok93720⟩

theorem checked15 : Covered group15 := by
  intro q h
  simp only [group15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok93840⟩
  · exact ⟨_,ok93912⟩
  · exact ⟨_,ok94248⟩
  · exact ⟨_,ok94920⟩
  · exact ⟨_,ok95160⟩
  · exact ⟨_,ok95760⟩
  · exact ⟨_,ok95880⟩
  · exact ⟨_,ok96096⟩
  · exact ⟨_,ok96360⟩
  · exact ⟨_,ok96600⟩

theorem checked16 : Covered group16 := by
  intro q h
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,ok96720⟩
  · exact ⟨_,ok97440⟩
  · exact ⟨_,ok97680⟩
  · exact ⟨_,ok97944⟩
  · exact ⟨_,ok98040⟩
  · exact ⟨_,ok98280⟩
  · exact ⟨_,ok98952⟩
  · exact ⟨_,ok99120⟩
  · exact ⟨_,ok99528⟩
  · exact ⟨_,ok99960⟩

theorem all_checked : Covered candidates :=
  (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append checked00 checked01) checked02) checked03) checked04) checked05) checked06) checked07) checked08) checked09) checked10) checked11) checked12) checked13) checked14) checked15) checked16)

theorem complete100k : Complete 100000 :=
  fun q div hl hu hc => all_checked q (possible div hl hu hc)

end Sieve

variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}
theorem floor100k (r : Rival n q a v) : 100000 < q.natAbs :=
  Sieve.higher Sieve.complete100k (by decide) r

theorem bound100k (hN : 6 ≤ N) (hq : 0 < q) (hl : q ≤ 100000) :
    QZ N q a ≤ QZ N 24 1 :=
  local_bound hN hq (Sieve.clear Sieve.complete100k (by decide) (by omega))

theorem jump100k (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q ≤ 100000) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 :=
  local_scales hN hj hq (Sieve.clear Sieve.complete100k (by decide) (by omega))

theorem both100k (small : Above 100000) (window : SecondTest) :
    Strong ∧ SuperStrong ∧ AllScales :=
  from_arithmetic (reduce_first Sieve.complete100k (by decide) small) window

end Rudin.Span
