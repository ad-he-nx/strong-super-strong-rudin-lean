/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FiveColumns

@[expose] public section


/-! Completeness of the list of eligible multiples of 24. -/
namespace Rudin.Span.Sieve
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def group00 : List ℕ := [21840, 22440, 24024, 24360, 25080, 26040, 26520, 27720, 28560, 29640]
def group01 : List ℕ := [30360, 31080, 31416, 31920, 32760, 34320, 34440, 35112, 35880, 36120]
def group02 : List ℕ := [36960, 37128, 38280, 38640, 38760, 39480, 40920, 41496, 42504, 42840]
def group03 : List ℕ := [43680, 44520, 44880, 45240, 46200, 46920, 47880, 48048, 48360, 48720]
def group04 : List ℕ := [48840, 49560, 50160, 50232, 51240, 51480, 52080, 52440, 53040, 53592]
def group05 : List ℕ := [54120, 54264, 54600, 55440, 56280, 56760, 57120, 57288, 57720, 57960]
def group06 : List ℕ := [58344, 59160, 59280, 59640, 60720, 61320, 62040, 62160, 62832, 63240]
def group07 : List ℕ := [63336, 63840, 63960, 64680, 65208, 65520, 65688, 66120, 66360, 67080]
def group08 : List ℕ := [67320, 67704, 68376, 68640, 68880, 69720, 69960, 70224, 70680, 71400]
def group09 : List ℕ := [71760, 72072, 72240, 73080, 73320, 73416, 73920, 74256, 74760, 75240]
def group10 : List ℕ := [75480, 75768, 76440, 76560, 77280, 77520, 77880, 78120, 78936, 78960]
def group11 : List ℕ := [79464, 79560, 79800, 80040, 80520, 80808, 81480, 81840, 82680, 82824]
def group12 : List ℕ := [82992, 83160, 83640, 84360, 84840, 85008, 85272, 85560, 85680, 85800]
def group13 : List ℕ := [86520, 86856, 87360, 87720, 88440, 88536, 88920, 89040, 89544, 89760]
def group14 : List ℕ := [89880, 90480, 91080, 91560, 92040, 92400, 92568, 93240, 93480, 93720]
def group15 : List ℕ := [93840, 93912, 94248, 94920, 95160, 95760, 95880, 96096, 96360, 96600]
def group16 : List ℕ := [96720, 97440, 97680, 97944, 98040, 98280, 98952, 99120, 99528, 99960]

def candidates : List ℕ := group00 ++ group01 ++ group02 ++ group03 ++ group04 ++ group05 ++ group06 ++ group07 ++ group08 ++ group09 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16

def testClass (i : ℕ) :=
  if 5 ≤ columns (24*i) then decide (24*i ∈ candidates) else true

def scanned (a b : ℕ) := (List.range' a b).all testClass

theorem merge {a b k : ℕ} (u : scanned a b = true) (v : scanned (a+b) k = true) :
    scanned a (b+k) = true := by
  unfold scanned at *
  rw [←List.range'_append_1,List.all_append,u,v]
  rfl

theorem block00 : scanned 834 200 = true := by decide +kernel
theorem block01 : scanned 1034 200 = true := by decide +kernel
theorem block02 : scanned 1234 200 = true := by decide +kernel
theorem block03 : scanned 1434 200 = true := by decide +kernel
theorem block04 : scanned 1634 200 = true := by decide +kernel
theorem block05 : scanned 1834 200 = true := by decide +kernel
theorem block06 : scanned 2034 200 = true := by decide +kernel
theorem block07 : scanned 2234 200 = true := by decide +kernel
theorem block08 : scanned 2434 200 = true := by decide +kernel
theorem block09 : scanned 2634 200 = true := by decide +kernel
theorem block10 : scanned 2834 200 = true := by decide +kernel
theorem block11 : scanned 3034 200 = true := by decide +kernel
theorem block12 : scanned 3234 200 = true := by decide +kernel
theorem block13 : scanned 3434 200 = true := by decide +kernel
theorem block14 : scanned 3634 200 = true := by decide +kernel
theorem block15 : scanned 3834 200 = true := by decide +kernel
theorem block16 : scanned 4034 133 = true := by decide +kernel

theorem scanned_all : scanned 834 3333 = true :=
  (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge block00 block01) block02) block03) block04) block05) block06) block07) block08) block09) block10) block11) block12) block13) block14) block15) block16)

theorem possible {q : ℕ} (div : 24 ∣ q) (hl : 20001 ≤ q) (hu : q ≤ 100000)
    (hc : 5 ≤ columns q) : q ∈ candidates := by
  obtain ⟨i,rfl⟩ := div
  have h := List.all_eq_true.mp scanned_all i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  rwa [testClass,ite_eq_left hc,decide_eq_true_eq] at h

end Rudin.Span.Sieve
