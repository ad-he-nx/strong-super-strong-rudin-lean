/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanPacked

@[expose] public section


/-! A concrete certificate in the two different height regimes. These
are single entries. Neither is asserted to cover a full search. -/
namespace Rudin.Span.PackedDemo
open Elliptic Elliptic.Tables.PB
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def first : Entry := ⟨c1_2_4,1,4,2,3,56,[3,8]⟩
def second : Entry := ⟨c1_2_4,1,4,2,3,62,[3,8]⟩

theorem early_checked : Wheel.check first earlyRange 1 2 = true := by decide +kernel

theorem middle_checked : Wheel.check second middleRange 1 2 = true := by decide +kernel

theorem forbidden {n i j k t : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (lo : 21 ≤ n) (floor : 4*10^23 ≤ q.natAbs)
    {l m : ℕ} (hm : m ≤ n) (width : v m - v l ≤ 1800) (many : 21 ≤ m+1-l)
    (li : l ≤ i) (ij : i < j) (jk : j < k) (kt : k < t) (tm : t ≤ m)
    (one : v j-v i = 1) (two : v k-v i = 2) (four : v t-v i = 4) : False := by
  have he := Wheel.sound middleRange (fun _ _ => [second]) r (value_large r lo) floor
    hm width many li ij jk kt tm
  rw [one,two,four,Wheel.compile,Wheel.mask,middle_checked] at he
  simp [Wheel.mask,second] at he
  exact (by decide : ¬Nat.testBit 16 4 = false) he

end Rudin.Span.PackedDemo
