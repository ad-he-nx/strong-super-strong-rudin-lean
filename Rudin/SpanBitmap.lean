/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanReverse
public import Rudin.SpanPackedDemo

@[expose] public section


/-!
Reference decoder of the decision stream in proof/audit/window.bits.
For each diameter d the order is c then b, taking primitive triples
with b+c ≤ d. Every diameter ends on a byte boundary.
Reversing the row bits matches the shifts of Reverse.dfs.
The logical certificate consists of the validity of the marked bits
and the result of the search. No file or external computation is trusted.
-/
namespace Rudin.Span.Bitmap
open RudinABC Layers
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def width (d c b : ℕ) : ℕ :=
  ((List.range b).filter fun i => decide (0 < i ∧ i < c ∧ i+c ≤ d ∧
    Nat.gcd i (Nat.gcd c d) = 1)).length

def before (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => before d c + width d c c

def base : ℕ → ℕ
  | 0 => 0
  | d+1 => base d + (before d d + 7)/8

def readFlag (a : Array ℕ) (b c d : ℕ) : Bool :=
  let j := before d c + width d c b
  ((a[base d + j/8]?).getD 0).testBit (j%8)

def flagged (a : Array ℕ) (x y z : ℕ) : Bool :=
  let h := Nat.gcd x (Nat.gcd y z)
  if x+y ≤ z then readFlag a (x/h) (y/h) (z/h)
  else readFlag a ((z-y)/h) ((z-x)/h) (z/h)

def makeRow (a : Array ℕ) (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | z+1 =>
      (if y < z+1 ∧ flagged a x y (z+1) = true then 2^(1800-(z+1)) else 0) |||
        makeRow a x y z

def board (a : Array ℕ) : Masks := fun b c => makeRow a b c 1800

theorem member {a : Array ℕ} {x y z k : ℕ} (hk : k ≤ 1800) (hz : z ≤ 1800)
    (mark : (makeRow a x y k).testBit (1800-z) = true) : flagged a x y z = true := by
  induction k with
  | zero => simp [makeRow] at mark
  | succ k ih =>
    rw [makeRow,Nat.testBit_or,Bool.or_eq_true] at mark
    rcases mark with bit|bit
    · split at bit
      next h =>
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
        rw [show z = k+1 by omega, h.2]
      next => simp at bit
    · exact ih (by omega) bit

def Arithmetic (a : Array ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q b : ℤ⦄ ⦃v : ℕ → ℕ⦄, Rival n q b v → 21 ≤ n → 4*10^23 ≤ q.natAbs →
  ∀ ⦃l : ℕ⦄, l+20 ≤ n → v (l+20)-v l ≤ 1800 →
  ∀ ⦃i j k t : ℕ⦄, l ≤ i → i < j → j < k → k < t → t ≤ l+20 →
  flagged a (v j-v i) (v k-v i) (v t-v i) = false

def covers (a : Array ℕ) (D : Masks) : Bool :=
  Test.scan (fun x => Test.scan (fun y => Test.scan (fun z =>
    !flagged a x y z || (D x y).testBit z) (y+1) (1800-y)) (x+1) (1799-x)) 1 1798

theorem certificates {a : Array ℕ} {w : Table}
    (pass : covers a (Wheel.compile middleRange (lookup w)) = true) : Arithmetic a := by
  intro n q b v r lo floor l hi bound i j k t li ij jk kt tm
  have ban := Wheel.sound middleRange (lookup w) r (value_large r lo) floor hi
    bound (by change 21 ≤ l+20+1-l;omega) li ij jk kt tm
  have e := r.le li (by omega)
  have f := r.le tm hi
  have p := r.rise i j ij (by omega)
  have s := r.rise j k jk (by omega)
  have h := r.rise k t kt (by omega)
  rw [covers,Test.scan_iff] at pass
  have rx := pass (v j-v i) (by omega) (by omega)
  rw [Test.scan_iff] at rx
  have ry := rx (v k-v i) (by omega) (by omega)
  rw [Test.scan_iff] at ry
  have rz := ry (v t-v i) (by omega) (by omega)
  simpa only [ban,Bool.or_false,Bool.not_eq_true'] using rz

theorem rule (init : Initial 21) {a : Array ℕ} (sound : Arithmetic a)
    (checked : Reverse.allBranches (board a) = true) : Strong ∧ SuperStrong ∧ AllScales := by
  have law : SpanLaw := by
    intro n _ q b v r
    obtain ⟨m,s,c,u,_,_,hi,_,dv,z⟩ := canonical_step r
    have low : 21 ≤ m := le_of_not_gt fun h => init _ z.many h z
    have floor := ((short_step z (dvd_trans (by decide : 8 ∣ 24) dv) (by omega) hi).2.2 low).1
    obtain ⟨l,hl,limit⟩ := Search.anchored_prefix z low (by omega)
    let w (i : Fin 21) := u (l+i.val)-u l
    have ge (i : Fin 21) : u l ≤ u (l+i.val) := z.le (by omega) (by omega)
    have mono : StrictMono w := by
      intro i j ij
      have := z.rise (l+i.val) (l+j.val) (by have := Fin.lt_def.mp ij;omega) (by omega)
      have := ge i
      unfold w
      omega
    refine Reverse.complete (s:=w) ?_ mono (Nat.sub_self _) (fun i => limit _ (by omega)) checked
    rintro _ _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ⟨t,rfl⟩ ij jk kt top
    have ij' := Fin.lt_def.mp (mono.lt_iff_lt.mp ij)
    have jk' := Fin.lt_def.mp (mono.lt_iff_lt.mp jk)
    have kt' := Fin.lt_def.mp (mono.lt_iff_lt.mp kt)
    apply Bool.eq_false_iff.mpr
    intro bad
    have h := member (a:=a) (k:=1800) (x:=w j-w i) (y:=w k-w i)
      (z:=w t-w i) le_rfl (by omega) bad
    unfold w at h
    simp only [Nat.sub_sub_sub_cancel_right (ge i)] at h
    have e := sound z low (by rwa [Int.natAbs_natCast]) hl (limit 20 le_rfl)
      (i:=l+i.val) (j:=l+j.val) (k:=l+k.val) (t:=l+t.val)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Bool.false_ne_true (e.symm.trans h)
  exact ⟨strong_of_span law,super_of_span law,allScales_of_span law⟩

/-- Only the first two bytes of the actual decision stream, d=3,4. -/
def start : Array ℕ := #[0,1]

theorem test : flagged start 1 2 3 = false ∧ flagged start 1 2 4 = true ∧
    flagged start 2 3 4 = true ∧ flagged start 3 6 12 = true ∧
    flagged start 4 6 8 = true ∧ flagged start 1 3 4 = false := by decide +kernel

theorem example_bit {n i j k t : ℕ} {q a : ℤ} {v : ℕ → ℕ}
    (r : Rival n q a v) (lo : 21 ≤ n) (floor : 4*10^23 ≤ q.natAbs)
    {l m : ℕ} (hm : m ≤ n) (width : v m - v l ≤ 1800) (many : 21 ≤ m+1-l)
    (li : l ≤ i) (ij : i < j) (jk : j < k) (kt : k < t) (tm : t ≤ m)
    (one : v j-v i = 1) (two : v k-v i = 2) (four : v t-v i = 4) :
    flagged start (v j-v i) (v k-v i) (v t-v i) = false :=
  (PackedDemo.forbidden r lo floor hm width many li ij jk kt tm one two four).elim

end Rudin.Span.Bitmap
