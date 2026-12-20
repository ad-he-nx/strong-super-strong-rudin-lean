/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanSearch

@[expose] public section


/-! Two finite tables suffice, one for each of the two geometries in
the companion note. These are certificate data. No assertion about a
search program, primality oracle or rank calculation is assumed. -/
namespace Rudin.Span
open RudinABC Finset
namespace Search

def early (j : ℕ) (D : Masks) : Bool :=
  Test.scan (fun n => run D n (fun _ => pos n)) j (21-j)

def middle (D : Masks) : Bool := run D 20 (fun i => 90*i)

variable {j n q a : ℕ} {v : ℕ → ℕ} {D : Masks}

theorem early_reject (valid : ValidMasks earlyRange D) (pass : early j D = true)
    (r : Rival n q a v) (lo : 12 ≤ n) (hi : n ≤ 20) (hj : j ≤ n) : False := by
  have wid : pos n ≤ 156 := (pos_strict.monotone hi).trans (by decide)
  have he : n < j + (21-j) := by omega
  have ok := (Test.scan_iff _ _ _).mp pass n hj he
  have pk : Packet D n (fun _ => pos n) (fun i => v (0+i)-v 0) := by
    apply packet_of_block valid r (value_small r (by omega))
    · rw [Int.natAbs_natCast]
      exact step_floor r
    · omega
    · rw [Nat.zero_add]
      exact (Nat.sub_le _ _).trans (r.short.trans wid)
    · change 13 ≤ n+1
      omega
    · intro i hi
      rw [Nat.zero_add]
      exact (Nat.sub_le _ _).trans ((r.le hi le_rfl).trans r.short)
  exact Bool.false_ne_true ((sound pk).symm.trans ok)

/-- Smith's and Kravatskiy's anchored 21-mark construction.
Here the original progression remains available to the arithmetic test. -/
theorem anchored_prefix (r : Rival n q a v) (lo : 21 ≤ n) (hi : n ≤ 218) :
    ∃ j, j+20 ≤ n ∧ ∀ i, i ≤ 20 → v (j+i)-v j ≤ 90*i := by
  let f (i : ℕ) := (v i:ℤ) - 90*i
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image (range (n+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have size : j+20 ≤ n := by
    have e := mx 0 (mem_range.mpr (by omega))
    simp only [f,r.start,Nat.cast_zero,mul_zero,sub_zero] at e
    have w : v j < 90*(n-19) :=
      ((r.le hj' le_rfl).trans r.short).trans_lt (stride ⟨n,by omega⟩ lo)
    omega
  refine ⟨j,size,?_⟩
  intro i hi
  have h := mx (j+i) (mem_range.mpr (by omega))
  unfold f at h
  omega

theorem middle_reject (valid : ValidMasks middleRange D) (pass : middle D = true)
    (r : Rival n q a v) (lo : 21 ≤ n) (hi : n < 219) (dv : 8 ∣ q) : False := by
  obtain ⟨i,hi',h⟩ := anchored_prefix r lo (by omega)
  have floor := ((short_step r dv (by omega) hi).2.2 lo).1
  have pk : Packet D 20 (fun k => 90*k) (fun k => v (i+k)-v i) :=
    packet_of_block valid r (value_large r lo) (by rwa [Int.natAbs_natCast])
      hi' (h 20 le_rfl) (by decide) h
  exact Bool.false_ne_true ((sound pk).symm.trans pass)

theorem using_masks (_hj : 12 ≤ j) (init : Initial j)
    {A B : Masks} (ha : ValidMasks earlyRange A) (hb : ValidMasks middleRange B)
    (small : early j A = true) (wide : middle B = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨i,s,b,w,_,lo,hi,_,dv,t⟩ := canonical_step r
  have jle : j ≤ i := le_of_not_gt (fun h => init i t.many h t)
  by_cases h : i ≤ 20
  · exact early_reject ha small t lo h jle
  exact middle_reject hb wide t (by omega) hi (dvd_trans (by decide : 8 ∣ 24) dv)

end Search

/-- Row y, column x stores certificates for offsets (0,x,y,z).
Missing entries leave the corresponding candidate positions available. -/
abbrev Table := Array (Array (List Entry))
def lookup (t : Table) : Book := fun x y => ((t[y]?).getD #[])[x]?.getD []

structure Certificates where
  small : Table
  wide : Table

def Certificates.replay (data : Certificates) (j : ℕ) : Bool :=
  Search.early j (Entry.compile earlyRange (lookup data.small)) &&
  Search.middle (Entry.compile middleRange (lookup data.wide))

theorem Certificates.sound (data : Certificates) {j : ℕ} (hj : 12 ≤ j)
    (init : Initial j) (ok : data.replay j = true) : SpanLaw := by
  rw [Certificates.replay,Bool.and_eq_true] at ok
  exact Search.using_masks hj init (Entry.sound _ _) (Entry.sound _ _) ok.1 ok.2

theorem from_certificates (data : Certificates) (ok : data.replay 12 = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let h := data.sound le_rfl base ok
  ⟨strong_of_span h,super_of_span h,allScales_of_span h⟩

end Rudin.Span
