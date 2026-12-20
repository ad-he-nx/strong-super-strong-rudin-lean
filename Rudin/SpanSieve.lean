/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.StencilProof

@[expose] public section


/-! Fast fixed-step check for 14 to 21 hits. Both roots of the
first two hits are odd. Write their difference as 2u. Then the
first gap d satisfies qd/4 = u (u+b) with b the initial root. -/
namespace Rudin.Span.Sieve
open Stencil
def startOK (q b : ℕ) (ms : List Mask) :=
  if 0 < b ∧ b < q ∧ Nat.gcd (b*b) q = 1 then
    thin 13 (keep (b*b) ms % 2^156)
  else true

def gapOK (q d : ℕ) (ms : List Mask) :=
  let t := q*d/4
  (List.range' 1 t.sqrt).all fun u =>
    if t%u = 0 then startOK q (t/u-u) ms else true

def check (q : ℕ) (ms : List Mask) :=
  ms.all (Mask.valid q) && (List.range' 1 18).all fun d => gapOK q d ms

theorem reject {n q b : ℕ} {v : ℕ → ℕ} {ms : List Mask}
    (r : Rival n (q:ℤ) ((b:ℤ)^2) v) (hf : FirstAt q n)
    (hb : 0 < b) (hb' : b < q) (hl : 13 ≤ n) (hu : n ≤ 20)
    (even : 2 ∣ q) (ht : check q ms = true) : False := by
  rw [check,Bool.and_eq_true] at ht
  have he : firstLimit n ≤ 18 := by interval_cases n <;> decide
  obtain ⟨hd,hg⟩ := r.first_gap hf
  obtain ⟨x,hx,eq⟩ := r.first_roots
  rw [Int.natAbs_natCast] at eq
  have ex : 2 ∣ x := by
    have e := dvd_mul_of_dvd_left even (v 1)
    rw [eq] at e
    rcases Nat.prime_two.dvd_mul.mp e with h|h
    · exact h
    · omega
  obtain ⟨u,rfl⟩ := ex
  have hup : 0 < u := by omega
  have e : q*v 1/4 = u*(u+b) := by
    rw [eq,show 2*u*(2*u+2*b)=4*(u*(u+b)) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have h₀ := List.all_eq_true.mp ht.2 (v 1) (List.mem_range'_1.mpr ⟨hd,by omega⟩)
  have h₁ : u ≤ (q*v 1/4).sqrt := Nat.le_sqrt.mpr (by
    rw [e];exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have h₂ := List.all_eq_true.mp h₀ u (List.mem_range'_1.mpr ⟨hup,by omega⟩)
  have hgcd : Nat.gcd (b*b) q = 1 := by
    simpa [Int.gcd_def,sq,Int.natAbs_mul] using Int.isCoprime_iff_gcd_eq_one.mp r.primitive
  have hm : q*v 1/4%u = 0 := Nat.mod_eq_zero_of_dvd ⟨_,e⟩
  have hdv : q*v 1/4/u = u+b := by rw [e,Nat.mul_div_cancel_left _ hup]
  simp only [hm,hdv,show u+b-u=b by omega,↓reduceIte,startOK,hb,hb',hgcd,and_self] at h₂
  apply thin_sound h₂ (v:=v) (fun i j h h' => r.rise i j h (by omega))
  intro i hi
  have hv := (r.le (by omega : i ≤ n) le_rfl).trans (r.short.trans
    (pos_strict.monotone hu))
  rw [show pos 20 = 155 by decide] at hv
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : v i < 156),Bool.true_and]
  apply keep_sound ht.1 (by omega)
  rw [←RudinABC.isSquare_intNatCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,←sq]
  exact r.hit _ (by omega)

end Rudin.Span.Sieve
