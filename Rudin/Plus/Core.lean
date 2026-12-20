module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideCore.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Pivot.SmallLadder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A whole interval of square tests by one mask shift

At offset i the required square residue is D*(D+i*E). A supplied
multiplier k = c*s*s must satisfy k*D*E ≡ 1. On success the required
bit has index k*D*D + i in the mask of c times the square residues.
The mask starts at offset -155. A failed check skips this modulus.
-/

set_option autoImplicit false
namespace RudinEC.SpanExtra

def full : ℕ := 2^311 - 1

lemma full_hit {j : ℕ} (hj : j < 311) : full.testBit j = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hj

/-- A reusable upper bound on the c-scaled square residues. Extra bits
are harmless. The last field is checked once for the entire table. -/
structure QR where
  p : ℕ
  c : ℕ
  mask : ℕ
  large : 311 ≤ p
  ok : (List.range p).all (fun r => mask.testBit ((c*r*r)%p)) = true

abbrev Tests := List (QR × ℕ)

lemma QR.positive (q : QR) : (0:ℤ) < q.p := by
  have h := q.large
  omega

/-- One cyclic shift, using only the first 311 positions of the result. -/
def rotate (q : QR) (z : ℤ) : ℕ :=
  (q.mask ||| (q.mask <<< q.p)) >>> (z % (q.p:ℤ)).toNat

private lemma repeat_hit {p M j : ℕ} (hi : j < p+p)
    (hit : M.testBit (j%p) = true) : (M ||| (M <<< p)).testBit j = true := by
  rw [Nat.testBit_or]
  by_cases low : j < p
  · rw [Nat.mod_eq_of_lt low] at hit
    simp [hit]
  have high : p ≤ j := by omega
  have red : j%p = j-p := by
    rw [Nat.mod_eq_sub_mod high, Nat.mod_eq_of_lt (show j-p < p by omega)]
  rw [red] at hit
  simp [Nat.testBit_shiftLeft, high, hit]

private lemma reduced (q : QR) (z : ℤ) :
    (z % (q.p:ℤ)).toNat < q.p ∧
      ((z % (q.p:ℤ)).toNat : ℤ) ≡ z [ZMOD (q.p:ℤ)] := by
  have eq := Int.toNat_of_nonneg (Int.emod_nonneg z q.positive.ne')
  constructor
  · rw [← Int.ofNat_lt, eq]
    exact Int.emod_lt_of_pos _ q.positive
  rw [eq]
  exact Int.mod_modEq _ _

lemma rotate_hit (q : QR) {j : ℕ} {z y : ℤ} (hj : j < 311)
    (h : z+(j:ℤ) ≡ (q.c:ℤ)*y*y [ZMOD (q.p:ℤ)]) :
    (rotate q z).testBit j = true := by
  let b := (z % (q.p:ℤ)).toNat
  let r := (y % (q.p:ℤ)).toNat
  obtain ⟨hb,eb⟩ := reduced q z
  obtain ⟨hr,er⟩ := reduced q y
  have eq : (b+j)%q.p = (q.c*r*r)%q.p := by
    change b+j ≡ q.c*r*r [MOD q.p]
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    exact (eb.add_right (j:ℤ)).trans (h.trans ((er.mul_left (q.c:ℤ)).mul er).symm)
  have bit : q.mask.testBit ((q.c*r*r)%q.p) = true :=
    List.all_eq_true.mp q.ok r (List.mem_range.mpr hr)
  rw [← eq] at bit
  have hb' : b < q.p := hb
  have hj' : j < q.p := lt_of_lt_of_le hj q.large
  have placed := repeat_hit (show b+j < q.p+q.p by omega) bit
  rw [rotate, Nat.testBit_shiftRight]
  exact placed

/-- s is a hint. The modular check controls whether it can exclude any
position. No primality or nonvanishing assumption is used. -/
def piece (q : QR) (s : ℕ) (D E : ℤ) : ℕ :=
  let k : ℤ := (q.c:ℤ)*s*s
  if k*(D*E) ≡ 1 [ZMOD (q.p:ℤ)] then rotate q (k*D*D-155) else full

lemma piece_hit (q : QR) (s : ℕ) {D E i : ℤ} (lo : -155 ≤ i) (hi : i ≤ 155)
    (hit : ∃ r : ℤ, D*(D+i*E) ≡ r*r [ZMOD (q.p:ℤ)]) :
    (piece q s D E).testBit (i+155).toNat = true := by
  let k : ℤ := (q.c:ℤ)*s*s
  have hj : (i+155).toNat < 311 := by omega
  change (if k*(D*E) ≡ 1 [ZMOD (q.p:ℤ)] then rotate q (k*D*D-155)
          else full).testBit (i+155).toNat = true
  by_cases hk : k*(D*E) ≡ 1 [ZMOD (q.p:ℤ)]
  · rw [if_pos hk]
    obtain ⟨r,hr⟩ := hit
    refine rotate_hit q (y := (s:ℤ)*r) hj ?_
    rw [Int.toNat_of_nonneg (show 0 ≤ i+155 by omega),
      show k*D*D-155+(i+155) = k*D*D+i by ring]
    have h := (hk.symm.mul_left i).add_left (k*D*D)
    rw [mul_one] at h
    apply h.trans
    rw [show k*D*D+i*(k*(D*E)) = k*(D*(D+i*E)) by ring]
    apply (hr.mul_left k).trans
    rw [show k*(r*r) = (q.c:ℤ)*((s:ℤ)*r)*((s:ℤ)*r) by unfold k; ring]
  rw [if_neg hk]
  exact full_hit hj

/-! ## An optional packed lookup of the hints -/

/-- Two certified masks at the same modulus. A field of ten bits in
codes selects a mask and a nine-bit natural. The fields need no proof. -/
structure Table where
  firstQR : QR
  secondQR : QR
  same : secondQR.p = firstQR.p
  codes : ℕ

def Table.pick (T : Table) (a : ℤ) : QR × ℕ :=
  let j := (a % (T.firstQR.p:ℤ)).toNat
  let u := (T.codes >>> (10*j)) % 1024
  if u < 512 then (T.firstQR, u) else (T.secondQR, u-512)

lemma Table.pick_p (T : Table) (a : ℤ) : (T.pick a).1.p = T.firstQR.p := by
  simp only [Table.pick]
  split <;> simp [T.same]

def Table.piece (T : Table) (D E : ℤ) : ℕ :=
  let w := T.pick (D*E)
  RudinEC.SpanExtra.piece w.1 w.2 D E

lemma Table.piece_hit (T : Table) {D E i : ℤ} (lo : -155 ≤ i) (hi : i ≤ 155)
    (hit : ∃ r : ℤ, D*(D+i*E) ≡ r*r [ZMOD (T.firstQR.p:ℤ)]) :
    (T.piece D E).testBit (i+155).toNat = true := by
  refine RudinEC.SpanExtra.piece_hit (T.pick (D*E)).1 (T.pick (D*E)).2
    (D := D) (E := E) lo hi ?_
  rw [Table.pick_p]
  exact hit

/-! ## Intersect selected moduli and clip to exactly 311 places -/

def intersect {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => full
  | x::xs => f x &&& intersect f xs

lemma intersect_hit {α : Type} {f : α → ℕ} {ts : List α} {j : ℕ}
    (hj : j < 311) (pass : ∀ t ∈ ts, (f t).testBit j = true) :
    (intersect f ts).testBit j = true := by
  induction ts with
  | nil => exact full_hit hj
  | cons x xs ih =>
    rw [intersect, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨pass x List.mem_cons_self, ih (fun t ht => pass t (List.mem_cons_of_mem x ht))⟩

lemma intersect_le {α : Type} (f : α → ℕ) (ts : List α) : intersect f ts ≤ full := by
  induction ts with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [intersect]
    refine le_trans ?_ ih
    apply Nat.and_le_right

end RudinEC.SpanExtra


namespace RudinEC.SpanExtra


/-- The tail after the highest one, in decreasing bit order. -/
def digits (m : ℕ) : List Bool :=
  (List.range m.log2).reverse.map (fun j => m.testBit j)

/-- Even a malformed expansion would only weaken the filter. -/
def byNumber (m : ℕ) (f : List Bool → ℕ) : ℕ :=
  let bits := digits m
  if number 1 bits = m then f bits else full

lemma byNumber_hit {m j : ℕ} (f : List Bool → ℕ) (hj : j < 311)
    (h : ∀ bits : List Bool, number 1 bits = m → (f bits).testBit j = true) :
    (byNumber m f).testBit j = true := by
  change (if number 1 (digits m) = m then f (digits m) else full).testBit j = true
  split
  · exact h _ (by assumption)
  · exact full_hit hj

lemma byNumber_le (m : ℕ) (f : List Bool → ℕ) (h : ∀ bits, f bits ≤ full) :
    byNumber m f ≤ full := by
  change (if number 1 (digits m) = m then f (digits m) else full) ≤ full
  split
  · exact h _
  · exact le_rfl


end RudinEC.SpanExtra
