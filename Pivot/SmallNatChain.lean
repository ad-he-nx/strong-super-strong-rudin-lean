module

public import Pivot.SmallLadder

@[expose] public section

/-!
The division-free ladder of Pivot.SmallLadder, evaluated in naturals.
The underlying differential formulas are those in Pivot.SmallDifferential,
which credits Stoll's homogeneous addSubMap identity.
A difference occurs only under a square. The two truncated differences
sum to its absolute value, and the cast recovers the signed square.
The equality holds simultaneously on both coordinates of both registers.
-/
set_option autoImplicit false
namespace RudinEC
namespace NatChain

abbrev Coord := ℕ × ℕ

def sqdiff (a b : ℕ) : ℕ :=
  let d := (a-b) + (b-a)
  d*d

def twice (P u v : ℕ) (a : Coord) : Coord :=
  (sqdiff (a.1*a.1) (u*v*a.2*a.2) % P,
    4*a.1*a.2*(a.1+u*a.2)*(a.1+v*a.2) % P)

def addPair (P u v B : ℕ) (a b : Coord) : Coord :=
  (sqdiff (a.1*b.1) (u*v*a.2*b.2) % P,
    (B * sqdiff (a.1*b.2) (a.2*b.1)) % P)

def advance (P u v B : ℕ) (t : Coord × Coord) (bit : Bool) : Coord × Coord :=
  let w := addPair P u v B t.1 t.2
  if bit then (w,twice P u v t.2) else (twice P u v t.1,w)

def embed (a : Coord) : Pair := ((a.1:ℤ), (a.2:ℤ))

def embedState (t : Coord × Coord) : Pair × Pair := (embed t.1, embed t.2)

lemma sqdiff_cast (a b : ℕ) : (sqdiff a b : ℤ) = ((a:ℤ) - b)^2 := by
  rcases le_total a b with h | h
  · simp only [sqdiff, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_mul, Nat.cast_sub h]
    ring
  · simp only [sqdiff, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_mul, Nat.cast_sub h]
    ring

lemma embed_twice (P u v : ℕ) (a : Coord) :
    embed (twice P u v a) = dbl P u v (embed a) := by
  simp only [embed, twice, dbl, xNum, denom, Int.natCast_mod, sqdiff_cast,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

lemma embed_adjacent (P u v B : ℕ) (a b : Coord) :
    embed (addPair P u v B a b) = diff P u v B (embed a) (embed b) := by
  simp only [embed, addPair, diff, xNum, xDen, Int.natCast_mod, Nat.cast_mul, sqdiff_cast]

lemma embed_advance (P u v B : ℕ) (t : Coord × Coord) (bit : Bool) :
    embedState (advance P u v B t bit) = step P u v B (embedState t) bit := by
  cases bit
  · exact Prod.ext (embed_twice P u v t.1) (embed_adjacent P u v B t.1 t.2)
  · exact Prod.ext (embed_adjacent P u v B t.1 t.2) (embed_twice P u v t.2)

lemma embed_fold (P u v B : ℕ) (bits : List Bool) (t : Coord × Coord) :
    embedState (bits.foldl (advance P u v B) t) =
      bits.foldl (step P u v B) (embedState t) := by
  induction bits generalizing t with
  | nil => rfl
  | cons bit bits ih =>
    change embedState (bits.foldl (advance P u v B) (advance P u v B t bit)) =
      bits.foldl (step P u v B) (step P u v B (embedState t) bit)
    rw [ih, embed_advance]

end NatChain

/-- Use the original order and the original initial denominator, including
on an empty bit list at modulus one. -/
def fastChain (P u v B : ℕ) (bits : List Bool) : ℕ × ℕ :=
  let e := (B % P, (1:ℕ))
  (bits.foldl (NatChain.advance P u v B) (e,NatChain.twice P u v e)).1

theorem fastChain_eq (P u v B : ℕ) (bits : List Bool) :
    NatChain.embed (fastChain P u v B bits) = chain P u v B bits := by
  let e : NatChain.Coord := (B % P, (1:ℕ))
  have start : NatChain.embed e = ((B:ℤ) % P, (1:ℤ)) := by
    simp only [NatChain.embed, e, Int.natCast_mod, Nat.cast_one]
  have h := NatChain.embed_fold P u v B bits (e, NatChain.twice P u v e)
  have initial : NatChain.embedState (e, NatChain.twice P u v e) =
      (((B:ℤ) % P, (1:ℤ)), dbl P u v ((B:ℤ) % P, (1:ℤ))) := by
    change (NatChain.embed e, NatChain.embed (NatChain.twice P u v e)) = _
    rw [NatChain.embed_twice, start]
  rw [initial] at h
  exact congrArg Prod.fst h

theorem fastChain_mod {P : ℕ} (hp : 0 < P) (u v B : ℕ) (bits : List Bool) :
    ((fastChain P u v B bits).1 : ℤ) ≡ (chain P u v B bits).1 [ZMOD (P:ℤ)] ∧
    ((fastChain P u v B bits).2 : ℤ) ≡ (chain P u v B bits).2 [ZMOD (P:ℤ)] := by
  -- The caller supplies positivity for subsequent modular tests.
  clear hp
  rw [← fastChain_eq P u v B bits]
  exact ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩

end RudinEC
