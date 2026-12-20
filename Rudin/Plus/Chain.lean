module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideChain.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Pivot.SmallNatChain
public import Rudin.Plus.Core
public import Pivot.SmallLadder

@[expose] public section

/-!
One projective ladder at a common multiple of the moduli for a row.
The divisibility guard makes the choice of common multiple irrelevant to soundness.
-/
set_option autoImplicit false
namespace RudinEC.SpanExtra

def guardedPiece (P : ℕ) (D E : ℤ) (t : Table) : ℕ :=
  if P % t.firstQR.p = 0 then t.piece D E else full

theorem guardedPiece_hit {P : ℕ} {D E i : ℤ} (t : Table)
    (lo : -155 ≤ i) (hi : i ≤ 155) (root : hasRoot P (D*(D+i*E)) = true) :
    (guardedPiece P D E t).testBit (i+155).toNat = true := by
  unfold guardedPiece
  split
  next h =>
    have d : (t.firstQR.p:ℤ) ∣ P :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h)
    apply Table.piece_hit t lo hi
    unfold hasRoot at root
    obtain ⟨r, _, hr⟩ := List.any_eq_true.mp root
    rw [decide_eq_true_eq] at hr
    exact ⟨(r:ℤ), Int.ModEq.of_dvd d hr.symm⟩
  exact full_hit (by omega)

def combined (P u v B H : ℕ) (bits : List Bool) (ts : List Table) : ℕ :=
  let w := fastChain P u v B bits
  intersect (guardedPiece P (H*w.2 : ℕ) ((w.1:ℤ)-(B*w.2 : ℕ))) ts

theorem combined_hit {P u v B H : ℕ} (bits : List Bool) (ts : List Table)
    {i : ℤ} (lo : -155 ≤ i) (hi : i ≤ 155)
    (root : hasRoot P (extra B H i (chain P u v B bits)) = true) :
    (combined P u v B H bits ts).testBit (i+155).toNat = true := by
  rw [← fastChain_eq P u v B bits] at root
  apply intersect_hit (by omega)
  intro t _
  apply guardedPiece_hit t lo hi
  push_cast
  exact root

def together (P b c d h m : ℕ) (ts : List Table) : ℕ :=
  if P = 0 then full else
  byNumber m (fun bits => combined P (b*(d-c)) (c*(d-b)) (b*c) (h*b*c*d) bits ts)

end RudinEC.SpanExtra
