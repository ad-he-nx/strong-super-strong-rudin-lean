module

public import Pivot.SmallExtraCore
public import Pivot.SmallLadder

@[expose] public section

/-! Numerical part of the 101-place extra-hit mask. A single modular
ladder pair supplies D and E for the entire interval. -/
set_option autoImplicit false

namespace RudinEC.SmallExtra

/-- The tail after the highest one, in decreasing bit order. -/
def digits (m : ℕ) : List Bool :=
  (List.range m.log2).reverse.map (fun j => m.testBit j)

/-- Even a malformed expansion would only weaken the filter. -/
def byNumber (m : ℕ) (f : List Bool → ℕ) : ℕ :=
  let bits := digits m
  if number 1 bits = m then f bits else full

lemma byNumber_hit {m j : ℕ} (f : List Bool → ℕ) (hj : j < 101)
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

def testAt (U V B H : ℤ) (bits : List Bool) (t : QR × ℕ) : ℕ :=
  let w := chain (t.1.p:ℤ) U V B bits
  piece t.1 t.2 (H*w.2) (w.1-B*w.2)

def tableAt (U V B H : ℤ) (bits : List Bool) (t : Table) : ℕ :=
  let w := chain (t.firstQR.p:ℤ) U V B bits
  t.piece (H*w.2) (w.1-B*w.2)

private lemma root_witness {p n : ℤ} (ok : hasRoot p n = true) :
    ∃ r : ℤ, n ≡ r*r [ZMOD p] := by
  unfold hasRoot at ok
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp ok
  rw [decide_eq_true_eq] at hr
  exact ⟨(r:ℤ), hr.symm⟩

lemma testAt_hit (U V B H : ℤ) (bits : List Bool) (t : QR × ℕ)
    {i : ℤ} (lo : -50 ≤ i) (hi : i ≤ 50)
    (ok : hasRoot (t.1.p:ℤ)
      (extra B H i (chain (t.1.p:ℤ) U V B bits)) = true) :
    (testAt U V B H bits t).testBit (i+50).toNat = true := by
  let w := chain (t.1.p:ℤ) U V B bits
  exact piece_hit t.1 t.2 (D := H*w.2) (E := w.1-B*w.2) lo hi (root_witness ok)

lemma tableAt_hit (U V B H : ℤ) (bits : List Bool) (t : Table)
    {i : ℤ} (lo : -50 ≤ i) (hi : i ≤ 50)
    (ok : hasRoot (t.firstQR.p:ℤ)
      (extra B H i (chain (t.firstQR.p:ℤ) U V B bits)) = true) :
    (tableAt U V B H bits t).testBit (i+50).toNat = true := by
  let w := chain (t.firstQR.p:ℤ) U V B bits
  exact t.piece_hit (D := H*w.2) (E := w.1-B*w.2) lo hi (root_witness ok)

/-- Use a list of explicit mask and witness pairs for this row. -/
def extraMaskBits (b c d h : ℤ) (bits : List Bool) (ts : Tests) : ℕ :=
  intersect (testAt (b*(d-c)) (c*(d-b)) (b*c) (h*b*c*d) bits) ts

def extraMask (b c d h : ℤ) (m : ℕ) (ts : Tests) : ℕ :=
  byNumber m (fun bits => extraMaskBits b c d h bits ts)

/-- Use a list of shared tables with no multiplier-specific witnesses. -/
def tableMaskBits (b c d h : ℤ) (bits : List Bool) (ts : List Table) : ℕ :=
  intersect (tableAt (b*(d-c)) (c*(d-b)) (b*c) (h*b*c*d) bits) ts

def tableMask (b c d h : ℤ) (m : ℕ) (ts : List Table) : ℕ :=
  byNumber m (fun bits => tableMaskBits b c d h bits ts)

lemma extraMask_lt (b c d h : ℤ) (m : ℕ) (ts : Tests) :
    extraMask b c d h m ts < 2^101 := by
  refine lt_of_le_of_lt (b := full) ?_ (by decide)
  exact byNumber_le m (fun bits => extraMaskBits b c d h bits ts)
    (fun _ => intersect_le _ _)

lemma tableMask_lt (b c d h : ℤ) (m : ℕ) (ts : List Table) :
    tableMask b c d h m ts < 2^101 := by
  refine lt_of_le_of_lt (b := full) ?_ (by decide)
  exact byNumber_le m (fun bits => tableMaskBits b c d h bits ts)
    (fun _ => intersect_le _ _)

end RudinEC.SmallExtra
