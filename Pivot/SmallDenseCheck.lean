module

public import Pivot.SmallDense
public import Pivot.SmallPop

@[expose] public section

/-!
Short-window exclusion for masks in signed quartet coordinates. Position
j is stored at *increasing* bit index j+50. All intervals in the code are
half-open. The input mask can contain extra set bits.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinWindow

/-- Keep [a,a+w) and translate its first position to bit zero. -/
def denseBand (M a w : ℕ) : ℕ := (M >>> a) % 2^w

/-- An actual minimum has a set bit. Skip starts with a clear bit. -/
def denseStarts (M k w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, a =>
    (if (M >>> a) % 2 = 0 then true else sparse k (denseBand M a w)) &&
      denseStarts M k w n (a+1)

/-- A width-w list containing positions 50 and hd+50 starts in
[hd+51-w,51). Its whole support lies in [hd+51-w,50+w). -/
def denseScore (hd M k w : ℕ) : Bool :=
  if w ≤ hd then true else
    let a := hd+51-w
    if sparse k (denseBand M a (50+w-a)) then true else
      denseStarts M k w (51-a) a

/-- Literal widths are checked against RudinWindow.t in denseRows_at. -/
def denseRows (hd M : ℕ) : Bool :=
  denseScore hd M 5 7 &&
    (denseScore hd M 6 12 &&
    (denseScore hd M 7 15 &&
    (denseScore hd M 8 22 &&
    (denseScore hd M 9 26 &&
    (denseScore hd M 10 35 &&
    (denseScore hd M 11 40 &&
     denseScore hd M 12 51))))))

/-- True certifies exclusion. A false result has no converse here. -/
def denseCheck (hd M : ℕ) : Bool :=
  if sparse 5 (denseBand M hd (101-hd)) then true else denseRows hd M

/- The existing sparse_false uses indices 50-y. Here the union of
possible positions can be wider than 51, so use the same bit_stays
lemma and erase the minimum actual index at each step. -/
private theorem sparse_marked {k C : ℕ} (Y : Finset ℕ) (count : k ≤ Y.card)
    (marked : ∀ y ∈ Y, C.testBit y = true) : sparse k C = false := by
  induction k generalizing Y C with
  | zero => rfl
  | succ k ih =>
    have hy : Y.Nonempty := Finset.card_pos.mp (by omega)
    let x := Y.min' hy
    have hx : x ∈ Y := Finset.min'_mem Y hy
    have onBit := marked x hx
    have nz : C ≠ 0 := by intro e; simp [e] at onBit
    rw [sparse,if_neg nz]
    refine ih (Y:=Y.erase x) ?_ ?_
    · rw [Finset.card_erase_of_mem hx]
      omega
    · intro y h
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
      have xy : x ≤ y := Finset.min'_le Y _ mem
      exact bit_stays onBit (marked y mem) (lt_of_le_of_ne xy ne.symm)

private theorem denseBand_full {K k a w M : ℕ} (p : Fin K → ℕ) (mono : StrictMono p)
    (small : k ≤ K) (bits : ∀ i, M.testBit (p i) = true)
    (inside : ∀ i, a ≤ p i ∧ p i < a+w) :
    sparse k (denseBand M a w) = false := by
  let f : Fin K → ℕ := fun i => p i - a
  have inj : Function.Injective f := by
    intro i j e
    change p i - a = p j - a at e
    have l := (inside i).1
    have r := (inside j).1
    apply mono.injective
    omega
  refine sparse_marked (Finset.univ.image f) ?_ ?_
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact small
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,hi⟩ := inside i
    change ((M >>> a) % 2^w).testBit (p i - a) = true
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight,Nat.add_sub_of_le lo]
    exact ⟨by omega,bits i⟩

private theorem denseStarts_at {M k w x : ℕ} (bit : M.testBit x = true) (n : ℕ) :
    ∀ a : ℕ, a ≤ x → x < a+n → denseStarts M k w n a = true →
      sparse k (denseBand M x w) = true := by
  induction n with
  | zero =>
    intro a lo hi _
    omega
  | succ n ih =>
    intro a lo hi ok
    rw [denseStarts,Bool.and_eq_true] at ok
    by_cases e : a = x
    · subst a
      have onBit : (M >>> x).testBit 0 = true := by
        rw [Nat.testBit_shiftRight,add_zero,bit]
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_zero,Nat.div_one] at onBit
      have first := ok.1
      rw [if_neg (by omega : (M >>> x) % 2 ≠ 0)] at first
      exact first
    · exact ih (a+1) (by omega) (by omega) ok.2

private theorem denseRows_at {hd M K : ℕ} (many : 5 ≤ K) (few : K ≤ 12)
    (ok : denseRows hd M = true) : denseScore hd M K (t K) = true := by
  simp only [denseRows,Bool.and_eq_true] at ok
  obtain ⟨a,b,c,d,e,f,g,h⟩ := ok
  have casesK : K=5 ∨ K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 ∨ K=11 ∨ K=12 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h

/-- The least actual position is among the starts examined. -/
private theorem denseScore_excludes {K hd M w : ℕ} (p : Fin K → ℕ)
    (mono : StrictMono p) (bits : ∀ i, M.testBit (p i) = true)
    (pair : ∀ i l, p i < p l+w) (u v : Fin K)
    (zero : p u = 50) (last : p v = hd+50) (ok : denseScore hd M K w = true) : False := by
  have short : hd < w := by have z := pair v u; omega
  let a := hd+51-w
  have band (i : Fin K) : a ≤ p i ∧ p i < a+(50+w-a) := by
    have l := pair v i
    have r := pair i u
    unfold a
    omega
  have unionFull := denseBand_full p mono le_rfl bits band
  rw [denseScore,if_neg short.not_ge] at ok
  change (if sparse K (denseBand M a (50+w-a)) then true else
    denseStarts M K w (51-a) a) = true at ok
  rw [unionFull] at ok
  change denseStarts M K w (51-a) a = true at ok
  let z : Fin K := ⟨0,lt_of_le_of_lt (Nat.zero_le u.val) u.isLt⟩
  have first (i : Fin K) : p z ≤ p i :=
    mono.monotone (show z ≤ i from Nat.zero_le i.val)
  have start := (band z).1
  have stop : p z < a+(51-a) := by have l := first u; omega
  have one := denseStarts_at (k:=K) (w:=w) (bits z) (51-a) a start stop ok
  have full := denseBand_full p mono le_rfl bits (a:=p z) (w:=w)
    (fun i => ⟨first i,pair i z⟩)
  rw [full] at one
  contradiction

theorem denseCheck_excludes {F : RudinEC.Quad} {K M : ℕ} {j : Fin K → ℤ}
    (e : Dense F K j) (bits : ∀ i, M.testBit ((j i+50).toNat) = true)
    (checked : denseCheck (F.h*F.d).toNat M = true) : False := by
  let hd := (F.h*F.d).toNat
  let p : Fin K → ℕ := fun i => (j i+50).toNat
  have pos : 0 < F.h*F.d := mul_pos F.h0 F.d0
  have cast (i : Fin K) : (p i : ℤ) = j i + 50 := by
    have l := e.lo i
    exact Int.toNat_of_nonneg (by omega)
  have mono : StrictMono p := by
    intro i l lt
    have m := e.mono lt
    have x := cast i
    have y := cast l
    omega
  obtain ⟨u,hu⟩ := e.zero
  obtain ⟨v,hv⟩ := e.atD
  have zero : p u = 50 := by have x := cast u; omega
  have last : p v = hd+50 := by
    have x := cast v
    have y : (hd : ℤ) = F.h*F.d := Int.toNat_of_nonneg pos.le
    omega
  have pair (i l : Fin K) : p i < p l + t K := by
    have x := cast i
    have y := cast l
    have z := e.span i l
    omega
  have globalBand (i : Fin K) : hd ≤ p i ∧ p i < hd+(101-hd) := by
    have x := cast i
    have l := e.lo i
    have h := e.hi i
    have y : (hd : ℤ) = F.h*F.d := Int.toNat_of_nonneg pos.le
    omega
  have large := denseBand_full p mono e.many bits globalBand
  change denseCheck hd M = true at checked
  rw [denseCheck,large] at checked
  change denseRows hd M = true at checked
  exact denseScore_excludes p mono bits pair u v zero last (denseRows_at e.many e.few checked)

theorem denseCheck_false {F : RudinEC.Quad} {K M : ℕ} {j : Fin K → ℤ}
    (e : Dense F K j) (bits : ∀ i, M.testBit ((j i+50).toNat) = true) :
    denseCheck (F.h*F.d).toNat M = false := by
  cases ok : denseCheck (F.h*F.d).toNat M with
  | false => rfl
  | true => exact (denseCheck_excludes e bits ok).elim

end RudinSmall
