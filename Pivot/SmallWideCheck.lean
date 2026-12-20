module

public import Pivot.SmallPop
public import Pivot.WindowBenchmark

@[expose] public section

/-!
Increasing bits for signed offsets −154 through 154. Adapt the marked
bit and band arguments from Pivot.SmallDenseCheck using SmallPop.bit_stays.
The mandatory positions 0 and hd constrain the possible interval starts.
A group of starts is cleared in one test if its union is already sparse.

The widths are the Kravatskiy thresholds in Pivot.WindowBenchmark. That
module credits @vincentkoc for the canonical window parametrization.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinWindow

/-- The window contains the quartet endpoints. Their actual presence
among the hits is allowed but unnecessary for the counting argument. -/
structure WideDense (hd K : ℕ) (n : Fin K → ℤ) : Prop where
  many : 13 ≤ K
  few : K ≤ 21
  mono : StrictMono n
  window : ∃ a : ℤ, a ≤ 0 ∧ (hd:ℤ) < a + (t K:ℤ) ∧
    ∀ i, a ≤ n i ∧ n i < a + (t K:ℤ)

theorem WideDense.of_marks {K hd : ℕ} {n : Fin K → ℤ}
    (many : 13 ≤ K) (few : K ≤ 21) (mono : StrictMono n)
    (span : ∀ i j, n i - n j < (t K:ℤ))
    (zero : ∃ i, n i = 0) (last : ∃ i, n i = (hd:ℤ)) : WideDense hd K n := by
  obtain ⟨u,hu⟩ := zero
  obtain ⟨v,hv⟩ := last
  let z : Fin K := ⟨0, by omega⟩
  have first (i : Fin K) : n z ≤ n i := mono.monotone (show z ≤ i from Nat.zero_le i.val)
  refine ⟨many, few, mono, ⟨n z, (first u).trans_eq hu, ?_, ?_⟩⟩
  · have s := span v z
    omega
  · intro i
    have s := span i z
    exact ⟨first i, by omega⟩

theorem wide_cap {K : ℕ} (few : K ≤ 21) : t K ≤ 155 :=
  (ordered.monotone (Nat.sub_le_sub_right few 1)).trans (by decide)

theorem WideDense.limits {K hd : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (i : Fin K) : (hd:ℤ)-154 ≤ n i ∧ n i ≤ 154 := by
  obtain ⟨a,lo,hi,inside⟩ := e.window
  obtain ⟨l,h⟩ := inside i
  have cap := wide_cap e.few
  omega

def wideBand (M a w : ℕ) : ℕ := (M >>> a) % 2^w

/-- For n starts beginning at a, first count the bits in their union.
Split only when the union fails the test. The depth-zero result also
requires sparsity, so a depth change cannot introduce a false exclusion. -/
def wideStarts (M k w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, n => sparse k (wideBand M a (w+n-1))
  | d+1, a, n =>
    if sparse k (wideBand M a (w+n-1)) then true else
    if n ≤ 1 then false else
      wideStarts M k w d a (n/2) && wideStarts M k w d (a+n/2) (n-n/2)

/-- Starts are [hd+155−w,155). Eight halvings suffice for 155 starts. -/
def wideScore (hd M k w : ℕ) : Bool :=
  if w ≤ hd then true else
    let a := hd+155-w
    wideStarts M k w 8 a (155-a)

def wideRows (hd M : ℕ) : Bool :=
  wideScore hd M 13 57 &&
    (wideScore hd M 14 70 &&
    (wideScore hd M 15 77 &&
    (wideScore hd M 16 92 &&
    (wideScore hd M 17 100 &&
    (wideScore hd M 18 117 &&
    (wideScore hd M 19 126 &&
    (wideScore hd M 20 145 &&
    wideScore hd M 21 155)))))))

/-- True certifies exclusion. Extra set bits are permitted. -/
def wideCheck (hd M : ℕ) : Bool :=
  if sparse 13 (wideBand M hd (309-hd)) then true else wideRows hd M

private theorem wide_marked {k C : ℕ} (Y : Finset ℕ) (count : k ≤ Y.card)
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

private theorem wideBand_full {K k a w M : ℕ} (p : Fin K → ℕ) (mono : StrictMono p)
    (small : k ≤ K) (bits : ∀ i, M.testBit (p i) = true)
    (inside : ∀ i, a ≤ p i ∧ p i < a+w) :
    sparse k (wideBand M a w) = false := by
  let f : Fin K → ℕ := fun i => p i - a
  have inj : Function.Injective f := by
    intro i j e
    change p i - a = p j - a at e
    have l := (inside i).1
    have r := (inside j).1
    apply mono.injective
    omega
  refine wide_marked (Finset.univ.image f) ?_ ?_
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact small
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lo,hi⟩ := inside i
    change ((M >>> a) % 2^w).testBit (p i - a) = true
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight,Nat.add_sub_of_le lo]
    exact ⟨by omega,bits i⟩

private theorem wideStarts_false {K M s w : ℕ} (p : Fin K → ℕ)
    (mono : StrictMono p) (bits : ∀ i, M.testBit (p i) = true)
    (inside : ∀ i, s ≤ p i ∧ p i < s+w) (d : ℕ) :
    ∀ a n, a ≤ s → s < a+n → wideStarts M K w d a n = false := by
  have full (a n : ℕ) (lo : a ≤ s) (hi : s < a+n) :
      sparse K (wideBand M a (w+n-1)) = false := by
    refine wideBand_full p mono le_rfl bits ?_
    intro i
    obtain ⟨l,h⟩ := inside i
    omega
  induction d with
  | zero =>
    intro a n lo hi
    exact full a n lo hi
  | succ d ih =>
    intro a n lo hi
    rw [wideStarts, full a n lo hi]
    change (if n ≤ 1 then false else
      wideStarts M K w d a (n/2) && wideStarts M K w d (a+n/2) (n-n/2)) = false
    split
    · rfl
    · by_cases left : s < a+n/2
      · simp [ih a (n/2) lo left]
      · have right := ih (a+n/2) (n-n/2) (by omega) (by omega)
        simp [right]

private theorem wideRows_at {hd M K : ℕ} (many : 13 ≤ K) (few : K ≤ 21)
    (ok : wideRows hd M = true) : wideScore hd M K (t K) = true := by
  simp only [wideRows, Bool.and_eq_true] at ok
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := ok
  have casesK : K=13 ∨ K=14 ∨ K=15 ∨ K=16 ∨ K=17 ∨ K=18 ∨ K=19 ∨ K=20 ∨ K=21 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact i

theorem wideCheck_excludes {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+154).toNat) = true)
    (checked : wideCheck hd M = true) : False := by
  let p : Fin K → ℕ := fun i => (n i+154).toNat
  have cast (i : Fin K) : (p i:ℤ) = n i + 154 := by
    have l := (e.limits i).1
    exact Int.toNat_of_nonneg (by omega)
  have mono : StrictMono p := by
    intro i j lt
    have m := e.mono lt
    have x := cast i
    have y := cast j
    omega
  have band (i : Fin K) : hd ≤ p i ∧ p i < hd+(309-hd) := by
    obtain ⟨l,h⟩ := e.limits i
    have x := cast i
    omega
  have large := wideBand_full p mono e.many bits band
  rw [wideCheck, large] at checked
  change wideRows hd M = true at checked
  have row := wideRows_at e.many e.few checked
  obtain ⟨a,lo,hi,inside⟩ := e.window
  have cap := wide_cap e.few
  have short : hd < t K := by omega
  let s := (a+154).toNat
  have sc : (s:ℤ) = a+154 := Int.toNat_of_nonneg (by omega)
  have hits (i : Fin K) : s ≤ p i ∧ p i < s+t K := by
    obtain ⟨l,h⟩ := inside i
    have x := cast i
    omega
  let b := hd+155-t K
  have start : b ≤ s := by unfold b; omega
  have stop : s < b+(155-b) := by omega
  have bad := wideStarts_false p mono bits hits 8 b (155-b) start stop
  rw [wideScore, if_neg short.not_ge] at row
  change wideStarts M K (t K) 8 b (155-b) = true at row
  rw [bad] at row
  contradiction

theorem wideCheck_false {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+154).toNat) = true) : wideCheck hd M = false := by
  cases ok : wideCheck hd M with
  | false => rfl
  | true => exact (wideCheck_excludes e bits ok).elim

end RudinSmall
