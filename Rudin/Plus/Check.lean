module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideCheck.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Pivot.SmallPop
public import Pivot.WindowBenchmark

@[expose] public section

/-!
Increasing bits for signed offsets −155 through 155. Adapt the marked
bit and band arguments from Pivot.SmallDenseCheck using SmallPop.bit_stays.
The mandatory positions 0 and hd constrain the possible interval starts.
A group of starts is cleared in one test if its union is already sparse.

The widths add one to the Kravatskiy thresholds in Pivot.WindowBenchmark. That
module credits @vincentkoc for the canonical window parametrization.
-/
set_option autoImplicit false
namespace RudinSmall.Plus
open RudinWindow

/-- The window contains the quartet endpoints. Their actual presence
among the hits is allowed but unnecessary for the counting argument. -/
structure WideDense (hd K : ℕ) (n : Fin K → ℤ) : Prop where
  many : 14 ≤ K
  few : K ≤ 21
  mono : StrictMono n
  gap : ∀ i j : Fin K, i.val + 4 ≤ j.val → n i + 8 ≤ n j
  window : ∃ a : ℤ, a ≤ 0 ∧ (hd:ℤ) < a + ((t K + 1):ℤ) ∧
    ∀ i, a ≤ n i ∧ n i < a + ((t K + 1):ℤ)

theorem wide_cap {K : ℕ} (few : K ≤ 21) : (t K + 1) ≤ 156 :=
  Nat.succ_le_succ ((ordered.monotone (Nat.sub_le_sub_right few 1)).trans (by decide : t 21 ≤ 155))

theorem WideDense.limits {K hd : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (i : Fin K) : (hd:ℤ)-155 ≤ n i ∧ n i ≤ 155 := by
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

/-- Starts are [hd+156−w,156). Eight halvings suffice for 156 starts. -/
def wideScore (hd M k w : ℕ) : Bool :=
  if w ≤ hd then true else
    let a := hd+156-w
    wideStarts M k w 8 a (156-a)

def wideRows (hd M : ℕ) : Bool :=
  wideScore hd M 14 71 &&
    (wideScore hd M 15 78 &&
    (wideScore hd M 16 93 &&
    (wideScore hd M 17 101 &&
    (wideScore hd M 18 118 &&
    (wideScore hd M 19 127 &&
    (wideScore hd M 20 146 &&
    wideScore hd M 21 156))))))

/-- True certifies exclusion. Extra set bits are permitted. -/
def wideCheck (hd M : ℕ) : Bool :=
  if sparse 14 (wideBand M hd (311-hd)) then true else wideRows hd M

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

private theorem wideRows_at {hd M K : ℕ} (many : 14 ≤ K) (few : K ≤ 21)
    (ok : wideRows hd M = true) : wideScore hd M K ((t K + 1)) = true := by
  simp only [wideRows, Bool.and_eq_true] at ok
  obtain ⟨b,c,d,e,f,g,h,i⟩ := ok
  have casesK : K=14 ∨ K=15 ∨ K=16 ∨ K=17 ∨ K=18 ∨ K=19 ∨ K=20 ∨ K=21 := by omega
  rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact i

theorem wideCheck_excludes {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+155).toNat) = true)
    (checked : wideCheck hd M = true) : False := by
  let p : Fin K → ℕ := fun i => (n i+155).toNat
  have cast (i : Fin K) : (p i:ℤ) = n i + 155 := by
    have l := (e.limits i).1
    exact Int.toNat_of_nonneg (by omega)
  have mono : StrictMono p := by
    intro i j lt
    have m := e.mono lt
    have x := cast i
    have y := cast j
    omega
  have band (i : Fin K) : hd ≤ p i ∧ p i < hd+(311-hd) := by
    obtain ⟨l,h⟩ := e.limits i
    have x := cast i
    omega
  have large := wideBand_full p mono e.many bits band
  rw [wideCheck, large] at checked
  change wideRows hd M = true at checked
  have row := wideRows_at e.many e.few checked
  obtain ⟨a,lo,hi,inside⟩ := e.window
  have cap := wide_cap e.few
  have short : hd < (t K + 1) := by omega
  let s := (a+155).toNat
  have sc : (s:ℤ) = a+155 := Int.toNat_of_nonneg (by omega)
  have hits (i : Fin K) : s ≤ p i ∧ p i < s+(t K + 1) := by
    obtain ⟨l,h⟩ := inside i
    have x := cast i
    omega
  let b := hd+156-(t K + 1)
  have start : b ≤ s := by unfold b; omega
  have stop : s < b+(156-b) := by omega
  have bad := wideStarts_false p mono bits hits 8 b (156-b) start stop
  rw [wideScore, if_neg short.not_ge] at row
  change wideStarts M K ((t K + 1)) 8 b (156-b) = true at row
  rw [bad] at row
  contradiction

theorem wideCheck_false {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+155).toNat) = true) : wideCheck hd M = false := by
  cases ok : wideCheck hd M with
  | false => rfl
  | true => exact (wideCheck_excludes e bits ok).elim


/- If toggling a given bit clears every window, a genuine list has
to use it. Five forced marks in eight positions are incompatible
with the known initial cases. The candidates derived from log2 are
only hints. Both the span and all five implications are checked. -/
def cluster (hd M a b c d e : ℕ) : Bool :=
  decide (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e ≤ a+7) &&
  (wideCheck hd (M ^^^ 2^a) && wideCheck hd (M ^^^ 2^b) &&
   wideCheck hd (M ^^^ 2^c) && wideCheck hd (M ^^^ 2^d) &&
   wideCheck hd (M ^^^ 2^e))

def screen (hd M : ℕ) : Bool :=
  wideCheck hd M ||
  (let a := (M ^^^ (M-1)).log2
   let b := M.log2
   cluster hd M a (a+1) (a+2) (a+5) (a+7) ||
   cluster hd M (b-7) (b-5) (b-2) (b-1) b)

theorem forced {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+155).toNat) = true) (a : ℕ)
    (good : wideCheck hd (M ^^^ 2^a) = true) :
    ∃ i, n i+155 = (a:ℤ) := by
  by_contra! no
  apply wideCheck_excludes e _ good
  intro i
  have bound := (e.limits i).1
  have ne : a ≠ (n i+155).toNat := by have := no i; omega
  rw [Nat.testBit_xor,bits,Nat.testBit_two_pow]
  simp [ne,Ne.symm ne]

theorem cluster_excludes {hd K M a b c d f : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+155).toNat) = true)
    (ok : cluster hd M a b c d f = true) : False := by
  simp only [cluster,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ab,bc,cd,df,fa⟩,⟨⟨⟨x,y⟩,z⟩,w⟩,v⟩ := ok
  obtain ⟨i,hi⟩ := forced e bits a x
  obtain ⟨j,hj⟩ := forced e bits b y
  obtain ⟨k,hk⟩ := forced e bits c z
  obtain ⟨l,hl⟩ := forced e bits d w
  obtain ⟨m,hm⟩ := forced e bits f v
  have ij : i < j := e.mono.lt_iff_lt.mp (by omega)
  have jk : j < k := e.mono.lt_iff_lt.mp (by omega)
  have kl : k < l := e.mono.lt_iff_lt.mp (by omega)
  have lm : l < m := e.mono.lt_iff_lt.mp (by omega)
  have := e.gap i m (by omega)
  omega

theorem screen_excludes {hd K M : ℕ} {n : Fin K → ℤ} (e : WideDense hd K n)
    (bits : ∀ i, M.testBit ((n i+155).toNat) = true)
    (ok : screen hd M = true) : False := by
  simp only [screen,Bool.or_eq_true] at ok
  rcases ok with t | t | t
  · exact wideCheck_excludes e bits t
  · exact cluster_excludes e bits t
  · exact cluster_excludes e bits t

end RudinSmall.Plus
