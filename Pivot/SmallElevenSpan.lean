module

public import Pivot.WindowMinimal
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Proper blocks in a least failure and a last maximum of excess at slope
eleven. Adapt Kravatskiy's prefix selection as formalized in WindowPrefix.
Only Row.smaller supplies the comparison on translated subintervals.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture

/-- For four hits we retain the trivial diameter. The induction on
lengths starts at six and does not justify a comparison at t 4 = 5. -/
def spanNeed (m : ℕ) : ℕ := if 5 ≤ m then t m else m-1

theorem early_room11 {K : ℕ} (many : 13 ≤ K) (few : K ≤ 21) :
    t K + 75 ≤ 11*K := by
  interval_cases K <;> decide

theorem tail_room11 {m : ℕ} (small : m ≤ 10) :
    11*m ≤ spanNeed m + 75 := by
  interval_cases m <;> decide

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)
include r

theorem shifted11 (x : ℕ) : IsNontrivial q (q*x+a) := by
  refine ⟨r.good.1, r.good.2.1.trans (Nat.le_add_left _ _),
    (Nat.coprime_mul_left_add_right q a x).mpr r.good.2.2.1, ?_⟩
  intro e
  have one : q = 1 := congrArg Prod.fst e
  have lo := r.step
  omega

/-- If there are m < K distinct hits in [0,d], compare at length t m
in the nontrivial branch. Preceding gives t (K−1) < N−1. -/
theorem proper11 {m d p b : ℕ} (small : m < K) (good : IsNontrivial p b)
    (f : Fin m → ℕ) (inj : Function.Injective f) (up : ∀ i, f i ≤ d)
    (hit : ∀ i, IsSquare (p*f i+b)) : spanNeed m ≤ d := by
  unfold spanNeed
  split
  · rename_i five
    have many := r.many
    have prev := (benchmark_iff (N:=N-1) (by omega : 0 < K-1)).mp r.preceding
    have cap : t m ≤ t (K-1) :=
      ordered.monotone (Nat.sub_le_sub_right (show m ≤ K-1 by omega) 1)
    have six : 6 ≤ t m :=
      (show 6 ≤ t 5 by decide).trans (ordered.monotone (Nat.sub_le_sub_right five 1))
    by_contra! short
    have card := count_image (M:=t m) Finset.univ f (fun i _ => (up i).trans_lt short)
      (fun i _ => hit i) (fun _ _ _ _ e => inj e)
    rw [Finset.card_univ, Fintype.card_fin] at card
    have ben := card.trans (r.smaller (by omega) six good)
    exact (lt_irrefl (t m)) ((benchmark_iff (by omega : 0 < m)).mp ben)
  · have card := Fintype.card_le_of_injective
      (fun i => (⟨f i, Nat.lt_succ_of_le (up i)⟩ : Fin (d+1)))
      (fun _ _ e => inj (congrArg Fin.val e))
    rw [Fintype.card_fin, Fintype.card_fin] at card
    omega

/-- A proper consecutive interval of the actual ordered row. -/
theorem block11 (i j : Fin K) (ij : i ≤ j) (short : j.val-i.val+1 < K) :
    r.n i + spanNeed (j.val-i.val+1) ≤ r.n j := by
  have ijv : i.val ≤ j.val := ij
  let m := j.val-i.val+1
  let ix (z : Fin m) : Fin K := ⟨i.val+z.val, by
    have hz : z.val < j.val-i.val+1 := z.isLt
    omega⟩
  have index (z : Fin m) : (ix z).val = i.val+z.val := rfl
  have lo (z : Fin m) : r.n i ≤ r.n (ix z) :=
    r.mono.monotone (show i.val ≤ (ix z).val by rw [index]; omega)
  have hi (z : Fin m) : r.n (ix z) ≤ r.n j := by
    have hz : z.val < j.val-i.val+1 := z.isLt
    exact r.mono.monotone (show (ix z).val ≤ j.val by rw [index]; omega)
  let f (z : Fin m) := r.n (ix z) - r.n i
  have inj : Function.Injective f := by
    intro z w h
    change r.n (ix z) - r.n i = r.n (ix w) - r.n i at h
    have hz := lo z
    have hw := lo w
    have e := r.mono.injective (show r.n (ix z) = r.n (ix w) by omega)
    have v := congrArg Fin.val e
    rw [index, index] at v
    exact Fin.ext (by omega)
  have up (z : Fin m) : f z ≤ r.n j - r.n i := Nat.sub_le_sub_right (hi z) _
  have hit (z : Fin m) : IsSquare (q*f z+(q*r.n i+a)) := by
    unfold f
    rw [← add_assoc, ← mul_add, Nat.sub_add_cancel (lo z)]
    exact r.hit (ix z)
  have need := r.proper11 short (r.shifted11 (r.n i)) f inj up hit
  have le := r.mono.monotone ij
  omega

theorem left11 (i : Fin K) (short : i.val+1 < K) : spanNeed (i.val+1) ≤ r.n i := by
  have z : r.lo.val = 0 := rfl
  have h := r.block11 r.lo i (show r.lo.val ≤ i.val by omega) (by omega)
  rw [r.first, zero_add, z, Nat.sub_zero] at h
  exact h

theorem right11 (i : Fin K) (pos : 0 < i.val) :
    r.n i + spanNeed (K-i.val) < N := by
  have e : r.hi.val = K-1 := rfl
  have h := r.block11 i r.hi (show i.val ≤ r.hi.val by omega) (by omega)
  rw [show r.hi.val-i.val+1 = K-i.val by omega] at h
  exact h.trans_lt (r.bound r.hi)

end Row

/-- Ties with earlier indices are permitted. No later index may tie. -/
structure Peak11 {K N q a : ℕ} (r : Row K N q a) (j : Fin K) : Prop where
  best : ∀ i, (r.n i:ℤ) - 11*i.val ≤ (r.n j:ℤ) - 11*j.val
  last : ∀ i, j < i → (r.n i:ℤ) - 11*i.val < (r.n j:ℤ) - 11*j.val

theorem Row.last_peak11 {K N q a : ℕ} (r : Row K N q a) : ∃ j, Peak11 r j := by
  let w (i : Fin K) := (r.n i:ℤ) - 11*i.val
  obtain ⟨y,_,top⟩ := Finset.exists_max_image Finset.univ w ⟨r.lo, Finset.mem_univ _⟩
  let Y := Finset.univ.filter (fun i => w i = w y)
  have nonempty : Y.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let j := Y.max' nonempty
  have mem : j ∈ Y := Y.max'_mem nonempty
  have eq := (Finset.mem_filter.mp mem).2
  have high (i : Fin K) : w i ≤ w j := (top i (Finset.mem_univ _)).trans_eq eq.symm
  refine ⟨j, high, ?_⟩
  intro i lt
  refine lt_of_le_of_ne (high i) ?_
  intro tie
  have same : w i = w y := tie.trans eq
  have mi : i ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩
  exact (not_le_of_gt lt) (Y.le_max' i mi)

namespace Peak11
variable {K N q a : ℕ} {r : Row K N q a} {j : Fin K} (p : Peak11 r j)
include p

theorem lower : 11*j.val ≤ r.n j := by
  have z := p.best r.lo
  have first := r.first
  have val : r.lo.val = 0 := rfl
  omega

theorem room (few : K ≤ 21) : j.val+10 < K := by
  by_contra! fail
  have many := r.many
  have cap := early_room11 many few
  have tail := tail_room11 (show K-j.val ≤ 10 by omega)
  have right := r.right11 j (by omega)
  have low := p.lower
  have len := RudinWindow.length r.strict
  omega

end Peak11
end RudinWindow
