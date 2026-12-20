/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic

def remNat (u : ℤ) (m : ℕ) := (u % (m:ℤ)).toNat

theorem remNat_eq (u : ℤ) {m : ℕ} (hm : 0 < m) : (remNat u m:ℤ) ≡ u [ZMOD (m:ℤ)] := by
  rw [remNat,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

def offsetTest (A B : ℤ) (H : ℕ) (p : ℕ × ℕ) :=
  let u := remNat (B*(B+H*A)) p.1
  let v := remNat (-B*A) p.1
  fun t : ℕ => p.2.testBit ((u+t*v)%p.1)

theorem offsetTest_of_square {A B : ℤ} {H t : ℕ} {p : ℕ × ℕ} (hp : p ∈ masks)
    (h : IsSquare (B*(B+((H:ℤ)-t)*A))) : offsetTest A B H p t = true := by
  have hc := List.all_eq_true.mp covers_all _ hp
  rw [covers,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hm := hc.1
  have hh := List.all_eq_true.mp (quickSquare_of_square h) p hp
  have he : remNat (B*(B+H*A)) p.1+t*remNat (-B*A) p.1 ≡
      (B*(B+((H:ℤ)-t)*A)).natAbs [MOD p.1] := by
    have hn : 0 ≤ B*(B+((H:ℤ)-t)*A) := by
      obtain ⟨x,hx⟩ := h
      rw [hx];exact mul_self_nonneg _
    apply Int.natCast_modEq_iff.mp
    rw [Int.natAbs_of_nonneg hn,Nat.cast_add,Nat.cast_mul]
    convert (remNat_eq (B*(B+H*A)) hm).add ((remNat_eq (-B*A) hm).mul_left (t:ℤ)) using 1
    ring
  unfold offsetTest
  exact (congrArg (fun y => p.2.testBit y) (show _ % p.1 = _ % p.1 from he)).trans hh

def sift (A B : ℤ) (H lo : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], s => s
  | p :: ps, s =>
    if s.length ≤ lo then s
    else sift A B H lo ps (s.filter (offsetTest A B H p))

theorem sift_mem {A B : ℤ} {H lo t : ℕ} {ps : List (ℕ × ℕ)}
    (hp : ps ⊆ masks) {s : List ℕ} (ht : t ∈ s)
    (h : IsSquare (B*(B+((H:ℤ)-t)*A))) : t ∈ sift A B H lo ps s := by
  induction ps generalizing s with
  | nil => exact ht
  | cons p ps ih =>
    rw [sift]
    split
    · exact ht
    · exact ih (fun _ hx => hp (List.mem_cons_of_mem _ hx)) (List.mem_filter.mpr
        ⟨ht,offsetTest_of_square (hp List.mem_cons_self) h⟩)

end Rudin.Elliptic
