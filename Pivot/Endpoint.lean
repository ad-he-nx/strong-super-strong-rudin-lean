module

public import Pivot.Bounded

@[expose] public section

/-!
Discard the independent search over starts. The first and last square hits
give a divisor of q times their span, and this divisor determines the first
square. Keeping max 6 (span + 1) avoids any assumption about the endpoints
of a length-six progression.
-/
set_option autoImplicit false

namespace RudinPivot
open RudinsConjecture RudinPivotTransfer

def lengthFor (span : ℕ) : ℕ := max 6 (span+1)

def startFor (q span gap : ℕ) : ℕ := ((q*span/gap-gap)/2)^2

theorem length_ge (s : ℕ) : 6 ≤ lengthFor s := le_max_left _ _

theorem mono_score (q a : ℕ) {M N : ℕ} (le : M ≤ N) : Q M q a ≤ Q N q a :=
  Set.ncard_le_ncard (fun _ h => ⟨h.1.trans_le le, h.2⟩)
    ((Set.finite_lt_nat N).subset fun _ h => h.1)

theorem translate {q a : ℕ} (h : IsNontrivial q a) (n : ℕ) :
    IsNontrivial q (q*n+a) := by
  refine ⟨h.1,h.2.1.trans (Nat.le_add_left _ _),
    (Nat.coprime_mul_left_add_right q a n).mpr h.2.2.1,?_⟩
  intro eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change q = 1 at x
  change q*n+a = 1 at y
  have lo := h.2.1
  exact h.2.2.2 (Prod.ext x (by change a = 1; omega))

theorem crop {K N q a : ℕ} (n : Fin K → ℕ) (mono : StrictMono n)
    (hit : ∀ i, n i < N ∧ IsSquare (q*n i+a)) (fst lst : Fin K)
    (lo : ∀ i, fst ≤ i) (hi : ∀ i, i ≤ lst) :
    K ≤ Q (lengthFor (n lst - n fst)) q (q*n fst+a) := by
  let f : Fin K → ℕ := fun i => n i - n fst
  have le (i : Fin K) := mono.monotone (lo i)
  have inj : Function.Injective f := by
    intro i j eq
    apply mono.injective
    have p := le i
    have r := le j
    dsimp [f] at eq
    omega
  let M := lengthFor (n lst - n fst)
  let A := q*n fst+a
  have sub : Set.range f ⊆ {i : ℕ | i < M ∧ IsSquare (q*i+A)} := by
    rintro _ ⟨i,rfl⟩
    have bound := mono.monotone (hi i)
    refine ⟨?_,?_⟩
    · exact lt_of_lt_of_le
        (Nat.lt_succ_of_le (Nat.sub_le_sub_right bound (n fst))) (le_max_right _ _)
    · change IsSquare (q*(n i-n fst)+(q*n fst+a))
      rw [← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (le i)]
      exact (hit i).2
  have size := Set.ncard_le_ncard sub ((Set.finite_lt_nat M).subset fun _ h => h.1)
  rw [Set.ncard_range_of_injective inj, Nat.card_fin] at size
  exact size

theorem extract {q a u v : ℕ} (hq : 0 < q) (lt : u < v)
    (left : IsSquare (q*u+a)) (right : IsSquare (q*v+a)) :
    ∃ g : ℕ, 0 < g ∧ g ∣ q*(v-u) ∧ g ≤ (q*(v-u)).sqrt ∧
      q*u+a = startFor q (v-u) g := by
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ left
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ right
  have gt : x^2 < y^2 := by
    rw [← hx,← hy]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt hq) _
  have rise : x < y := lt_of_not_ge fun le => gt.not_ge (Nat.pow_le_pow_left le 2)
  have prod := RudinShort.mul_gap rise.le lt.le hx hy
  have pos := Nat.sub_pos_of_lt rise
  refine ⟨y-x, pos, ⟨y+x,prod.symm⟩, Nat.le_sqrt'.mpr ?_,?_⟩
  · exact (sq (y-x)).trans_le
      ((Nat.mul_le_mul_left (y-x) (show y-x ≤ y+x by omega)).trans_eq prod)
  · unfold startFor
    rw [← prod, Nat.mul_div_cancel_left _ pos, hx]
    congr 1
    omega

theorem endpoint_witness {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (strict : Q N 24 1 < Q N q a) :
    ∃ s g : ℕ, 0 < s ∧ s < N ∧ 0 < g ∧ g ∣ q*s ∧ g ≤ (q*s).sqrt ∧
      IsNontrivial q (startFor q s g) ∧
      Q (lengthFor s) 24 1 < Q (lengthFor s) q (startFor q s g) := by
  let K := Q N q a
  have five : 5 ≤ K := (strict_box hN good strict).1
  obtain ⟨n,mono,hit⟩ := positions (K:=K) (N:=N) (a:=a) (q:=q) rfl
  let i : Fin K := ⟨0, by omega⟩
  let j : Fin K := ⟨K-1, by omega⟩
  have lo (t : Fin K) : i ≤ t := Nat.zero_le _
  have hi (t : Fin K) : t ≤ j := Fin.le_def.mpr (by dsimp [j]; omega)
  have lt := mono (show i < j from Fin.lt_def.mpr (by dsimp [i,j]; omega))
  have bound : n j - n i < N := (Nat.sub_le _ _).trans_lt (hit j).1
  obtain ⟨g,pos,dvd,le,eq⟩ := extract good.1 lt (hit i).2 (hit j).2
  refine ⟨n j-n i,g,Nat.sub_pos_of_lt lt,bound,pos,dvd,le,?_⟩
  rw [← eq]
  have shrink : lengthFor (n j-n i) ≤ N := max_le hN bound
  exact ⟨translate good (n i),
    ((mono_score 24 1 shrink).trans_lt strict).trans_le (crop n mono hit i j lo hi)⟩

end RudinPivot
