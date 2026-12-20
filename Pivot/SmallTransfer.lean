module

public import Pivot.SmallScan

@[expose] public section

/-!
The only arithmetic premise is the exclusion, in a dense small window,
of quartets whose relative distances have a set bit. Quartet hits alone
are allowed. The hit list need not be the complete set of squares.
-/
set_option autoImplicit false
namespace RudinSmall

open RudinsConjecture RudinPivotTransfer RudinWindow

def Quartets (G : ℕ) : Prop :=
  ∀ K q a : ℕ, 5 ≤ K → K ≤ 12 → 0 < q → q < 2^6000 → 0 < a → q.Coprime a →
    ∀ n : Fin K → ℕ, StrictMono n → (∃ i, n i = 0) → (∀ i, n i < t K) →
      (∀ i, IsSquare (q*n i+a)) → allowed G (fun y => ∃ i, n i = y)

def pass (G K : ℕ) := scan G 51 (K-1) [0] (initial (t K))

def Coverage (G : ℕ) : Prop := ∀ K : ℕ, 5 ≤ K → K ≤ 12 → pass G K = true

theorem impossible {K G : ℕ} (few : K ≤ 12) (n : Fin K → ℕ)
    (mono : StrictMono n) (start : ∃ i, n i = 0) (bound : ∀ i, n i < t K)
    (ok : allowed G (fun y => ∃ i, n i = y)) (done : pass G K = true) : False := by
  let S := Finset.univ.image n
  have mem (y : ℕ) : y ∈ S ↔ ∃ i, n i = y := by simp [S]
  have card : (S.erase 0).card = K-1 := by
    rw [Finset.card_erase_of_mem ((mem 0).mpr start)]
    dsimp [S]
    rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
  have valid : possible (fun y => ∃ i, n i = y) [0] (initial (t K)) (S.erase 0) := by
    intro y hy
    obtain ⟨nz,ys⟩ := Finset.mem_erase.mp hy
    obtain ⟨i,rfl⟩ := (mem y).mp ys
    have c := bound i
    have f := RudinWindow.twelve few
    refine ⟨⟨i,rfl⟩,by omega,initial_ok (Nat.pos_of_ne_zero nz) c f,?_⟩
    intro u hu
    have : u = 0 := List.mem_singleton.mp hu
    omega
  refine exclusion ok 51 ?_ (by simp) valid card done
  intro u hu
  rw [List.mem_singleton.mp hu]
  exact start

theorem base_of_scan {G : ℕ} (table : Quartets G) (coverage : Coverage G) : Base := by
  intro N q a _ _ good _ upper many few len
  let K := Q N q a
  obtain ⟨f,mono,row⟩ := positions (show Q N q a = K from rfl)
  let z : Fin K := ⟨0,by exact lt_of_lt_of_le (by decide : 0<5) many⟩
  let n (i : Fin K) := f i - f z
  have min (i : Fin K) : f z ≤ f i := mono.monotone (show z.val ≤ i.val from Nat.zero_le _)
  have strict : StrictMono n := by
    intro i j ij
    exact Nat.sub_lt_sub_right (min i) (mono ij)
  have start : ∃ i, n i = 0 := ⟨z,Nat.sub_self _⟩
  have bound (i : Fin K) : n i < t K :=
    (Nat.sub_le _ _).trans_lt ((row i).1.trans_le len)
  have hit (i : Fin K) : IsSquare (q*n i+(q*f z+a)) := by
    rw [← add_assoc,← Nat.left_distrib,show n i+f z=f i from Nat.sub_add_cancel (min i)]
    exact (row i).2
  have ok := table K q (q*f z+a) many few good.1 upper
    (good.2.1.trans (Nat.le_add_left _ _))
    ((Nat.coprime_mul_left_add_right q a _).mpr good.2.2.1) n strict start bound hit
  exact False.elim (impossible few n strict start bound ok (coverage K many few))

end RudinSmall
