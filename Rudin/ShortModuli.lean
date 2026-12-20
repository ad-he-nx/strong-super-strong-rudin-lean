/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Partners

@[expose] public section


namespace Rudin.Opposite
open Finset
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A : ℕ}

def lowCheck : Bool :=
  (List.range' 210 159).all fun t =>
    decide (t = 210 ∨ t = 330 ∨ columns (4*t) ≤ 3)

def inWindow (Q a u : ℕ) :=
  let z := u*(u+a)
  (z%Q == 0) && decide (z ≤ Q*92)

def atModulus (Q : ℕ) : Bool :=
  (List.range Q).all fun a =>
    decide ((List.range ((Q*92).sqrt+1)).countP (inWindow Q a) ≤ 11)

theorem Scale.test_small (s : Scale n q a v δ Q A x u) (hv : v n ≤ 92)
    (r : Rival n q a v) (ht : atModulus Q = true) : n < 11 := by
  have h := List.all_eq_true.mp ht (A%Q) (List.mem_range.mpr (Nat.mod_lt _ s.base.positive))
  rw [decide_eq_true_eq,List.countP_eq_length_filter] at h
  let t := (List.range ((Q*92).sqrt+1)).filter (inWindow Q (A%Q))
  have hc : (range (n+1)).card ≤ t.toFinset.card := by
    apply card_le_card_of_injOn u
    · intro i hi
      have hh := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : u i*(u i+A) = Q*v i := by
        rw [mul_add,mul_comm (u i) A,←sq]
        exact s.eq i hh
      have hle := Nat.mul_le_mul_left Q ((r.le hh le_rfl).trans hv)
      have hl := Nat.mul_le_mul_left (u i) (Nat.add_le_add_left (Nat.mod_le A Q) (u i))
      have hu : u i*u i ≤ Q*92 :=
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (he.trans_le hle)
      have hm : u i*(u i+A%Q) ≡ 0 [MOD Q] :=
        (((Nat.mod_modEq A Q).add_left (u i)).mul_left (u i)).trans
          (Nat.modEq_zero_iff_dvd.mpr ⟨_,he⟩)
      change u i ∈ t.toFinset
      rw [List.mem_toFinset,List.mem_filter,List.mem_range,inWindow]
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr hu),Nat.modEq_zero_iff_dvd.mp hm |>
        Nat.mod_eq_zero_of_dvd,hl.trans (he.trans_le hle)⟩
    · intro i hi j hj he
      have := mem_range.mp hi
      have := mem_range.mp hj
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((s.rise i j hl (by omega)).ne he).elim
      · exact hl
      · exact ((s.rise j i hl (by omega)).ne he.symm).elim
  rw [card_range] at hc
  exact hc.trans (t.toFinset_card_le.trans h)

theorem Scale.small_cases (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (ht : lowCheck = true) (hle : Q ≤ 368) : Q = 210 ∨ Q = 330 := by
  have hc := r.four_columns
  have hh := four_min (by have := r.step; omega : 0 < q.natAbs) hc
  have he := s.base.eq
  have he' : q.natAbs = 4*Q := by
    rcases s.base.scale with h|h <;> rw [h] at he <;> norm_num at he <;> omega
  rw [he'] at hc
  have ht' := List.all_eq_true.mp ht Q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  rw [decide_eq_true_eq] at ht'
  omega

end Rudin.Opposite
