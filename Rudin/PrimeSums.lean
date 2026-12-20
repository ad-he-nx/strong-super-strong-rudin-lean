/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PadicSlopes
public import Rudin.LogSigns

@[expose] public section


/-! The finite support for the sign average consists of the prime
divisors of the central square and the ten distances. Treat 2 and 3
separately, whether or not they divide those integers. -/
namespace Rudin.Distances.Local
open Finset Real
noncomputable section

def base (s : Shape) (i : Fin 3) (q A : ℕ) := s.value q A i * s.U i * s.V i
def good (s : Shape) (i : Fin 3) (q A : ℕ) :=
  (base s i q A).primeFactors.filter (fun p => 5 ≤ p)

theorem log_ord (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, ord p n * log p = log n := by
  rw [← Signs.wt_sum hn]
  apply sum_congr rfl
  intro p _
  rw [ord,Signs.wt,Signs.pp,Nat.cast_pow,log_pow]

theorem ord_zero {n p : ℕ} (h : p ∉ n.primeFactors) : ord p n = 0 := by
  have hh : n.factorization p = 0 := by
    by_contra hn
    exact h (Finsupp.mem_support_iff.mpr hn)
  simp [ord,hh]

theorem ord_sum {n : ℕ} (hn : 0 < n) {t : Finset ℕ}
    (ht : n.primeFactors ⊆ t) : ∑ p ∈ t, ord p n * log p = log n := by
  rw [←log_ord n hn]
  exact (sum_subset ht fun p _ h => by rw [ord_zero h,zero_mul]).symm

variable {s : Shape} {q A p : ℕ} {i : Fin 3}

theorem mem_good (h : p ∈ good s i q A) : p.Prime ∧ 5 ≤ p :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem base_pos (h : Valid s q A) (i : Fin 3) : 0 < base s i q A :=
  Nat.mul_pos (Nat.mul_pos (s.val_pos q h.positive i) (s.pos_UV i).1) (s.pos_UV i).2

theorem good_sum (h : Valid s q A) {n : ℕ} (hn : 0 < n) (hd : n ∣ base s i q A) :
    ∑ p ∈ good s i q A, ord p n * log p = log n - small n := by
  let t := good s i q A
  have hs : n.primeFactors ⊆ insert 2 (insert 3 t) := by
    intro p hp
    have hh := Nat.primeFactors_mono hd (base_pos h i).ne' hp
    have hm := Nat.prime_of_mem_primeFactors hp
    rcases le_or_gt 5 p with h₅|h₅
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hh,h₅⟩))
    · have he : p = 2 ∨ p = 3 := by revert hm; interval_cases p <;> decide
      rcases he with rfl|rfl <;> simp
  have he := ord_sum hn hs
  have h₂ : 2 ∉ insert 3 t := by simp [t,good]
  have h₃ : 3 ∉ t := by simp [t,good]
  rw [sum_insert h₂,sum_insert h₃] at he
  unfold t ord at he
  push_cast at he
  unfold small ord
  linarith only [he]

theorem center_sum (h : Valid s q A) (i : Fin 3) :
    ∑ p ∈ good s i q A, center s i q A p * log p =
    log (s.value q A i:ℝ) - small (s.value q A i) :=
  good_sum h (s.val_pos q h.positive i) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem U_sum (h : Valid s q A) (i : Fin 3) :
    ∑ p ∈ good s i q A, ord p (s.U i) * log p = log (s.U i:ℝ)-small (s.U i) :=
  good_sum h (s.pos_UV i).1 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem V_sum (h : Valid s q A) (i : Fin 3) :
    ∑ p ∈ good s i q A, ord p (s.V i) * log p = log (s.V i:ℝ)-small (s.V i) :=
  good_sum h (s.pos_UV i).2 (dvd_mul_left _ _)

end
end Rudin.Distances.Local
