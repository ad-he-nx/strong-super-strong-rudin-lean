/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Realize
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section


/-! Instantiate the order laws and all four square roots in the
algebraic closure of the p-adic field at every rational prime. -/
namespace Rudin.Distances.Local
open Real
noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

def valuation (x : PadicAlgCl p) := -log ‖x‖ / log p

theorem logp : 0 < log p := log_pos (by exact_mod_cast hp.out.one_lt)

theorem val_nat (n : ℕ) (hn : 0 < n) :
    valuation p (n:PadicAlgCl p) = ord p n := by
  rw [valuation,←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) n,PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'),
    Padic.valuation_natCast,log_zpow,ord,Nat.factorization_def _ hp.out]
  rw [Int.cast_neg,Int.cast_natCast]
  rw [neg_mul,neg_neg,mul_div_cancel_right₀ _ (logp p).ne']

theorem val_mul {x y : PadicAlgCl p} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation p (x*y) = valuation p x + valuation p y := by
  unfold valuation
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

theorem val_sub {x y : PadicAlgCl p} (_hx : x ≠ 0) (_hy : y ≠ 0) (he : x ≠ y) :
    min (valuation p x) (valuation p y) ≤ valuation p (x-y) := by
  have hh : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa [sub_eq_add_neg] using PadicAlgCl.isNonarchimedean p x (-y)
  have hl := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hh
  unfold valuation
  rcases max_choice ‖x‖ ‖y‖ with h|h
  · rw [h] at hl
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (neg_le_neg hl) (logp p).le)
  · rw [h] at hl
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (neg_le_neg hl) (logp p).le)

def canonical : Order p (PadicAlgCl p) where
  prime := hp.out
  val := valuation p
  mul := val_mul p
  sub := val_sub p
  nat := val_nat p

variable {s : Shape} {q A : ℕ}

theorem roots (s : Shape) (i : Fin 3) (q A : ℕ) :
    ∃ z : Fin 4 → PadicAlgCl p, ∀ j, (z j)^2*(s.delta i j:PadicAlgCl p) = s.sample i q A j := by
  choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq
    ((s.sample i q A j:PadicAlgCl p) / (s.delta i j:PadicAlgCl p)) (by decide : 0 < 2)
  exact ⟨z,fun j => by rw [hz,div_mul_cancel₀ _ (Fiber.delta_cast s i j)]⟩

def localSlopes (i : Fin 3) (h : Valid s q A) : Fiber s i q A p (PadicAlgCl p) where
  toOrder := canonical p
  valid := h
  z := (roots p s i q A).choose
  eq := (roots p s i q A).choose_spec

end
end Rudin.Distances.Local
