/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanDescent
public import Rudin.Unrestricted
public import Rudin.Large
public import Pivot.Five
public import Pivot.PivotTransfer

@[expose] public section


/-! No external computation or unproved analytic estimate is needed
for the far range. The five selected marks need not be consecutive hits. -/
namespace Rudin.Span
open Real RudinABC
variable {n q a : ℕ} {v : ℕ → ℕ}

theorem prime_to (r : Rival n q a v) : q.Coprime a := by
  have h := Int.isCoprime_iff_gcd_eq_one.mp r.primitive.symm
  rwa [Int.gcd_natCast_natCast] at h

theorem block_estimate (r : Rival n q a v) (hn : 1999 ≤ n) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2*(n+1) ∧
    0.011595 * log (q:ℝ) ≤ 7.725 * log (D:ℝ) + 8 + max 9 (log (7*(D:ℝ))) := by
  obtain ⟨i,hi,h⟩ := r.toChain.shortest r.many
  let f (z : Fin 5) := v (i + z.val)
  have strict : StrictMono f := by
    intro x y he
    exact r.rise _ _ (by have := Fin.lt_def.mp he; omega) (by omega)
  have hit (x : Fin 5) : IsSquare (q * f x + a) :=
    natural_hit r (i:=i+x.val) (by omega)
  have hs : v n / (n/4) ≤ 2*(n+1) := by
    have d : 3*(n+1) ≤ 16*(n/4) := by omega
    have ub := (Nat.mul_le_mul_left 8 r.short).trans_lt (pos_bound n)
    have t : v n ≤ 2*(n+1)*(n/4) := by
      nlinarith only [ub,Nat.mul_le_mul_left (n+1) d]
    calc
      v n / (n/4) ≤ 2*(n+1)*(n/4)/(n/4) := Nat.div_le_div_right t
      _ = 2*(n+1) := Nat.mul_div_cancel _ (by omega)
  refine ⟨f 4 - f 0,Nat.sub_pos_of_lt (strict (by decide : (0:Fin 5)<4)),?_,
    RudinPivot.five f q a (by have := r.step; omega) (by have := r.positive; omega)
      (prime_to r) strict hit⟩
  change v (i+4) - v i ≤ 2*(n+1)
  exact (Nat.sub_le_iff_le_add'.mpr h).trans hs

theorem far (r : Rival n q a v) (hn : 1999 ≤ n) : False := by
  obtain ⟨D,hD,small,h⟩ := block_estimate r hn
  have k : (1999:ℝ) ≤ n := by exact_mod_cast hn
  have l : (D:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast small
  have u := RudinPivotTransfer.upper hD h (t:=((n:ℝ)-1999)/2048)
    (by linarith only [k]) (by linarith only [l])
  have b := r.log_lower (by omega)
  rw [Int.natAbs_natCast] at b
  linarith only [u,b,k]

end Rudin.Span
