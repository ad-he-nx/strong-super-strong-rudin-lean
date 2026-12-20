/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CurvePair

@[expose] public section


/-! Doubling turns the one-sided estimate into equality by applying
it again to the sum and the difference. This proves quadraticity on
the outer subgroup without importing a theory of elliptic heights. -/
namespace Rudin.Elliptic.Split
open Filter Real
open scoped Topology
noncomputable section

variable (E : Split) {P Q : E.Pt}

theorem height_estimate (h : E.Outer P) :
    E.ht P - E.error ≤ E.height P ∧ E.height P ≤ E.ht P := by
  rw [E.ht_pack h,E.height_pack h]
  exact (E.pack h).estimate

theorem height_pos (h : E.Outer P) : 0 ≤ E.height P := by
  rw [E.height_pack h]
  exact (E.pack h).canonical_nonneg

@[simp] theorem height_zero : E.height 0 = 0 := by
  exact le_antisymm ((E.height_estimate E.outer_zero).2.trans_eq E.ht_zero) (E.height_pos E.outer_zero)

theorem height_neg (h : E.Outer P) : E.height (-P) = E.height P := by
  rw [E.height_pack ((E.outer_neg P).mpr h),E.height_pack h,E.pack_neg P h]

theorem height_double (h : E.Outer P) : E.height (P+P) = 4*E.height P := by
  rw [E.height_pack (E.outer_double h),E.height_pack h,E.pack_double h,Coord.canonical_double]

theorem outer_mul (h : E.Outer P) (k : ℕ) : E.Outer (k • P) := by
  induction k with
  | zero => rw [zero_nsmul]; exact E.outer_zero
  | succ k ih => rw [succ_nsmul]; exact E.outer_add ih h

theorem height_limit (h : E.Outer P) :
    Tendsto (fun j : ℕ => E.ht ((2^j:ℕ) • P)/4^j) atTop (𝓝 (E.height P)) := by
  rw [E.height_pack h]
  apply (E.pack h).limit.congr
  intro j
  obtain ⟨hp,he⟩ := E.pack_step j h
  rw [E.ht_pack hp,he]
  rfl

theorem height_pair_le (hp : E.Outer P) (hq : E.Outer Q) :
    E.height (P+Q)+E.height (P-Q) ≤ 2*E.height P+2*E.height Q := by
  apply le_of_tendsto_of_tendsto'
    ((E.height_limit (E.outer_add hp hq)).add (E.height_limit (E.outer_sub hp hq)))
    (((E.height_limit hp).const_mul 2).add ((E.height_limit hq).const_mul 2))
  intro j
  rw [nsmul_add,nsmul_sub,←mul_div_assoc,←mul_div_assoc,←add_div,←add_div]
  exact div_le_div_of_nonneg_right (E.ht_pair (E.outer_mul hp _) (E.outer_mul hq _)) (by positivity)

theorem parallelogram (hp : E.Outer P) (hq : E.Outer Q) :
    E.height (P+Q)+E.height (P-Q) = 2*E.height P+2*E.height Q := by
  have hh := E.height_pair_le (E.outer_add hp hq) (E.outer_sub hp hq)
  rw [show P+Q+(P-Q) = P+P by abel,show P+Q-(P-Q) = Q+Q by abel,
    E.height_double hp,E.height_double hq] at hh
  exact le_antisymm (E.height_pair_le hp hq) (by linarith)

theorem height_mul (hp : E.Outer P) (k : ℕ) : E.height (k • P) = (k:ℝ)^2*E.height P := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih ih' =>
    have hh := E.parallelogram (E.outer_mul hp (k+1)) hp
    rw [←succ_nsmul,show (k+1) • P - P = k • P by rw [succ_nsmul,add_sub_cancel_right],
        ih,ih'] at hh
    push_cast at hh ⊢
    linarith only [hh]

theorem height_zmul (hp : E.Outer P) (k : ℤ) : E.height (k • P) = (k:ℝ)^2*E.height P := by
  cases k with
  | ofNat n => simpa using E.height_mul hp n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,←Nat.cast_one (R:=ℤ),←Nat.cast_add,natCast_zsmul,E.height_neg (E.outer_mul hp _),E.height_mul hp]
    push_cast
    ring

end
end Rudin.Elliptic.Split
