/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Parent

@[expose] public section


/-! The multiplier test uses integer arithmetic after the exact
projective duplications. Any number of duplications is allowed. -/
namespace Rudin.Elliptic
open Real

namespace Split.Coord
variable {E : Split}

def bits (z : E.Coord) (j : ℕ) := (z.step j).u.natAbs.log2
def lower (z : E.Coord) (j : ℕ) : ℤ :=
  3*(z.bits j:ℤ)-((E.loss.natAbs.log2:ℤ)+1)

private theorem bits_log {u : ℤ} (h : 0 < u) :
    (u.natAbs.log2:ℝ)*log 2 ≤ log (u:ℝ) ∧ log (u:ℝ) < ((u.natAbs.log2:ℝ)+1)*log 2 := by
  have hn := Int.natAbs_pos.mpr h.ne'
  have hl := log_le_log (by positivity : 0 < (2:ℝ)^u.natAbs.log2)
    (by exact_mod_cast Nat.log2_self_le hn.ne' : (2:ℝ)^u.natAbs.log2 ≤ u.natAbs)
  have hu := log_lt_log (by positivity : 0 < (u.natAbs:ℝ))
    (by exact_mod_cast (Nat.lt_log2_self (n:=u.natAbs)) :
      (u.natAbs:ℝ) < 2^(u.natAbs.log2+1))
  have he : (u.natAbs:ℝ) = u := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg h.le]
  rw [he,log_pow] at hl hu
  push_cast at hu
  exact ⟨hl,hu⟩

theorem bit_bounds (z : E.Coord) (j : ℕ) :
    (z.lower j:ℝ)*log 2 < 3*4^j*z.canonical ∧
      4^j*z.canonical < ((z.bits j:ℝ)+1)*log 2 := by
  have h₀ := bits_log E.loss_pos
  have h₁ := bits_log (z.step j).up
  have h₂ := z.certificate j
  unfold lower bits
  push_cast
  unfold h Split.error at h₂
  constructor <;> linarith only [h₀.2,h₁.1,h₁.2,h₂.1,h₂.2]

def allowed (z : E.Coord) (j k : ℕ) (large : Bool) : Bool :=
  decide (69*(k:ℤ)^2*z.lower j < 584400*4^j) &&
    (!large || decide (7790*4^j < 7*k^2*(z.bits j+1)))

theorem allowed_of_bounds (z : E.Coord) {j k : ℕ} {large : Bool}
    (hu : (k:ℝ)^2*z.canonical < 1948) (hl : large = true → 779 < (k:ℝ)^2*z.canonical) :
    z.allowed j k large = true := by
  have h := z.bit_bounds j
  have h₀ : (z.lower j:ℝ)*0.69 ≤ 3*4^j*z.canonical := by
    rcases le_total (z.lower j:ℝ) 0 with he|he
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg he (by norm_num))
        (mul_nonneg (by positivity) z.canonical_nonneg)
    · exact (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (0.69:ℝ) ≤ log 2)
        he).trans h.1.le
  have h₁ := h.2.trans_le (mul_le_mul_of_nonneg_left
    (by linarith [log_two_lt_d9] : log 2 ≤ 0.7) (by positivity))
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · have hh : (69:ℝ)*(k:ℝ)^2*(z.lower j:ℝ) < 584400*4^j := by
      linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (k:ℝ)),
        mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ) < 4^j)]
    exact_mod_cast hh
  · cases large with
    | false => rfl
    | true =>
      simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
      have hh : (7790:ℝ)*4^j < 7*(k:ℝ)^2*((z.bits j:ℝ)+1) := by
        linarith only [mul_le_mul_of_nonneg_left h₁.le (sq_nonneg (k:ℝ)),
          mul_lt_mul_of_pos_left (hl rfl) (by positivity : (0:ℝ) < 4^j)]
      exact_mod_cast hh

end Split.Coord

namespace Occurs
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ}

theorem multiplier (o : Occurs n v p i d) (r : Rival n q a v) (hc : Profile.Comparison)
    (hs : p.c ≤ 2048) {G : p.E.Pt} (hg : p.E.Outer G) {k : ℕ}
    (he : (o.frame r).Q = k • G ∨ (o.frame r).Q = -(k • G)) (j : ℕ) :
    (p.E.pack hg).allowed j k (decide (152 ≤ n)) = true := by
  have h : p.E.height (o.frame r).Q = (k:ℝ)^2*(p.E.pack hg).canonical := by
    rcases he with he|he
    · rw [he,p.E.height_mul hg,p.E.height_pack hg]
    · rw [he,p.E.height_neg (p.E.outer_mul hg k),p.E.height_mul hg,p.E.height_pack hg]
  apply Split.Coord.allowed_of_bounds
  · rw [←h]
    exact o.height_upper r hc hs
  · intro hn
    rw [←h]
    exact o.height_lower r (of_decide_eq_true hn) hs

end Occurs
end Rudin.Elliptic
