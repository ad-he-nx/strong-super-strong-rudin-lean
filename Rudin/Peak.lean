/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Realize

@[expose] public section


/-! At most one of the three normalized orders is positive. -/
namespace Rudin.Distances.Local
noncomputable section

def Peak (r : Edges) : Prop :=
  (normalized r 0 = spread r ∧ normalized r 1 = 0 ∧ normalized r 2 = 0) ∨
  (normalized r 0 = 0 ∧ normalized r 1 = spread r ∧ normalized r 2 = 0) ∨
  (normalized r 0 = 0 ∧ normalized r 1 = 0 ∧ normalized r 2 = spread r)

theorem spread_nonneg (r : Edges) : 0 ≤ spread r :=
  sub_nonneg.mpr ((low_le r 0).trans (le_high _ _))

theorem ultra_peak (r : Edges)
    (h₀ : min (paired r 1) (paired r 2) ≤ paired r 0)
    (h₁ : min (paired r 0) (paired r 2) ≤ paired r 1)
    (h₂ : min (paired r 0) (paired r 1) ≤ paired r 2) : Peak r := by
  let a := paired r 0
  let b := paired r 1
  let c := paired r 2
  have he : b = c ∧ b ≤ a ∨ a = c ∧ a ≤ b ∨ a = b ∧ a ≤ c := by
    change min b c ≤ a at h₀
    change min a c ≤ b at h₁
    change min a b ≤ c at h₂
    rw [min_le_iff] at h₀ h₁ h₂
    grind
  unfold Peak normalized spread high low
  change (a - min a (min b c) = max a (max b c) - min a (min b c) ∧
    b - min a (min b c) = 0 ∧ c - min a (min b c) = 0) ∨ _ ∨ _
  rcases he with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
  · left
    simp [←he,min_eq_right h,max_eq_left h]
  · right; left
    dsimp only [a,b,c] at he h
    simp [←he,min_eq_right h,max_eq_left h,max_eq_right h]
  · right; right
    dsimp only [a,b,c] at he h
    simp [←he,min_eq_left h,max_eq_right h]

namespace Fiber
variable {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ} {i : Fin 3}
    (v : Fiber s i q A p F)

theorem peak (e : Choice) : Peak (v.edge e) := by
  let f (j k : Fin 4) := v.root e j-v.root e k
  let a := f 0 2 * f 1 3
  let b := f 0 1 * f 2 3
  let c := f 0 3 * f 1 2
  have hp (j k : Fin 4) (hj : j < k) : f j k ≠ 0 := sub_ne_zero.mpr (v.par_ne e hj).1
  have ha : a ≠ 0 := mul_ne_zero (hp _ _ (by decide)) (hp _ _ (by decide))
  have hb : b ≠ 0 := mul_ne_zero (hp _ _ (by decide)) (hp _ _ (by decide))
  have hc : c ≠ 0 := mul_ne_zero (hp _ _ (by decide)) (hp _ _ (by decide))
  have he : a = b + c := by unfold a b c f; ring
  have h₀ := v.add hb hc (by rwa [←he])
  have h₁ := v.sub ha hc (by rw [he]; simpa using hb)
  have h₂ := v.sub ha hb (by rw [he]; simpa using hc)
  rw [←he] at h₀
  rw [show a-c=b by rw [he,add_sub_cancel_right]] at h₁
  rw [show a-b=c by rw [he,add_sub_cancel_left]] at h₂
  have h₀' : paired (v.raw e) 0 = v.val a :=
    (v.mul (hp 0 2 (by decide)) (hp 1 3 (by decide))).symm
  have h₁' : paired (v.raw e) 1 = v.val b :=
    (v.mul (hp 0 1 (by decide)) (hp 2 3 (by decide))).symm
  have h₂' : paired (v.raw e) 2 = v.val c :=
    (v.mul (hp 0 3 (by decide)) (hp 1 2 (by decide))).symm
  unfold raw at h₀' h₁' h₂'
  apply ultra_peak <;>
    simp only [v.common_shift,h₀',h₁',h₂',min_add_add_right,add_le_add_iff_right] <;> assumption

end Fiber
end
end Rudin.Distances.Local
