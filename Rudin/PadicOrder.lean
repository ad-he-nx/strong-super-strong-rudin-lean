/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.LocalMean

@[expose] public section


/-! A real additive order on the nonzero elements of a field of
characteristic zero. No convention on the value at zero is needed. -/
namespace Rudin.Distances.Local

structure Order (p : ℕ) (F : Type*) [Field F] [CharZero F] where
  prime : p.Prime
  val : F → ℝ
  mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  sub : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → x ≠ y → min (val x) (val y) ≤ val (x-y)
  nat : ∀ n : ℕ, 0 < n → val (n:F) = ord p n

namespace Order
variable {F : Type*} [Field F] [CharZero F] {p : ℕ} (v : Order p F)
variable {x y : F}

theorem sq_val (hx : x ≠ 0) : v.val (x^2) = 2*v.val x := by rw [sq,v.mul hx hx]; ring

theorem neg (x : F) : v.val (-x) = v.val x := by
  by_cases hx : x = 0
  · simp [hx]
  have hh := v.sq_val (neg_ne_zero.mpr hx)
  rw [neg_sq,v.sq_val hx] at hh
  linarith

theorem int (a : ℤ) (ha : a ≠ 0) : v.val (a:F) = ord p a.natAbs := by
  have hh := v.nat a.natAbs (Int.natAbs_pos.mpr ha)
  have he : (a.natAbs:ℤ) = a ∨ (a.natAbs:ℤ) = -a := by omega
  rw [←Int.cast_natCast] at hh
  rcases he with he|he
  · rwa [he] at hh
  · rwa [he,Int.cast_neg,v.neg] at hh

theorem two (hp : 5 ≤ p) : v.val 2 = 0 := by
  have hh := v.nat 2 (by decide)
  have he : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  simpa [ord,Nat.factorization_eq_zero_of_not_dvd he] using hh

theorem add (hx : x ≠ 0) (hy : y ≠ 0) (he : x+y ≠ 0) :
    min (v.val x) (v.val y) ≤ v.val (x+y) := by
  have hh := v.sub hx (neg_ne_zero.mpr hy) (show x ≠ -y by
    intro he'; apply he; rw [he',neg_add_cancel])
  rwa [v.neg,sub_neg_eq_add] at hh

theorem strict_sub (hx : x ≠ 0) (hy : y ≠ 0) (he : x ≠ y) (hl : v.val x < v.val y) :
    v.val (x-y) = v.val x := by
  have hh := v.sub hx hy he
  rw [min_eq_left hl.le] at hh
  refine le_antisymm ?_ hh
  by_contra! h
  have hc := v.add (sub_ne_zero.mpr he) hy (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at hc
  exact (lt_min h hl).not_ge hc

theorem sub_swap (x y : F) : v.val (x-y) = v.val (y-x) := by
  rw [←v.neg (x-y),neg_sub]

theorem strict_sub' (hx : x ≠ 0) (hy : y ≠ 0) (he : x ≠ y) (hl : v.val y < v.val x) :
    v.val (x-y) = v.val y := by
  rw [v.sub_swap,v.strict_sub hy hx he.symm hl]

theorem two_min (hp : 5 ≤ p) (hx : x ≠ 0) (hy : y ≠ 0) (hd : x ≠ y) (hs : x+y ≠ 0) :
    min (v.val (x-y)) (v.val (x+y)) = min (v.val x) (v.val y) := by
  refine le_antisymm ?_ (le_min (v.sub hx hy hd) (v.add hx hy hs))
  have h₂ : (2:F) ≠ 0 := by norm_num
  have h₁ := v.add (sub_ne_zero.mpr hd) hs
    (by rw [show x-y+(x+y)=2*x by ring]; exact mul_ne_zero h₂ hx)
  rw [show x-y+(x+y)=2*x by ring,v.mul h₂ hx,v.two hp,zero_add] at h₁
  have h₃ := v.sub hs (sub_ne_zero.mpr hd) (fun he => by
    have hh := sub_eq_zero.mpr he
    rw [show x+y-(x-y)=2*y by ring] at hh
    exact mul_ne_zero h₂ hy hh)
  rw [show x+y-(x-y)=2*y by ring,v.mul h₂ hy,v.two hp,zero_add,min_comm] at h₃
  exact le_min h₁ h₃

theorem unit_step {q a : ℕ} (h : a.Coprime q) (hq : 0 < q) (ha : 0 < a) (hp : 0 < ord p a) :
    v.val (q:F) = 0 := by
  have hd : p ∣ a := (v.prime.dvd_iff_one_le_factorization ha.ne').mpr (by
    unfold ord at hp; exact_mod_cast hp)
  have hn : ¬p ∣ q := by
    intro hh
    have he := Nat.dvd_gcd hd hh
    rw [Nat.coprime_iff_gcd_eq_one.mp h] at he
    exact v.prime.ne_one (Nat.dvd_one.mp he)
  rw [v.nat q hq,ord,Nat.factorization_eq_zero_of_not_dvd hn,Nat.cast_zero]

end Order
end Rudin.Distances.Local
