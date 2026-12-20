/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SharpDistances
public import Mathlib.Data.Nat.ModEq

@[expose] public section


/-! The 2- and 3-parts of the ten distances. It suffices to truncate
each contribution at 4 and 3 respectively. -/
namespace Rudin.Distances

private def truncated (m a b c d : ℕ) :=
  let g := fun x => Nat.gcd x m
  (g a*g d)*(g b*g c)*(g (a+b)*g (c+d))*(g (a+b+c)*g (b+c+d))*
    g (b+c)*g (a+b+c+d)

private theorem divides (m a b c d : ℕ) :
    truncated m (a%m) (b%m) (c%m) (d%m) ∣ ten a b c d := by
  have dv {x y : ℕ} (h : x ≡ y [MOD m]) :
      Nat.gcd x m ∣ y := (h.dvd_iff (Nat.gcd_dvd_right x m)).mp (Nat.gcd_dvd_left x m)
  have ha := Nat.mod_modEq a m
  have hb := Nat.mod_modEq b m
  have hc := Nat.mod_modEq c m
  have hd := Nat.mod_modEq d m
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dv ha) (dv hd)) (Nat.mul_dvd_mul (dv hb) (dv hc)))
      (Nat.mul_dvd_mul (dv (ha.add hb)) (dv (hc.add hd))))
      (Nat.mul_dvd_mul (dv ((ha.add hb).add hc)) (dv ((hb.add hc).add hd))))
    (dv (hb.add hc))) (dv (((ha.add hb).add hc).add hd))

private theorem two_test : ∀ a b c d : Fin 4,
    2^5 ∣ truncated 4 a b c d := by decide +kernel
private theorem three_test : ∀ a b c d : Fin 3,
    3^2 ∣ truncated 3 a b c d := by decide +kernel

theorem wild (a b c d : ℕ) : 2^5 ∣ ten a b c d ∧ 3^2 ∣ ten a b c d := by
  constructor
  · apply dvd_trans _ (divides 4 a b c d)
    exact two_test ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
      ⟨_,Nat.mod_lt c (by decide)⟩ ⟨_,Nat.mod_lt d (by decide)⟩
  · apply dvd_trans _ (divides 3 a b c d)
    exact three_test ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
      ⟨_,Nat.mod_lt c (by decide)⟩ ⟨_,Nat.mod_lt d (by decide)⟩

end Rudin.Distances
