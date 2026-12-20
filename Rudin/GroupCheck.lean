/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.KnownClasses
public import Rudin.Bridge

@[expose] public section


/-! Sufficient, finite, arithmetic conditions for both group hypotheses. -/
namespace Rudin.Elliptic.Pattern
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (p : Pattern)

def binaryTest (mods : List ℕ) :=
  (Test.divisors p.E.C.toNat).all fun r =>
    (Test.divisors p.E.B.toNat).all fun s =>
      (Test.divisors p.E.A.toNat).all fun t =>
        p.known (r*s) (r*t) || !(mods.all (p.E.localTest (r*s) (r*t) (s*t)))

theorem binary_sound {mods : List ℕ} (ht : p.binaryTest mods = true) : p.E.Binary p.P := by
  apply p.E.binary_of_classes
  intro R hr
  cases R with
  | zero => exact Or.inl ⟨0,p.E.outer_zero,zero_add _⟩
  | some x y h =>
    obtain ⟨r,s,t,h₁,h₂,h₃,hs,hu,hv⟩ := p.E.twists hr (Point.xRep_some h)
    have hC : p.E.C.toNat ≠ 0 := by have := p.E.small; omega
    have hB : p.E.B.toNat ≠ 0 := by have := p.E.pos; omega
    have hA : p.E.A.toNat ≠ 0 := by have := p.E.left; omega
    have hr' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hC h₁)
    have hs' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hB h₂)
    have ht' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hA h₃)
    have hpass : mods.all (p.E.localTest (r*s) (r*t) (s*t)) = true :=
      List.all_eq_true.mpr (fun m _ => p.E.local_sound hs m)
    rw [binaryTest] at ht
    have ha := List.all_eq_true.mp ht r (Test.divisor_mem hC h₁)
    have hb := List.all_eq_true.mp ha s (Test.divisor_mem hB h₂)
    have hc := List.all_eq_true.mp hb t (Test.divisor_mem hA h₃)
    apply p.known_sound hr (Point.xRep_some h) (Nat.mul_pos hr' hs') (Nat.mul_pos hr' ht') hu hv
    simpa [hpass] using hc

def groupTest (mods : List ℕ) (j : ℕ) := p.binaryTest mods && p.E.cleanTest j

theorem group_sound {mods : List ℕ} {j : ℕ} (h : p.groupTest mods j = true) : GroupTests p := by
  rw [groupTest,Bool.and_eq_true] at h
  exact ⟨p.binary_sound h.1,p.E.clean_sound h.2⟩

def certificate (mods : List ℕ) (j : ℕ) (pl : Plan) (b : Band) (d : ℤ) :=
  p.groupTest mods j && p.ban pl b d

theorem certificate_sound {mods : List ℕ} {j : ℕ} {pl : Plan} {b : Band}
    {d : ℤ} {x y z : ℕ} {high : Prop} (hd : d ≠ 0) (ha : Aligned p d x y z)
    (hh : pl.high = true → high) (h : p.certificate mods j pl b d = true) :
    Banned b high x y z := by
  rw [certificate,Bool.and_eq_true] at h
  exact ⟨p,d,pl,hd,ha,p.group_sound h.1,hh,h.2⟩

end Rudin.Elliptic.Pattern
