/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ReducedTwists

@[expose] public section


namespace Rudin.Elliptic.Pattern
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (p : Pattern)

def divisors (N : ℕ) := (Test.divisors N).filter fun d => decide (Squarefree d)

theorem divisor_mem {u N : ℕ} (hn : N ≠ 0) (hd : u ∣ N) (hf : Squarefree u) :
    u ∈ divisors N :=
  List.mem_filter.mpr ⟨Test.divisor_mem hn hd,decide_eq_true hf⟩

def reducedBinaryTest (mods : List ℕ) :=
  (divisors p.E.C.toNat).all fun r =>
    (divisors p.E.B.toNat).all fun s =>
      (divisors p.E.A.toNat).all fun t =>
        decide (s.gcd t ≠ 1) || !(mods.all (p.E.localTest (r*s) (r*t) (s*t))) || p.known (r*s) (r*t)

theorem reducedBinary_sound {mods : List ℕ} (ht : p.reducedBinaryTest mods = true) : p.E.Binary p.P := by
  apply p.E.binary_of_classes
  intro R hr
  cases R with
  | zero => exact Or.inl ⟨0,p.E.outer_zero,zero_add _⟩
  | some x y h =>
    obtain ⟨r,s,t,h₁,h₂,h₃,fr,fs,ft,hst,hs,hu,hv⟩ := p.E.reduced_twists hr (Point.xRep_some h)
    have hC : p.E.C.toNat ≠ 0 := by have := p.E.small; omega
    have hB : p.E.B.toNat ≠ 0 := by have := p.E.pos; omega
    have hA : p.E.A.toNat ≠ 0 := by have := p.E.left; omega
    have hr' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hC h₁)
    have hs' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hB h₂)
    have ht' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hA h₃)
    have hpass : mods.all (p.E.localTest (r*s) (r*t) (s*t)) = true :=
      List.all_eq_true.mpr (fun m _ => p.E.local_sound hs m)
    rw [reducedBinaryTest] at ht
    have ha := List.all_eq_true.mp ht r (divisor_mem hC h₁ fr)
    have hb := List.all_eq_true.mp ha s (divisor_mem hB h₂ fs)
    have hc := List.all_eq_true.mp hb t (divisor_mem hA h₃ ft)
    apply p.known_sound hr (Point.xRep_some h) (Nat.mul_pos hr' hs') (Nat.mul_pos hr' ht') hu hv
    simpa [hpass,hst.gcd_eq_one] using hc

def reducedGroupTest (mods : List ℕ) (j : ℕ) := p.reducedBinaryTest mods && p.E.cleanTest j

theorem reducedGroup_sound {mods : List ℕ} {j : ℕ} (h : p.reducedGroupTest mods j = true) : GroupTests p := by
  rw [reducedGroupTest,Bool.and_eq_true] at h
  exact ⟨p.reducedBinary_sound h.1,p.E.clean_sound h.2⟩

def reducedFastReady (d j L M : ℕ) (mods : List ℕ) :=
  p.reducedGroupTest mods j && decide (p.c ≤ 2048) && p.oddTest && p.parentRoots d &&
    p.z₀.cover ⟨L,M,[],false⟩

theorem reducedFastReady_sound {d g j L M : ℕ} {mods : List ℕ}
    (hf : Squarefree d) (hg : 0 < g) (he : p.base = (d:ℤ)*g^2)
    (ht : p.reducedFastReady d j L M mods = true) : p.Ready M := by
  simp only [reducedFastReady,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h,hc⟩,ho⟩,hp⟩,ha⟩ := ht
  exact ⟨p.reducedGroup_sound h,hc,ho,p.parentRoots_sound hf hg he hp,L,ha⟩

end Rudin.Elliptic.Pattern
