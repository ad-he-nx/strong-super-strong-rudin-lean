/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Rows

@[expose] public section


namespace Rudin.Elliptic.Pattern
open Descent
variable (p : Pattern)

/-- Enumerate by the square root after removing the squarefree part
of the distinguished numerator. Only linearly many roots are needed. -/
def parentRoots (d : ℕ) :=
  (List.range (2*p.E.B.toNat)).all fun i =>
    let u : ℤ := d*i^2
    decide (u < p.E.B ∨ u = p.base ∨ 3*p.E.B^2 ≤ u) || !(p.candidate u)

theorem parentRoots_sound {d g : ℕ} (hf : Squarefree d) (hg : 0 < g)
    (he : p.base = (d:ℤ)*g^2) (ht : p.parentRoots d = true) : p.parentFree = true := by
  rw [parentFree,Test.scan_iff]
  intro u hl hu
  have hb := p.E.pos
  have hb' : (0:ℤ) < 3*p.E.B^2-p.E.B := by nlinarith
  split
  next => rfl
  next hn =>
    apply Bool.eq_true_of_not_eq_false
    intro h
    have hc : p.candidate u = true := by simpa using h
    have hx := hc
    rw [candidate,Bool.and_eq_true,Bool.and_eq_true,sq_iff,he,Rat.isSquare_intCast_iff] at hx
    have hs : IsSquare (d*u) := by
      apply cancel_sq hg
      rw [←Int.isSquare_natCast_iff]
      push_cast
      rw [show (g:ℤ)^2*(d*u) = u*(d*(g:ℤ)^2) by ring]
      exact hx.1.1
    obtain ⟨i,hi⟩ := twice_sq hf hs rfl
    have hi' : (u:ℤ) = d*(i:ℤ)^2 := by exact_mod_cast hi
    have hl' : p.E.B ≤ (u:ℤ) := by omega
    have hu' : (u:ℤ) < 3*p.E.B^2 := by omega
    have hd : (1:ℤ) ≤ d := by exact_mod_cast (show 1 ≤ d from Nat.pos_of_ne_zero hf.ne_zero)
    have hm : i < 2*p.E.B.toNat := by
      by_contra! h
      have hh : 2*p.E.B ≤ (i:ℤ) := by omega
      linarith only [hi',hu',pow_le_pow_left₀ (by positivity) hh 2,
        mul_le_mul_of_nonneg_right hd (sq_nonneg (i:ℤ)),sq_nonneg p.E.B]
    have hx' := List.all_eq_true.mp ht i (List.mem_range.mpr hm)
    simp only [←hi',hc,Bool.not_true,Bool.or_false,decide_eq_true_eq] at hx'
    omega

def fastReady (d j L M : ℕ) (mods : List ℕ) :=
  p.groupTest mods j && decide (p.c ≤ 2048) && p.oddTest && p.parentRoots d &&
    p.z₀.cover ⟨L,M,[],false⟩

theorem fastReady_sound {d g j L M : ℕ} {mods : List ℕ}
    (hf : Squarefree d) (hg : 0 < g) (he : p.base = (d:ℤ)*g^2)
    (ht : p.fastReady d j L M mods = true) : p.Ready M := by
  simp only [fastReady,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h,hc⟩,ho⟩,hp⟩,ha⟩ := ht
  exact ⟨p.group_sound h,hc,ho,p.parentRoots_sound hf hg he hp,L,ha⟩

end Rudin.Elliptic.Pattern
