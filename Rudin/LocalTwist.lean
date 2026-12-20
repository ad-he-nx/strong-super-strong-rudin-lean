/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Twists

@[expose] public section


namespace Rudin.Elliptic.Split
variable (E : Split)

/-- The scaled square residues modulo m. -/
def residues (m d : ℕ) := ((List.range m).map fun x => d*x^2%m).dedup

theorem mem_residues {m : ℕ} (hm : 0 < m) (d x : ℕ) : d*x^2%m ∈ residues m d := by
  rw [residues,List.mem_dedup,List.mem_map]
  exact ⟨x%m,List.mem_range.mpr (Nat.mod_lt x hm),((Nat.mod_modEq x m).pow 2).mul_left d⟩

theorem gcd_residues {u v : ℕ} (h : Nat.Coprime u v) (m : ℕ) :
    Nat.gcd (u%m) (Nat.gcd (v%m) m) = 1 := by
  rw [←Nat.gcd_rec,Nat.gcd_left_comm,←Nat.gcd_assoc,Nat.gcd_comm m (u%m),
    ←Nat.gcd_rec,Nat.gcd_assoc,h.gcd_eq_one,Nat.gcd_one_right]

/-- Passing m=0 disables this filter. No primality is needed. -/
def localTest (d e f m : ℕ) :=
  if m = 0 then true else
  let ys := residues m e
  let zs := residues m f
  let vs := residues m 1
  (residues m d).any fun u =>
    vs.any fun v =>
      decide (Nat.gcd u (Nat.gcd v m) = 1) &&
      ys.any (fun y => decide (u = (y+E.C.toNat*v)%m)) &&
      zs.any (fun z => decide (u = (z+E.B.toNat*v)%m))

theorem local_sound {d e f : ℕ} (hs : E.Soluble d e f) (m : ℕ) :
    E.localTest d e f m = true := by
  obtain ⟨x,y,z,w,hc,he,hf⟩ := hs
  rw [localTest]
  split
  · rfl
  next hn =>
    have hm := Nat.pos_of_ne_zero hn
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨_,mem_residues hm d x,w^2%m,by simpa using mem_residues hm 1 w,
      ⟨gcd_residues hc m,_,mem_residues hm e y,?_⟩,_,mem_residues hm f z,?_⟩
    · rw [he]
      exact ((Nat.mod_modEq _ m).add ((Nat.mod_modEq _ m).mul_left _)).symm
    · rw [hf]
      exact ((Nat.mod_modEq _ m).add ((Nat.mod_modEq _ m).mul_left _)).symm

end Rudin.Elliptic.Split
