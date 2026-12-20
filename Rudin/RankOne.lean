/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Northcott

@[expose] public section


/-! A rank-one argument from a binary descent. The height never
increases above the larger starting height. A repeated point therefore
provides an integral relation, without a finite-generation assumption. -/
namespace Rudin.Elliptic.Split
variable (E : Split) {P Q : E.Pt}

def Binary (P : E.Pt) : Prop :=
  ∀ R : E.Pt, E.Outer R → ∃ S : E.Pt, E.Outer S ∧
    (R+R = (S+S)+(S+S) ∨ R+R = (P+P)+((S+S)+(S+S)))

/-- The extra torsion class disappears after one doubling. -/
theorem binary_of_classes (h : ∀ R : E.Pt, E.Outer R →
    E.Twice R ∨ E.Twice (R-E.tors) ∨ E.Twice (R-P) ∨ E.Twice (R-P-E.tors)) :
    E.Binary P := by
  intro R hr
  rcases h R hr with ⟨S,hs,he⟩|⟨S,hs,he⟩|⟨S,hs,he⟩|⟨S,hs,he⟩
  · exact ⟨S,hs,Or.inl (by rw [he])⟩
  · refine ⟨S,hs,Or.inl ?_⟩
    rw [he,show R-E.tors+(R-E.tors) = R+R-(E.tors+E.tors) by abel,E.tors_double,sub_zero]
  · exact ⟨S,hs,Or.inr (by rw [he]; abel)⟩
  · refine ⟨S,hs,Or.inr ?_⟩
    rw [he,show P+P+(R-P-E.tors+(R-P-E.tors)) = R+R-(E.tors+E.tors) by abel,
      E.tors_double,sub_zero]

theorem descend (h : E.Binary P) (hp : E.Outer P) {H : ℝ} (hl : E.height P ≤ H)
    (hq : E.Outer Q) (hu : E.height Q ≤ H) :
    ∃ (S : E.Pt) (e : ℤ), E.Outer S ∧ E.height S ≤ H ∧
      Q+Q=e • (P+P)+(2:ℤ) • (S+S) := by
  obtain ⟨S,hs,he⟩ := h Q hq
  have hh := E.height_double (E.outer_double hs)
  rw [E.height_double hs] at hh
  rcases he with he|he
  · refine ⟨S,0,hs,?_,by rw [zero_zsmul,zero_add,two_zsmul]; exact he⟩
    rw [←he,E.height_double hq] at hh
    linarith only [hu,hh,E.height_pos hq]
  · refine ⟨S,1,hs,?_,by rw [one_zsmul,two_zsmul]; exact he⟩
    have hc : Q-P+(Q-P) = S+S+(S+S) := by
      rw [show Q-P+(Q-P) = Q+Q-(P+P) by abel,he,add_sub_cancel_left]
    rw [←hc,E.height_double (E.outer_sub hq hp)] at hh
    linarith only [hh,E.parallelogram hq hp,E.height_pos (E.outer_add hq hp),hl,hu]

theorem decompose (h : E.Binary P) (hp : E.Outer P) (hq : E.Outer Q) (j : ℕ) :
    ∃ (R : E.Pt) (a : ℤ), E.Outer R ∧ E.height R ≤ max (E.height P) (E.height Q) ∧
      Q+Q=a • (P+P)+(2^j:ℤ) • (R+R) := by
  induction j with
  | zero => exact ⟨Q,0,hq,le_max_right _ _,by simp⟩
  | succ j ih =>
    obtain ⟨R,a,hr,hu,he⟩ := ih
    obtain ⟨S,e,hs,hb,hs'⟩ := E.descend h hp (le_max_left _ _) hr hu
    refine ⟨S,a+2^j*e,hs,hb,?_⟩
    rw [he,hs',zsmul_add _ _ (2^j:ℤ),add_zsmul,←mul_smul,←mul_smul,pow_succ,add_assoc]

theorem relation (h : E.Binary P) (hp : E.Outer P) (hq : E.Outer Q) :
    ∃ m l : ℤ, 0 < m ∧ m • (Q+Q) = l • (P+P) := by
  choose R a hR hh he using E.decompose h hp hq
  obtain ⟨i,j,hij,heq⟩ := E.collision (R:=R) (fun k => ⟨hR k,hh k⟩)
  refine ⟨2^j-2^i,2^j*a i-2^i*a j,sub_pos.mpr
    (pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hij),?_⟩
  have h₁ := congrArg (fun T => (2^j:ℤ) • T) (he i)
  have h₂ := congrArg (fun T => (2^i:ℤ) • T) (he j)
  rw [heq,zsmul_add (a i • (P+P)) _ _,←mul_smul,←mul_smul,mul_comm (2^j:ℤ) (2^i)] at h₁
  rw [zsmul_add (a j • (P+P)) _ _,←mul_smul,←mul_smul] at h₂
  rw [sub_zsmul,sub_zsmul,h₁,h₂]
  abel

end Rudin.Elliptic.Split
