module

public import Pivot.SmallRepresentatives
public import Pivot.SmallDenominator
public import Pivot.SmallNormalize

@[expose] public section

/-! The candidate elimination obligations for representatives are purely
integral. They involve simultaneous tests of the two Kummer coordinates
and congruences, with no reference to points of unbounded height. -/
set_option autoImplicit false
noncomputable section
namespace RudinEC.SignData

variable {U V B C : ℤ} {d : SignData}

def compatible (d : SignData) (U V B C : ℤ) : Prop :=
  ∃ (i : Fin 4) (t : Bool),
    IsSquare (d.u * class₀ U V B i t) ∧ IsSquare (d.v * class₁ U V C i t)

def necessary (d : SignData) (U V : ℤ) : Prop :=
  (d.affine 128 U V ∨ (¬ (2:ℤ) ∣ d.u) ∧
    (d.vertical 8 0 U V ∨ d.vertical 8 4 U V)) ∧
  ∀ p : ℕ, p.Prime → d.affine ((p:ℤ)^2) U V ∨
    (¬ (p:ℤ) ∣ d.u) ∧ d.vertical ((p:ℤ)^2) 0 U V

lemma locally.necessary (h : d.locally U V) : d.necessary U V :=
  ⟨dyadic_chart h,fun _ p => prime_chart p h⟩

lemma compare {x : ℚ} {a c : ℤ} (m : ∃ r : ℚ, x = a*r^2) (g : IsSquare (a*c)) :
    IsSquare (x*(c:ℚ)) := by
  obtain ⟨r,rfl⟩ := m
  have s := (Rat.isSquare_intCast_iff.mpr g).mul (IsSquare.sq r)
  rw [Int.cast_mul] at s
  convert s using 1
  ring

theorem classCover (pos : 0 < U) (lt : U < V)
    (table : ∀ d : SignData, d.eligible U V → d.necessary U V → d.compatible U V B C) :
    ClassCover U V B C := by
  intro x y h a b c
  have s : IsSquare (x*(x+U)*(x+V)) :=
    ((equation (U:=U) (V:=V) x y).mp h.1) ▸ IsSquare.sq y
  obtain ⟨d,e,w,m,n⟩ := extract pos lt s a b c
  obtain ⟨i,t,u,v⟩ := table d e w.necessary
  exact ⟨i,t,compare m u,compare n v⟩

end RudinEC.SignData
