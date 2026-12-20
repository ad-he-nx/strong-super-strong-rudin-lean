module

public import Pivot.SmallSignTests
public import Pivot.SmallCover

@[expose] public section

/-!
# From the integer enumeration to the class-cover hypothesis

The first and second products must use one common torsion tag and one
common translation bit. This file compares the explicit integer table
with the curve-side classes from SmallRepresentatives.
-/

set_option autoImplicit false
noncomputable section
namespace RudinEC
namespace SignData

variable {U V B C : ℤ} {f : SignData → Bool}

private def tags : List (Fin 4 × Bool) :=
  [(0,false), (0,true), (1,false), (1,true),
   (2,false), (2,true), (3,false), (3,true)]

private lemma tag_mem (i : Fin 4) (t : Bool) : (i,t) ∈ tags := by
  rcases dTag_cases i with rfl | rfl | rfl | rfl <;> cases t <;> simp [tags]

private lemma targets_eq :
    targets U V B C =
      tags.map (fun p => (class₀ U V B p.1 p.2, class₁ U V C p.1 p.2)) := by
  simp [targets, tags, class₀, class₁, dClass₀, dClass₁]

theorem hitsTarget_compatible (d : SignData) :
    hitsTarget (targets U V B C) d = true ↔ d.compatible U V B C := by
  rw [hitsTarget_iff, targets_eq]
  constructor
  · rintro ⟨p, mem, hx, hy⟩
    obtain ⟨⟨i,t⟩, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨i, t, hx, hy⟩
  rintro ⟨i, t, hx, hy⟩
  exact ⟨(class₀ U V B i t, class₁ U V C i t),
    List.mem_map.mpr ⟨(i,t), tag_mem i t, rfl⟩, hx, hy⟩

/-- Exact semantics of the Boolean before invoking the filter implication. -/
theorem signCheck_iff :
    signCheck U V B C f = true ↔ (0 < U ∧ U < V) ∧
      ∀ d : SignData, d.eligible U V → f d = true → d.compatible U V B C := by
  simp only [signCheck_spec, hitsTarget_compatible]

/-- This is the table premise in SignData.classCover. All eligible
signatures are enumerated internally. The concrete filter is external. -/
theorem signCheck_sound
    (hf : ∀ d : SignData, d.necessary U V → f d = true)
    (ok : signCheck U V B C f = true) :
    ∀ d : SignData, d.eligible U V → d.necessary U V → d.compatible U V B C := by
  intro d he hn
  exact (signCheck_iff.mp ok).2 d he (hf d hn)

theorem classCover_of_signCheck
    (hf : ∀ d : SignData, d.necessary U V → f d = true)
    (ok : signCheck U V B C f = true) :
    ClassCover U V B C := by
  obtain ⟨⟨hu,hv⟩, _⟩ := signCheck_iff.mp ok
  exact classCover hu hv (signCheck_sound hf ok)

end SignData

/-- In the quartet, the second target weight is b*d. -/
theorem Quad.representatives_of_signCheck (F : Quad) {f : SignData → Bool}
    (hf : ∀ d : SignData, d.necessary F.u F.v → f d = true)
    (ok : SignData.signCheck F.u F.v F.B (F.b*F.d) f = true) :
    RudinDescent.representatives ht F.T :=
  F.representatives_of_classes (SignData.classCover_of_signCheck hf ok)

end RudinEC
