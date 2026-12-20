module

public import Pivot.SmallSignFilter
public import Pivot.SmallSignCover

@[expose] public section

/-!
# From a prime-filtered row to the quartet representatives

The filter implication requires only the chart alternatives. Numerical
certificates can import SmallSignFilter without importing this adapter.
-/
set_option autoImplicit false
noncomputable section
namespace RudinEC
namespace SignData

/-- The hf premise of signCheck_sound, including signatures which have
not been proved eligible. -/
theorem signFilter_hf (U V : ℤ) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    ∀ d : SignData, d.necessary U V → signFilter U V ps d = true := by
  intro d h
  rw [signFilter,Bool.and_eq_true]
  refine ⟨dyadicCheck_sound h.1, List.all_eq_true.mpr ?_⟩
  intro p mem
  exact primeCheck_sound (hp p mem) (h.2 p (hp p mem))

theorem oddChoices_hf (U V : ℤ) :
    ∀ d : SignData, d.necessary U V → signFilter U V (oddChoices U V) d = true :=
  signFilter_hf U V _ (oddChoices_prime U V)

theorem classCover_of_filteredSigns {U V B C : ℤ} {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (ok : filteredSigns U V B C ps = true) :
    ClassCover U V B C := by
  rw [filteredSigns_eq] at ok
  exact classCover_of_signCheck (signFilter_hf U V ps hp) ok

end SignData

theorem Quad.representatives_of_filteredSigns (F : Quad) {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime)
    (ok : SignData.filteredSigns F.u F.v F.B (F.b*F.d) ps = true) :
    RudinDescent.representatives ht F.T := by
  rw [SignData.filteredSigns_eq] at ok
  exact F.representatives_of_signCheck (SignData.signFilter_hf F.u F.v ps hp) ok

/-- The four factors are U = b(d-c), V = c(d-b), B = bc and C = bd. -/
theorem Quad.representatives_of_shapeSigns (F : Quad)
    (ok : SignData.shapeSigns F.b F.c F.d = true) :
    RudinDescent.representatives ht F.T :=
  F.representatives_of_filteredSigns (SignData.oddChoices_prime F.u F.v) ok

theorem Quad.representatives_of_signBatch (F : Quad) {rs : List (ℤ × ℤ × ℤ)}
    (ok : rs.all SignData.rowSigns = true) (mem : (F.b,F.c,F.d) ∈ rs) :
    RudinDescent.representatives ht F.T :=
  F.representatives_of_shapeSigns (SignData.signs_of_batch ok mem)

end RudinEC
