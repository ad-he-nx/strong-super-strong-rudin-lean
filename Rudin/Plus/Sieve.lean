module

/- Adapted from Evan Sinclair Smith, Pivot.SmallWideSieve.
Inclusive spans and an additional test for ties. See NOTICE-Smith. -/

public import Rudin.Plus.Chain
public import Pivot.SmallWideHeight
public import Rudin.Plus.Check

@[expose] public section

/-! Check selected quadratic-residue masks at every possible odd m and dilation.
The product P supplies one common modulus to the recurrence. -/
set_option autoImplicit false
namespace RudinSmall.Plus
open RudinEC RudinEC.SpanExtra

theorem wide_bit {F : Quad} {b c d h m : ℕ} {s : ℤ}
    (eb : F.b = b) (ec : F.c = c) (ed : F.d = d) (eh : F.h = 1)
    (adm : F.scaledAdmissible h s m) (P : ℕ) (ts : List Table) {i : ℤ}
    (lo : -155 ≤ i) (hi : i ≤ 155) (hit : IsSquare (F.r^2+i*s)) :
    (together P b c d h m ts).testBit (i+155).toNat = true := by
  unfold together
  split
  · exact full_hit (by omega)
  next nz =>
    refine byNumber_hit _ (by omega) ?_
    intro bits num
    apply combined_hit bits ts lo hi
    have root := adm i hit P (by omega) bits num
    unfold Quad.u Quad.v Quad.B Quad.H at root
    rw [eb,ec,ed,eh,one_mul] at root
    have cd : c ≤ d := by have := F.cd; omega
    have bd : b ≤ d := by have := F.bc; omega
    simp only [Nat.cast_mul,Nat.cast_sub cd,Nat.cast_sub bd,mul_assoc] at root ⊢
    exact root

def wideTestRow (P b c d h i : ℕ) (ts : List Table) : Bool :=
  screen (h*d) (together P b c d h (2*i+1) ts)

def wideTestScale (P b c d M h : ℕ) (rows : List (List Table)) : Bool :=
  sweep (wideTestRow P b c d h) ((M-1)/2) rows 1

def wideTest (P b c d M : ℕ) (matrix : List (List (List Table))) : Bool :=
  sweep (wideTestScale P b c d M) (109/d) matrix 1

def WideExcluded (b c d h : ℕ) : Prop :=
  ∀ F : Quad, F.b = b → F.c = c → F.d = d → F.h = 1 → |F.q| < 2^3207 →
    ∀ s : ℤ, F.q = h*s → ∀ (K : ℕ) (j : Fin K → ℤ), WideDense (h*d) K j →
      (∀ i, IsSquare (F.r^2+j i*s)) → False

def WideCore (b c d : ℕ) : Prop :=
  0 < b ∧ b < c ∧ c < d ∧ d ≤ 50 ∧
    ∀ h : ℕ, 0 < h → h*d ≤ 109 → WideExcluded b c d h

theorem wide_core {P b c d M : ℕ} (b0 : 0 < b) (bc : b < c) (cd : c < d) (capd : d ≤ 50)
    (cert : WideHeight b c d M) {matrix : List (List (List Table))}
    (clear : wideTest P b c d M matrix = true) : WideCore b c d := by
  refine ⟨b0,bc,cd,capd,?_⟩
  intro h lo cap
  have hi := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr cap
  unfold wideTest at clear
  obtain ⟨rows,test⟩ := sweep_at clear lo hi
  intro F eb ec ed eh bnd s step K j e hits
  obtain ⟨m,low,⟨i,rfl⟩,upper,adm⟩ := cert.valid F eb ec ed bnd h s step
  unfold wideTestScale at test
  obtain ⟨ts,ok⟩ := sweep_at (k:=i) test (by omega) (by omega)
  apply screen_excludes e _ ok
  intro t
  have limits := e.limits t
  exact wide_bit eb ec ed eh adm P ts (by omega) limits.2 (hits t)

end RudinSmall.Plus
