module

public import Pivot.SmallSatBridge
public import Pivot.SmallSignFilterCover
public import Pivot.SmallExtra
public import Pivot.SmallDenseCheck
public import Pivot.SmallEmbedChecks

@[expose] public section

/-!
Combine three arithmetic checks and a small covering certificate.
Different moduli may be used at each odd multiple and each dilation.
-/
set_option autoImplicit false
namespace RudinSmall
open RudinEC RudinEC.SmallExtra

/-- The upper bound is inclusive. A list ending too soon fails. -/
def sweep {α : Type} (test : ℕ → α → Bool) (bound : ℕ) : List α → ℕ → Bool
  | [], i => decide (bound < i)
  | x::xs, i => test i x && sweep test bound xs (i+1)

theorem sweep_at {α : Type} {test : ℕ → α → Bool} {bound : ℕ} {xs : List α} {i : ℕ}
    (pass : sweep test bound xs i = true) {k : ℕ} (lo : i ≤ k) (hi : k ≤ bound) :
    ∃ x, test k x = true := by
  induction xs generalizing i with
  | nil =>
    rw [sweep,decide_eq_true_eq] at pass
    omega
  | cons x xs ih =>
    rw [sweep,Bool.and_eq_true] at pass
    rcases lo.eq_or_lt with e|lt
    · exact ⟨x, e ▸ pass.1⟩
    exact ih pass.2 lt

def rowTest (b c d h i : ℕ) (ts : List Table) : Bool :=
  denseCheck (h*d) (tableMask b c d h (2*i+1) ts)

def scaleTest (b c d M h : ℕ) (rows : List (List Table)) : Bool :=
  sweep (rowTest b c d h) ((M-1)/2) rows 1

def tableTest (b c d M : ℕ) (matrix : List (List (List Table))) : Bool :=
  sweep (scaleTest b c d M) (50/d) matrix 1

/-- A uniform multiplier estimate over dilations and translations. -/
structure HeightCert (b c d M : ℕ) : Prop where
  valid : ∀ F : Quad, F.b = b → F.c = c → F.d = d →
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ m ≤ M ∧ F.admissible m

theorem heightCert {b c d M rounds L j : ℕ}
    (signs : SignData.shapeSigns b c d = true)
    (sat : SmallSat.pairCheck b c d rounds = true)
    (large : 200 < 3*L)
    (floor : Quad.floorTest ((b:ℤ)*((d:ℤ)-c)) ((c:ℤ)*((d:ℤ)-b)) ((b:ℤ)*c) L j)
    (hi : Quad.cutoff L j ≤ M) : HeightCert b c d M := by
  constructor
  intro F eb ec ed
  rw [← eb,← ec,← ed] at signs sat floor
  obtain ⟨m,lo,odd,cap,adm⟩ := F.sieve_of_checks
    (F.representatives_of_shapeSigns signs) rounds sat L j large floor
  exact ⟨m,lo,odd,cap.trans hi,adm⟩

theorem excluded_of_scale {b c d h M : ℕ} {rows : List (List Table)}
    (cert : HeightCert b c d M) (pass : scaleTest b c d M h rows = true) :
    Excluded b c d h := by
  intro F eb ec ed eh K j e
  obtain ⟨m,lo,⟨i,rfl⟩,cap,adm⟩ := cert.valid F eb ec ed
  unfold scaleTest at pass
  obtain ⟨ts,ok⟩ := sweep_at (k:=i) pass (by omega) (by omega)
  apply denseCheck_excludes (M:=tableMask F.b F.c F.d F.h (2*i+1) ts) e
  · intro t
    have pos := mul_pos F.h0 F.d0
    have lower := e.lo t
    exact F.tableMask_hit adm ts (by omega) (e.hi t) (e.hit t)
  rw [eh,ed,eb,ec,← Nat.cast_mul, Int.toNat_natCast]
  exact ok

theorem core_of_matrix {b c d M : ℕ} (b0 : 0 < b) (bc : b < c) (cd : c < d)
    (cert : HeightCert b c d M) {matrix : List (List (List Table))}
    (clear : tableTest b c d M matrix = true) : CoreClear b c d := by
  refine ⟨b0,bc,cd,?_⟩
  intro h lo cap
  have hi := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr cap
  unfold tableTest at clear
  obtain ⟨rows,test⟩ := sweep_at clear lo hi
  exact excluded_of_scale cert test

end RudinSmall
