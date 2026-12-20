module

public import Pivot.SmallDifferential
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
If a nonzero multiple has integral abscissa, the original abscissa is
integral. We allow denominators at primes of bad reduction. The proof uses
the first and third, then first and second coordinates of the symmetric
map. No statement about good reduction or a formal group is needed.
-/

set_option autoImplicit false
noncomputable section
namespace RudinEC

variable {U V p : ℤ} {P Q : (E U V).Point}

lemma cross_symmetric (P Q : (E U V).Point) :
    xNum U V (X P) (Z P) (X Q) (Z Q) * (Z (P+Q) * Z (P-Q)) =
      xDen (X P) (Z P) (X Q) (Z Q) * (X (P+Q) * X (P-Q)) ∧
    xNum U V (X P) (Z P) (X Q) (Z Q) * (X (P+Q)*Z (P-Q)+Z (P+Q)*X (P-Q)) =
      xMid U V (X P) (Z P) (X Q) (Z Q) * (X (P+Q) * X (P-Q)) := by
  obtain ⟨s,_,ax,az⟩ := rep (P+Q)
  obtain ⟨t,_,bx,bz⟩ := rep (P-Q)
  obtain ⟨r,_,e,f,g⟩ := differential (rep P) (rep Q)
  constructor
  · apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_mul,ax,az,bx,bz,e,g]
    ring
  · apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_mul,Int.cast_add,ax,az,bx,bz,e,f]
    ring

lemma coprime_at (hp : Prime p) (hpz : p ∣ Z P) : ¬p ∣ X P :=
  fun hx => hp.not_unit ((prim P).isUnit_of_dvd' hx hpz)

lemma add_at_denominator (hp : Prime p) (a : p ∣ Z P) (b : p ∣ Z Q) :
    p ∣ Z (P+Q) := by
  have h0 : ¬p ∣ xNum U V (X P) (Z P) (X Q) (Z Q) := by
    intro h
    have z := dvd_add (hp.dvd_of_dvd_pow (a:=X P * X Q-U*V*Z P*Z Q) (n:=2) h)
      (dvd_mul_of_dvd_right b (U*V*Z P))
    rw [sub_add_cancel] at z
    exact (hp.dvd_or_dvd z).elim (coprime_at hp a) (coprime_at hp b)
  have h1 : p ∣ xDen (X P) (Z P) (X Q) (Z Q) :=
    dvd_pow (dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)) (by decide : 2 ≠ 0)
  have h2 : p ∣ xMid U V (X P) (Z P) (X Q) (Z Q) :=
    dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)) _) (dvd_mul_of_dvd_right b _)) _
  obtain ⟨e,f⟩ := cross_symmetric P Q
  replace h1 := (hp.dvd_or_dvd (e.symm ▸ dvd_mul_of_dvd_left h1 (X (P+Q)*X (P-Q)) :
      p ∣ xNum U V (X P) (Z P) (X Q) (Z Q) * (Z (P+Q)*Z (P-Q)))).resolve_left h0
  replace h2 := (hp.dvd_or_dvd (f.symm ▸ dvd_mul_of_dvd_left h2 (X (P+Q)*X (P-Q)) :
      p ∣ xNum U V (X P) (Z P) (X Q) (Z Q) * (X (P+Q)*Z (P-Q)+Z (P+Q)*X (P-Q)))).resolve_left h0
  rcases hp.dvd_or_dvd h1 with ha|hb
  · exact ha
  have w := dvd_sub h2 (dvd_mul_of_dvd_right hb (X (P+Q)))
  rw [add_sub_cancel_left] at w
  exact (hp.dvd_or_dvd w).resolve_right (coprime_at hp hb)

@[simp] lemma Z_neg (P : (E U V).Point) : Z (-P) = Z P := by simp [Z]
@[simp] lemma X_neg (P : (E U V).Point) : X (-P) = X P := by simp [X]

lemma Z_nonneg (P : (E U V).Point) : 0 ≤ Z P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  exact (Z_pos h).le

lemma mult_at_denominator (hp : Prime p) (a : p ∣ Z P) (m : ℤ) : p ∣ Z (m • P) := by
  have all (n : ℕ) : p ∣ Z (n • P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul]
      exact add_at_denominator hp ih a
  cases m with
  | ofNat n =>
    change p ∣ Z ((n:ℤ) • P)
    rw [natCast_zsmul]
    exact all n
  | negSucc n =>
    rw [negSucc_zsmul,Z_neg]
    exact all (n+1)

theorem integral_of_multiple {m : ℤ} (h : Z (m • P) = 1) : Z P = 1 := by
  by_contra ne
  have ne' : (Z P).natAbs ≠ 1 := by
    have := Z_nonneg P
    omega
  obtain ⟨p,hp,a⟩ := Int.exists_prime_and_dvd ne'
  have a' := mult_at_denominator hp a m
  rw [h] at a'
  exact hp.not_unit (isUnit_of_dvd_one a')

end RudinEC
