module

public import Pivot.SmallResidueMasks
public import Pivot.SmallSignTests

@[expose] public section

/-!
# Local conditions in the signed divisor check

The two chart alternatives in SmallNormalize are the inputs here. The
vertical branches use the smaller moduli and square conditions in the
integer program. The outer all-divisor check performs the local tests first.
-/

set_option autoImplicit false

namespace RudinEC.SignData

variable {d : SignData} {U V B C x a b c r t z i m h : ℤ} {p : ℕ}

/-! ## At two -/

/-- The first label is odd at the vertical branch. The two right-hand
coefficients must equal their respective odd targets modulo eight. -/
def offsetTest (d : SignData) (h U V : ℤ) : Bool :=
  decide ((d.u + U*h)%8 = d.v%8 ∧ (d.u + V*h)%8 = d.w%8)

/-- A failure already modulo eight saves the larger affine masks. -/
def dyadicCheck (d : SignData) (U V : ℤ) : Bool :=
  (decide (¬ (2:ℤ) ∣ d.u) && (offsetTest d 0 U V || offsetTest d 4 U V)) ||
    (affineTest d 8 U V && affineTest d 128 U V)

private lemma reduce_affine {n : ℤ} (dv : m ∣ n) (ha : d.affine n U V) :
    d.affine m U V := by
  obtain ⟨k, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ := ha
  exact ⟨k, ⟨r, hr.of_dvd dv⟩, ⟨s, hs.of_dvd dv⟩, ⟨t, ht.of_dvd dv⟩⟩

private lemma odd_square_eight (nr : ¬ (2:ℤ) ∣ r) : r^2 ≡ 1 [ZMOD 8] := by
  have z : r%8 = 1 ∨ r%8 = 3 ∨ r%8 = 5 ∨ r%8 = 7 := by omega
  have e := (Int.mod_modEq r 8).symm.pow 2
  rcases z with z | z | z | z <;> rw [z] at e <;> exact e.trans (by decide)

private lemma odd_match_eight (nx : ¬ (2:ℤ) ∣ x) (sq : matchSq 8 c x) :
    x%8 = c%8 := by
  obtain ⟨r, hr⟩ := sq
  have nr : ¬ (2:ℤ) ∣ r := by
    intro dr
    have div : (2:ℤ) ∣ c*r^2 := dvd_mul_of_dvd_right (dvd_pow dr (by decide : 2 ≠ 0)) c
    exact nx (Int.modEq_zero_iff_dvd.mp ((hr.of_dvd (by decide : (2:ℤ) ∣ 8)).trans
      div.modEq_zero_int))
  simpa only [mul_one] using (hr.trans ((odd_square_eight nr).mul_left c)).eq

lemma offsetTest_sound (nu : ¬ (2:ℤ) ∣ d.u) (ev : (2:ℤ) ∣ h)
    (hv : d.vertical 8 h U V) : offsetTest d h U V = true := by
  have nx (W : ℤ) : ¬ (2:ℤ) ∣ d.u + W*h := by
    intro k
    apply nu
    simpa only [add_sub_cancel_right] using (dvd_sub k (dvd_mul_of_dvd_right ev W))
  unfold offsetTest
  exact decide_eq_true ⟨odd_match_eight (nx U) hv.1, odd_match_eight (nx V) hv.2⟩

theorem dyadicCheck_sound (ha : d.affine 128 U V ∨ (¬ (2:ℤ) ∣ d.u) ∧
    (d.vertical 8 0 U V ∨ d.vertical 8 4 U V)) : dyadicCheck d U V = true := by
  unfold dyadicCheck
  rcases ha with ha | ⟨nu, hv | hv⟩
  · have hs := reduce_affine (by decide : (8:ℤ) ∣ 128) ha
    simp [affine_sound (by decide : 0 < (8:ℕ)) hs,
      affine_sound (by decide : 0 < (128:ℕ)) ha]
  · simp [nu, offsetTest_sound nu (by decide : (2:ℤ) ∣ 0) hv]
  · simp [nu, offsetTest_sound nu (by decide : (2:ℤ) ∣ 4) hv]

/-! ## Unit squares in the vertical chart at a prime -/

/-- Test a nonzero position of the unscaled square mask. -/
def unitBit (p S : ℕ) (x : ℤ) : Bool :=
  let j := residueIndex p x
  decide (j ≠ 0) && S.testBit j

def verticalUnits (d : SignData) (p : ℕ) : Bool :=
  let S := scaledMask p 1
  unitBit p S d.u && unitBit p S d.v && unitBit p S d.w

/-- Use the prime-square affine mask only after checking the units. -/
def primeCheck (d : SignData) (p : ℕ) (U V : ℤ) : Bool :=
  verticalUnits d p || affinePrimeTest d p U V

private lemma unitBit_sound (hp : 0 < p) (nx : ¬ (p:ℤ) ∣ x)
    (sq : matchSq (p:ℤ) 1 x) : unitBit p (scaledMask p 1) x = true := by
  have nz : residueIndex p x ≠ 0 := by
    have he := Int.emod_nonneg x (by omega : (p:ℤ) ≠ 0)
    rw [Int.dvd_iff_emod_eq_zero] at nx
    unfold residueIndex
    omega
  change (decide (residueIndex p x ≠ 0) &&
    (scaledMask p 1).testBit (residueIndex p x)) = true
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true nz, scaled_sound hp sq⟩

private lemma neighbour_unit (na : ¬ m ∣ a) (ab : a ≡ b*r^2 [ZMOD m]) :
    ¬ m ∣ b := by
  intro dv
  exact na (Int.modEq_zero_iff_dvd.mp (ab.trans
    (dvd_mul_of_dvd_left dv (r^2)).modEq_zero_int))

/-- If a is a unit and both quotients are squares, the known square
product a*b*c supplies a root of a. Use i for the inverse of a. -/
private lemma first_square (inv : i*a ≡ 1 [ZMOD m])
    (ab : a ≡ b*r^2 [ZMOD m]) (ac : a ≡ c*t^2 [ZMOD m]) (prod : a*b*c = z^2) :
    matchSq m 1 a := by
  refine ⟨i*z*r*t, ?_⟩
  have s : a ≡ a*(i*a)^2 [ZMOD m] := by
    simpa only [one_pow, mul_one] using (inv.symm.pow 2).mul_left a
  apply s.trans
  rw [show a*(i*a)^2 = (a*i^2)*(a*a) by ring]
  apply ((ab.mul ac).mul_left (a*i^2)).trans
  rw [show a*i^2*(b*r^2*(c*t^2)) = a*b*c*(i*r*t)^2 by ring, prod]
  rw [show z^2*(i*r*t)^2 = 1*(i*z*r*t)^2 by ring]

private lemma neighbour_square (inv : i*a ≡ 1 [ZMOD m])
    (ab : a ≡ b*r^2 [ZMOD m]) (sq : matchSq m 1 a) : matchSq m 1 b := by
  obtain ⟨x,hx⟩ := sq
  refine ⟨b*i*r*x, ?_⟩
  have s : b ≡ b*(i*a)^2 [ZMOD m] := by
    simpa only [one_pow, mul_one] using (inv.symm.pow 2).mul_left b
  apply s.trans
  rw [show b*(i*a)^2 = (b*i^2)*(a*a) by ring]
  apply ((ab.mul hx).mul_left (b*i^2)).trans
  rw [show b*i^2*(b*r^2*(1*x^2)) = 1*(b*i*r*x)^2 by ring]

theorem verticalUnits_sound (pr : p.Prime) (nu : ¬ (p:ℤ) ∣ d.u)
    (hv : d.vertical ((p:ℤ)^2) 0 U V) : verticalUnits d p = true := by
  have hv0 : matchSq ((p:ℤ)^2) d.v d.u := by simpa only [mul_zero, add_zero] using hv.1
  have hw0 : matchSq ((p:ℤ)^2) d.w d.u := by simpa only [mul_zero, add_zero] using hv.2
  obtain ⟨r,hr⟩ := hv0
  obtain ⟨t,ht⟩ := hw0
  have div : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)
  have ab := hr.of_dvd div
  have ac := ht.of_dvd div
  obtain ⟨i,inv⟩ := inverse 1 pr nu
  rw [pow_one] at inv
  have prod : d.u*d.v*d.w = (d.s*d.a*d.b*d.c)^2 := by unfold u v w; ring
  have sq := first_square inv ab ac prod
  have h₀ := unitBit_sound pr.pos nu sq
  have h₁ := unitBit_sound pr.pos (neighbour_unit nu ab) (neighbour_square inv ab sq)
  have h₂ := unitBit_sound pr.pos (neighbour_unit nu ac) (neighbour_square inv ac sq)
  change (unitBit p (scaledMask p 1) d.u && unitBit p (scaledMask p 1) d.v &&
    unitBit p (scaledMask p 1) d.w) = true
  rw [h₀, h₁, h₂]
  rfl

theorem primeCheck_sound (pr : p.Prime)
    (ha : d.affine ((p:ℤ)^2) U V ∨ (¬ (p:ℤ) ∣ d.u) ∧ d.vertical ((p:ℤ)^2) 0 U V) :
    primeCheck d p U V = true := by
  unfold primeCheck
  rcases ha with ha | ⟨nu,hv⟩
  · simp [affinePrime_sound pr ha]
  · simp [verticalUnits_sound pr nu hv]

/-! ## Prime choice and test order -/

/-- Filter order is independent of arithmetic soundness. -/
def signFilter (U V : ℤ) (ps : List ℕ) (d : SignData) : Bool :=
  d.dyadicCheck U V && ps.all (fun p => d.primeCheck p U V)

/-- All odd primes at most 25. -/
def baseOdd : List ℕ := [3,5,7,11,13,17,19,23]

theorem baseOdd_prime (p : ℕ) (mem : p ∈ baseOdd) : p.Prime := by
  have h : baseOdd.all (fun n => decide n.Prime) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p mem)

/-- Every prime selected by this rule is certified. Exhaustiveness is not
required in the soundness theorem. The diameter-25 inputs have
U*V*(V-U) = b*c*d*(d-c)*(d-b)*(c-b). -/
def oddChoices (U V : ℤ) : List ℕ :=
  let n := (U*V*(V-U)).natAbs
  baseOdd.filter (fun p => decide (n%p = 0))

theorem oddChoices_prime (U V : ℤ) (p : ℕ) (mem : p ∈ oddChoices U V) : p.Prime := by
  unfold oddChoices at mem
  exact baseOdd_prime p (List.mem_filter.mp mem).1

/-- Reject a locally impossible signature before testing signed products
against the eight possible target pairs. -/
def filterFirst (U V B C : ℤ) (f : SignData → Bool) : Bool :=
  decide (0 < U ∧ U < V) &&
    everyEligible U V (fun d => !(f d) || hitsTarget (targets U V B C) d)

theorem filterFirst_eq (U V B C : ℤ) (f : SignData → Bool) :
    filterFirst U V B C f = signCheck U V B C f := by
  have swap : (fun d => !(f d) || hitsTarget (targets U V B C) d) =
      accepts (targets U V B C) f := by
    funext d
    unfold accepts
    exact Bool.or_comm _ _
  unfold filterFirst signCheck
  rw [swap]

/-- The numerical part mentions only the four integer parameters. The
adapter checks the primality premise before using the result. -/
def filteredSigns (U V B C : ℤ) (ps : List ℕ) : Bool :=
  filterFirst U V B C (signFilter U V ps)

theorem filteredSigns_eq (U V B C : ℤ) (ps : List ℕ) :
    filteredSigns U V B C ps = signCheck U V B C (signFilter U V ps) :=
  filterFirst_eq _ _ _ _ _

def shapePrimes (b c d : ℤ) : List ℕ :=
  oddChoices (b*(d-c)) (c*(d-b))

def shapeSignsWith (b c d : ℤ) (ps : List ℕ) : Bool :=
  filteredSigns (b*(d-c)) (c*(d-b)) (b*c) (b*d) ps

def shapeSigns (b c d : ℤ) : Bool :=
  shapeSignsWith b c d (shapePrimes b c d)

/-- A generator can put only numerals in its expensive proof. The cheap
side conditions tie those numerals to the shape and the exact prime list. -/
theorem shapeSigns_of_literals {b c d : ℤ} {ps : List ℕ}
    (params : (b*(d-c),c*(d-b),b*c,b*d) = (U,V,B,C))
    (primes : oddChoices U V = ps)
    (ok : filteredSigns U V B C ps = true) : shapeSigns b c d = true := by
  simp only [Prod.mk.injEq] at params
  obtain ⟨eu,ev,eb,ec⟩ := params
  unfold shapeSigns shapeSignsWith shapePrimes
  rw [eu, ev, eb, ec, primes]
  exact ok

/-- The same row type can be aggregated in small certificate batches. -/
def rowSigns (r : ℤ × ℤ × ℤ) : Bool := shapeSigns r.1 r.2.1 r.2.2

lemma signs_empty : ([] : List (ℤ × ℤ × ℤ)).all rowSigns = true := rfl

lemma signs_cons {rs : List (ℤ × ℤ × ℤ)} {b c d : ℤ}
    (head : shapeSigns b c d = true) (tail : rs.all rowSigns = true) :
    ((b,c,d)::rs).all rowSigns = true := by
  refine List.all_eq_true.mpr ?_
  intro r h
  rcases List.mem_cons.mp h with h | h
  · subst r
    exact head
  · exact List.all_eq_true.mp tail r h

lemma signs_append {rs ts : List (ℤ × ℤ × ℤ)} (left : rs.all rowSigns = true)
    (right : ts.all rowSigns = true) : (rs ++ ts).all rowSigns = true := by
  refine List.all_eq_true.mpr ?_
  intro r h
  exact (List.mem_append.mp h).elim (List.all_eq_true.mp left r) (List.all_eq_true.mp right r)

lemma signs_of_batch {rs : List (ℤ × ℤ × ℤ)} {b c d : ℤ}
    (pass : rs.all rowSigns = true) (mem : (b,c,d) ∈ rs) :
    shapeSigns b c d = true :=
  List.all_eq_true.mp pass _ mem

end RudinEC.SignData
