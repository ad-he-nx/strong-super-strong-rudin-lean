/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanPlateau
public import Rudin.SpanClose

@[expose] public section


/-!
The exact product of the first seventeen odd primes gives a useful
absolute cutoff once twenty-one hits are covered. The replacement
inequality is from Smith, Pivot.WindowPrimeList and its imports.
No enumeration of steps up to this product is needed.
-/
namespace Rudin.Span
open RudinABC Layers Finset
set_option exponentiation.threshold 1000

def oddFloor : ℕ := 58644190679703485491635
def oddSupport (d : ℕ) : Finset ℕ := d.primeFactors.erase 2

open RudinsConjecture RudinCompanion RudinShort in
theorem primorial_exact {r : ℕ} (pos : 0 < r) (ct : 18 ≤ r.primeFactors.card) :
    2*oddFloor ≤ r := by
  have prod : 2*oddFloor = ∏ p ∈ slab 0 64, p := by decide
  have lower := replacement (q:=r) (A:=0) (B:=64) (U:=r.primeFactors)
    (by decide) (Finset.Subset.refl _) (fun _ _ => Nat.zero_le _)
  rw [count64,all_weights pos] at lower
  have partialBound : Real.log ((∏ p ∈ slab 0 64, p : ℕ):ℝ) ≤ Real.log (r:ℝ) := by
    apply le_trans _ lower
    apply le_add_of_nonneg_left
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ct))
      (Real.log_nonneg (by norm_num))
  rw [←prod] at partialBound
  have fp : 0 < 2*oddFloor := by decide
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp partialBound

theorem support8 {q : ℕ} (pos : 0 < q) :
    (8*q).primeFactors = insert 2 (oddSupport q) := by
  rw [Nat.primeFactors_mul (by decide) pos.ne',show Nat.primeFactors 8 = {2} from (Nat.primeFactors_pow 2 (by decide : 3 ≠ 0)).trans Nat.prime_two.primeFactors]
  ext p
  simp [oddSupport]

theorem exact_threshold {q : ℕ} (h : Big (8*q)) :
    17 ≤ (oddSupport q).card ∧
    ∀ d : ℕ, d ∣ q → (∃ i : ℕ, d = 2^i) → d * oddFloor ≤ q := by
  have pos : 0 < q := by have := h.1; omega
  have count := h.2
  rw [support8 pos] at count
  have hc := Finset.card_insert_le 2 (oddSupport q)
  refine ⟨by omega,?_⟩
  rintro _ hd ⟨i,rfl⟩
  obtain ⟨r,er⟩ := hd
  have rp : 0 < r := by by_contra! h; rw [show r=0 by omega,mul_zero] at er; omega
  have eq : (8*q).primeFactors = (2*r).primeFactors := by
    rw [er,←mul_assoc,show 8*2^i=2^(3+i) by rw [pow_add]; rfl,
      Nat.primeFactors_mul (by positivity) rp.ne', Nat.primeFactors_pow _ (by omega),
      Nat.primeFactors_mul (by decide) rp.ne']
  have lower := primorial_exact (show 0 < 2*r by omega) (eq ▸ h.2)
  rw [er]
  exact Nat.mul_le_mul_left _ (by omega)

/- Comparison and equality for any numerical or support cutoff
which rules out 18 distinct primes after adjoining the prime two. -/
variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Initial.light (init : Initial 21) (hq : 0 < q)
    (light : ¬ Big (8*q.natAbs)) : Clear n (effectiveStep q a) := by
  intro Q A w hd r
  have lo : 21 ≤ n := le_of_not_gt (fun h => init _ r.many h r)
  have hc := (restrictions13 r).2.2.2.2 lo
  rw [hd] at hc
  exact light (big_mono hc (Nat.mul_dvd_mul_left _ (divides_effective q a)) (by omega))

theorem Initial.first_test (init : Initial 21) : FirstTest := by
  apply reduce_first Sieve.complete100k (by decide)
  intro n s b hl hu div floor high hb hb' co
  by_contra! bad
  obtain ⟨a,u,r⟩ := row_rival hl floor hb co bad
  exact init _ r.many (by omega) r

theorem Initial.window (init : Initial 21) (mid : SecondTest) :
    Strong ∧ SuperStrong ∧ AllScales :=
  from_arithmetic init.first_test mid

/-- Only one array of arithmetic data is required for this route. -/
def replayWindow (wide : Table) : Bool :=
  Search.middle (Wheel.compile middleRange (lookup wide))

theorem Initial.window_replay (init : Initial 21) (wide : Table)
    (ok : replayWindow wide = true) : Strong ∧ SuperStrong ∧ AllScales := by
  have E : SpanLaw := by
    intro n _ q a v r
    obtain ⟨i,s,b,w,_,_,hi,_,dv,t⟩ := canonical_step r
    have li : 21 ≤ i := le_of_not_gt (fun h => init i t.many h t)
    exact Search.middle_reject (Wheel.sound _ (lookup wide)) ok t li hi
      (dvd_trans (by decide : 8 ∣ 24) dv)
  exact ⟨strong_of_span E,super_of_span E,allScales_of_span E⟩

theorem Initial.flat (init : Initial 21) {j s b : ℕ} (f : Flat j s b) :
    21 ≤ j ∧ j < 219 ∧ 8*oddFloor ≤ s ∧ 17 ≤ (oddSupport s).card := by
  obtain ⟨c,u,r⟩ := row_rival f.lo f.floor f.positive f.primitive (by rw [f.equal];omega)
  have lo : 21 ≤ j := le_of_not_gt (fun h => init _ r.many h r)
  have hc := (restrictions13 r).2.2.2.2 lo
  rw [Int.natAbs_natCast] at hc
  obtain ⟨support,lower⟩ := exact_threshold hc
  exact ⟨lo,f.hi,lower 8 (dvd_trans (by decide : 8 ∣ 24) f.step) ⟨3,rfl⟩,support⟩

end Rudin.Span
