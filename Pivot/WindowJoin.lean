module

public import Pivot.WindowTransfer
public import Pivot.WindowDeterminant

@[expose] public section

/-!
No height, small-window computation or determinant estimate is imported
as a theorem here. Each is an explicit input in the statement below.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinPivotTransfer

namespace RudinWindow

/-- The count conclusion used from M4. Only the needed 18 divisors
are requested, for arbitrary marks with the strict density bound. -/
def M4 : Prop :=
  ∀ K q a : ℕ, 22 ≤ K → K ≤ 219 → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) → OddHits q a n →
    18 ≤ q.primeFactors.card

/-- The numerical log bound from M5 on the adjusted step suffices.
The logarithm uses q/4 before casting, exact since 8 divides q. -/
def M5 : Prop :=
  ∀ K q a : ℕ, 220 ≤ K → K ≤ 1999 → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) → OddHits q a n →
    0.96*(K:ℝ)*Real.log (K:ℝ) < Real.log ((q/4 : ℕ):ℝ)

/-- This includes the rank and size estimates, beyond M6's column
identity. It only needs an anchored tuple and the numerical M5 input. -/
def PS5AfterM5 : Prop :=
  ∀ K q a : ℕ, 220 ≤ K → K ≤ 1999 → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) → OddHits q a n →
    (∀ i : Fin K, i.val = 0 → n i = 0) →
    0.96*(K:ℝ)*Real.log (K:ℝ) < Real.log ((q/4 : ℕ):ℝ) →
    ∃ S : Finset ℕ, S.card+15=K ∧ (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧
      ((K:ℝ)-1)/(K:ℝ) * U K S ≤ Real.log (q:ℝ)

/-- Recenter the actual sorted hits at the first one. The shift preserves
the step, root values, coprimality and strict width bound. -/
theorem anchored {K N q a : ℕ} (pos : 0 < K) (score : Q N q a = K) (ha : 0 < a)
    (cop : q.Coprime a) (eight : 8 ∣ q) (span : 8*(N-1) < 3*K^2) :
    ∃ b : ℕ, 0 < b ∧ q.Coprime b ∧ ∃ s : Fin K → ℕ, StrictMono s ∧
      (∀ i, 8*s i < 3*K^2) ∧ OddHits q b s ∧ (∀ i : Fin K, i.val = 0 → s i = 0) := by
  obtain ⟨n,mono,marks⟩ := positions score
  let z : Fin K := ⟨0,pos⟩
  let s (i : Fin K) := n i - n z
  have start (i : Fin K) : n z ≤ n i := mono.monotone (show z ≤ i from Nat.zero_le i.val)
  refine ⟨q*n z+a,ha.trans_le (Nat.le_add_left _ _),
    (Nat.coprime_mul_left_add_right _ _ _).mpr cop,s,?_,?_,?_,?_⟩
  · intro i j lt
    have pair := mono lt
    have ge := start i
    unfold s
    omega
  · intro i
    have := (marks i).1
    unfold s
    omega
  · apply odd_hits ((Nat.coprime_mul_left_add_right _ _ _).mpr cop) (dvd_trans (by decide : 2 ∣ 8) eight)
    intro i
    unfold s
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (start i)]
    exact (marks i).2
  · intro i zero
    have e : i=z := Fin.ext zero
    unfold s
    rw [e,Nat.sub_self]

theorem M4.lower (h : M4) : LowerShort := by
  intro N q a _ hq ha cop ne eight lo hi span
  obtain ⟨b,hb,cp,n,mono,width,hit,_⟩ :=
    anchored (q:=q) (a:=a) (N:=N) (lt_of_lt_of_le (by decide) lo) rfl ha cop eight span
  exact step_of_support hq eight (h _ q b lo hi hq hb cp ne eight n mono width hit)

theorem PS5AfterM5.apply (d : PS5AfterM5) (h : M5) : PS5 := by
  intro N q a K _ hq ha cop ne eight eqn lo hi len _ _
  have pos : 0 < K := by omega
  have span : 8*(N-1) < 3*K^2 := by
    rcases scaled pos with ⟨_,e⟩|⟨_,e⟩ <;> omega
  obtain ⟨b,hb,cp,n,mono,width,hit,start⟩ :=
    anchored pos eqn.symm ha cop eight span
  exact d K q b lo hi hq hb cp ne eight n mono width hit start
    (h K q b lo hi hq hb cp ne eight n mono width hit)

theorem late_of_ps (pivot : PS3) (det : PS5) : Late := by
  intro N q a hN good ne eight lo hi len first last strict
  have hq := good.1
  have ha := good.2.1
  have cop := good.2.2.1
  obtain ⟨S,size,ps,ineq⟩ := det N q a (Q N q a) hN hq ha cop ne eight rfl lo hi len first last
  obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
  have width : 8*N < 3*(Q N q a)^2 :=
    lt_of_not_ge fun ge => strict.not_ge (canonical_rank N _ ge)
  have thin (i : Fin (Q N q a)) : 8*n i < 3*(Q N q a)^2 := by
    have := (marks i).1
    omega
  have roots := odd_hits (n:=n) cop (dvd_trans (by decide : 2 ∣ 8) eight)
    (fun i => (marks i).2)
  exact conflict lo hi size ps ineq
    (pivot (Q N q a) q a (by omega) hi hq ha cop n mono thin roots)

end RudinWindow

namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_data_short_ps (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (lower : LowerShort) (pivot : PS3) (det : PS5) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_short height power base early profile lower
    pivot.sharp (late_of_ps pivot det) N hN

theorem rudins_conjecture_strong_of_data_middle (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (m4 : M4) (m5 : M5) (pivot : PS3) (det : PS5AfterM5) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_short_ps height power base early profile
    m4.lower pivot (det.apply m5) N hN

theorem rudins_conjecture_strong_of_data_ps (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (lower : Lower) (pivot : PS3) (det : PS5) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_windows height power base early profile lower
    pivot.sharp (late_of_ps pivot det) N hN

theorem rudins_conjecture_strong_of_data_support (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (support : Support) (pivot : PS3) (det : PS5) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_ps height power base early profile support.lower pivot det N hN

end RudinsConjecture
