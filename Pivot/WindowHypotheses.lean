module

public import Pivot.WindowBenchmark

@[expose] public section

/-!
Explicit interfaces. The early solver checks all K-tuples rooted at
zero with final mark below t K. The default solver checks an anchored
21-tuple with each prefix bound. Neither mode asks for primitive offsets.
-/
set_option autoImplicit false
namespace RudinWindow
open RudinsConjecture

def BasePower : Prop :=
  ∀ (n : Fin 5 → ℕ) (q a : ℕ), 0 < q → 0 < a → Nat.Coprime q a → StrictMono n →
    (∀ i, IsSquare (q * n i + a)) → n 4 - n 0 ≤ 50 → q < 2 ^ 6000

def Base : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → N ≤ 51 → IsNontrivial q a → q ≠ 24 → q < 2^6000 →
    5 ≤ Q N q a → Q N q a ≤ 12 → N ≤ t (Q N q a) → Q N q a ≤ Q N 24 1

def Early (B : ℕ) : Prop :=
  ∀ K q a : ℕ, 13 ≤ K → K ≤ 21 → 2 ≤ q → q ≤ 2^B → 0 < a → q.Coprime a →
    (Odd q ∨ 8 ∣ q) → ∀ n : Fin K → ℕ, StrictMono n →
    (∀ i : Fin K, i.val = 0 → n i = 0) → (∀ i, n i < t K) →
    (∀ i, IsSquare (q*n i+a)) → False

def Default : Prop :=
  ∀ q a : ℕ, 4*10^23 ≤ q → q ≤ 2^3200 → 0 < a → q.Coprime a → (Odd q ∨ 8 ∣ q) →
    ∀ s : Fin 21 → ℕ, StrictMono s → s 0 = 0 → (∀ i, s i ≤ 90*i.val) →
    (∀ i, IsSquare (q*s i+a)) → False

def Lower : Prop :=
  ∀ N q a : ℕ, 0 < N → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    22 ≤ Q N q a → 8*(N-1) ≤ 3*(Q N q a)^2 → 4*10^23 ≤ q

def OddHits {K : ℕ} (q a : ℕ) (n : Fin K → ℕ) : Prop :=
  ∀ i, ∃ x : ℕ, 0 < x ∧ Odd x ∧ q*n i+a = x^2

def PS4 : Prop :=
  ∀ K q a : ℕ, 13 ≤ K → K ≤ 220 → 0 < q → 0 < a → q.Coprime a →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) → OddHits q a n →
    Real.log (q:ℝ) < 2195

def Late : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → q ≠ 24 → 8 ∣ q →
    220 ≤ Q N q a → Q N q a ≤ 1999 → N ≤ t (Q N q a) →
    IsSquare a → IsSquare (q*(N-1)+a) → Q N 24 1 < Q N q a → False

end RudinWindow
