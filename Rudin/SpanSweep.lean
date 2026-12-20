/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanResult
public import Rudin.SpanSieve

@[expose] public section


/-! The global reduction for a list of modular checks. -/
namespace Rudin.Span
open RudinABC Layers
namespace Sieve

def Covered (l : List ℕ) := ∀ q ∈ l, ∃ ms, check q ms = true
theorem append {l r : List ℕ} (a : Covered l) (b : Covered r) : Covered (l++r) :=
  fun q h => (List.mem_append.mp h).elim (a q) (b q)

def Complete (U : ℕ) := ∀ q : ℕ, 24 ∣ q → 20001 ≤ q → q ≤ U → 5 ≤ columns q →
    ∃ ms, check q ms = true

variable {U n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}
theorem higher (hc : Complete U) (cap : U ≤ 5*10^22-1) (r : Rival n q a v) :
    U < q.natAbs := by
  by_contra! h
  obtain ⟨lo,_,first,_,big⟩ := restrictions13 r
  have high : n ≤ 20 := by
    by_contra! hl
    have := (big hl).1
    omega
  obtain ⟨ms,pass⟩ := hc _ (first high) r.over_twenty h r.five_columns
  obtain ⟨k,b,w,hk,hf,_,hb,hb',r'⟩ := r.first_window
  have hu : 13 ≤ k := le_of_not_gt fun h => initial13 k r'.many h r'
  have he : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have hc' : Rival k q.natAbs ((b:ℤ)^2) w := he.symm ▸ r'
  have hf' : FirstAt q.natAbs k := he.symm ▸ hf
  exact reject hc' hf' hb hb' hu (by omega) (dvd_trans (by decide : 2 ∣ 24) (first high)) pass

theorem clear (hc : Complete U) (cap : U ≤ 5*10^22-1) (hs : q.natAbs ≤ U) :
    Clear n (effectiveStep q a) := by
  intro Q A w hd r
  have step := higher hc cap r
  rw [hd,effectiveStep] at step
  exact step.not_ge ((Nat.div_le_self _ _).trans hs)

end Sieve

set_option exponentiation.threshold 1000 in
def Above (U : ℕ) : Prop :=
  ∀ (n s b : ℕ), 13 ≤ n → n ≤ 20 → 24 ∣ s → U < s → s ≤ 10^660 →
    0 < b → b < s → s.Coprime (b^2) → Test.hits n s b ≤ n

theorem reduce_first {U : ℕ} (hc : Sieve.Complete U) (cap : U ≤ 5*10^22-1)
    (test : Above U) : FirstTest := by
  intro n s b hl hu div hs high hb hb' co
  by_cases h : U < s
  · exact test n s b hl hu div h high hb hb' co
  rw [Test.hits_eq]
  by_contra! bad
  have hh : Clear n (effectiveStep (s:ℤ) ((b:ℤ)^2)) :=
    Sieve.clear hc cap (by rwa [Int.natAbs_natCast,←not_lt])
  obtain ⟨k,hk,h₁,h₂⟩ := (local_rigidity hh (by omega) le_rfl (by omega) bad).2
  have cop : Int.gcd ((b:ℤ)^2) (s:ℤ) = 1 := by
    simpa [Int.gcd_def] using co.symm.gcd_eq_one
  have sq : Squarefree (Int.gcd ((b:ℤ)^2) (s:ℤ)) := by rw [cop]; exact squarefree_one
  have eq := ((unscale sq).mp ⟨k,hk,h₁,h₂⟩).1
  omega

end Rudin.Span
