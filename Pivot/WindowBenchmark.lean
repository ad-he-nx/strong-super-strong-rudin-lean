/- Portions adapted from @vincentkoc's Rudin Lean development.
Copyright (c) 2026 vincentkoc. See licenses/MIT-vincentkoc.txt.
Adapted for the present proof and the Lean 4.35 module system. -/
module

public import Pivot.CompanionBox

@[expose] public section

/-!
Exact threshold for the Kth canonical hit. The root parametrization,
inverse and the two finite injections adapt @vincentkoc's
RudinCanonicalWindows. The parity formula is Kravatskiy's t_K.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture RudinsConjecture.ResidueBounds

def entry (j : ℕ) := canonicalRoot j ^ 2 / 24
def t (k : ℕ) := entry (k-1)

theorem value (j : ℕ) : 24*entry j+1=canonicalRoot j ^ 2 := by
  have rem : canonicalRoot j^2%24=1 := canonical_residue j
  have eqn := Nat.mod_add_div (canonicalRoot j^2) 24
  rw [rem] at eqn
  exact (Nat.add_comm _ _).trans eqn

theorem ordered : StrictMono entry := by
  intro i j lt
  have roots : canonicalRoot i < canonicalRoot j := by unfold canonicalRoot; omega
  have a := Nat.pow_lt_pow_left roots (by decide : 2 ≠ 0)
  rw [← value,← value] at a
  omega

theorem inverse {i : ℕ} (sqn : IsSquare (24*i+1)) :
    entry ((24*i+1).sqrt/3) = i := by
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ sqn
  have r := canonical_inverse (by decide : Nat.Coprime 1 24) hx
  have h := value (x/3)
  rw [r,← hx] at h
  rw [hx,Nat.sqrt_eq']
  omega

theorem benchmark_iff {N k : ℕ} (hk : 0 < k) :
    k ≤ Q N 24 1 ↔ t k < N := by
  let H := {i : ℕ | i < N ∧ IsSquare (24*i+1)}
  constructor
  · intro le
    by_contra! short
    let idx (i : ℕ) := (24*i+1).sqrt/3
    have into (i : ℕ) (hi : i ∈ H) : idx i ∈ (Finset.range (k-1) : Set ℕ) := by
      apply Finset.mem_range.mpr
      apply lt_of_not_ge
      intro ge
      have bound : t k ≤ i := (ordered.monotone ge).trans_eq (inverse hi.2)
      exact hi.1.not_ge (short.trans bound)
    have inj : Set.InjOn idx H := by
      intro i hi j hj e
      exact (inverse hi.2).symm.trans ((congrArg entry e).trans (inverse hj.2))
    have pay := Set.ncard_le_ncard_of_injOn idx into inj (Finset.range (k-1)).finite_toSet
    rw [Set.ncard_coe_finset,Finset.card_range] at pay
    exact (Nat.sub_lt hk (by decide : 0 < 1)).not_ge (le.trans pay)
  · intro bound
    have into (j : ℕ) (hj : j ∈ (Finset.range k : Set ℕ)) : entry j ∈ H := by
      have lt := Finset.mem_range.mp hj
      have le : j ≤ k-1 := by omega
      exact ⟨(ordered.monotone le).trans_lt bound, canonicalRoot j,
        by simpa only [←sq] using value j⟩
    have h := Set.ncard_le_ncard_of_injOn entry into ordered.injective.injOn
      ((Set.finite_lt_nat N).subset fun _ h => h.1)
    rw [Set.ncard_coe_finset, Finset.card_range] at h
    exact h

theorem scaled {k : ℕ} (hk : 0 < k) :
    (k%2 = 0 ∧ 8*t k + 2*k = 3*k^2) ∨
    (k%2 = 1 ∧ 8*t k + 4*k = 3*k^2 + 1) := by
  have e : 24*t k + 1 = canonicalRoot (k-1)^2 := value _
  by_cases even : k%2=0
  · left
    refine ⟨even,?_⟩
    have root : canonicalRoot (k-1) + 1 = 3*k := by unfold canonicalRoot; omega
    have sqn := congrArg (fun n : ℕ => n^2) root
    nlinarith only [sqn,e,root]
  · right
    refine ⟨by omega,?_⟩
    have root : canonicalRoot (k-1) + 2 = 3*k := by unfold canonicalRoot; omega
    have sqn := congrArg (fun n : ℕ => n^2) root
    nlinarith only [sqn,e,root]

theorem t_eq {k : ℕ} (hk : 0 < k) :
    t k = if k%2=0 then (3*k^2-2*k)/8 else (3*k^2+1-4*k)/8 := by
  rcases scaled hk with ⟨e,h⟩|⟨e,h⟩ <;> split <;> omega

theorem benchmark_width {M z : ℕ} (hz : z ≤ Q M 24 1) :
    3*(z-1)^2 ≤ 8*(M-1) := by
  by_cases zero : z=0
  · simp [zero]
  have lt := (benchmark_iff (Nat.pos_of_ne_zero zero)).mp hz
  have root : 3*(z-1)+1 ≤ canonicalRoot (z-1) := by unfold canonicalRoot; omega
  have sqn := Nat.pow_le_pow_left root 2
  have e : 24*t z + 1 = canonicalRoot (z-1)^2 := value _
  have le : t z ≤ M-1 := by omega
  nlinarith only [sqn,e,le,Nat.zero_le (z-1)]

theorem length {N K : ℕ} (strict : Q N 24 1 < K) : N ≤ t K :=
  le_of_not_gt fun lt => strict.not_ge ((benchmark_iff (by omega : 0 < K)).mpr lt)

theorem twelve {K : ℕ} (few : K ≤ 12) : t K ≤ 51 :=
  (ordered.monotone (Nat.sub_le_sub_right few 1)).trans (by decide)

theorem stride {K : ℕ} (lo : 22 ≤ K) (hi : K ≤ 219) : t K ≤ 90*(K-20) := by
  by_cases edge : K=219
  · subst K
    decide
  have up : 8*t K + 2*K ≤ 3*K^2 := by
    rcases scaled (show 0 < K by omega) with h|h <;> omega
  have poly : 3*K^2 + 14400 ≤ 722*K := by
    have left : (22:ℤ) ≤ K := by exact_mod_cast lo
    have right : (K:ℤ) ≤ 218 := by exact_mod_cast (show K ≤ 218 by omega)
    have bound : 3*(K:ℤ)^2 + 14400 ≤ 722*K := by
      nlinarith only [left,mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]
    exact_mod_cast bound
  omega

end RudinWindow
