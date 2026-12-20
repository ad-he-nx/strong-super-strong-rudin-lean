/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Classes
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! A rational halving formula written with integral numerators. The
height estimate here only involves the original denominator B. -/
namespace Rudin.Descent

set_option maxHeartbeats 1000000 in
theorem half {A B U V k : ℕ} (ha : 0 < A) (hb : 0 < B) (hk : k = 3 ∨ k = 5)
    (hu : A^2+B^2 = U^2) (hv : A^2+k^2*B^2 = V^2) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ M.Coprime N ∧
      IsSquare (M*N*(M+N)*(M+k^2*N)) ∧ N < B ∧ k*N < M ∧ M < k*B^2 := by
  have hau : A < U := by nlinarith
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hau.le
  have hd : 0 < D := by omega
  have hdb : D < B := by rw [hD] at hu; nlinarith
  have hvb : k*B < V := by nlinarith
  have hva : V < A+k*B := by
    have := mul_pos ha (mul_pos (by omega : 0 < k) hb)
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    linarith
  have hA : 2*A+1 ≤ B^2 := by nlinarith
  have hup : A+V < k*B^2 := by
    have := Nat.mul_le_mul_right B (by omega : 2 ≤ B)
    rcases hk with rfl|rfl <;> nlinarith
  have hlo : k*D < A+V := by
    have := Nat.mul_le_mul_left k hdb.le
    omega
  obtain ⟨g,M,N,hg,hc,hm,hn⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (A+V) hd)
  have hm' : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega
  have hn' : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hn; omega
  refine ⟨M,N,hm',hn',hc,?_,?_,?_,?_⟩
  · let c := g*(A+U)
    have h₁ : M*c = (A+V)*(A+U) := by unfold c; rw [← mul_assoc,← hm]
    have h₂ : N*c = B^2 := by
      unfold c
      rw [← mul_assoc,← hn]
      rw [hD] at hu ⊢
      linarith
    have h₃ : (M+N)*c = (A+U)*(U+V) := by rw [add_mul,h₁,h₂]; linarith
    have h₄ : (M+k^2*N)*c = (A+V)*(U+V) := by
      rw [add_mul,h₁,mul_assoc,h₂]; linarith
    apply cancel_sq (by unfold c; positivity : 0 < c^2)
    rw [show (c^2)^2*(M*N*(M+N)*(M+k^2*N)) =
      (M*c)*(N*c)*((M+N)*c)*((M+k^2*N)*c) by ring,h₁,h₂,h₃,h₄]
    exact ⟨(A+V)*(A+U)*(U+V)*B,by ring⟩
  · exact lt_of_le_of_lt (by rw [hn]; exact Nat.le_mul_of_pos_right _ hg) hdb
  · rw [hn,hm,← mul_assoc] at hlo
    exact Nat.lt_of_mul_lt_mul_right hlo
  · exact lt_of_le_of_lt (by rw [hm]; exact Nat.le_mul_of_pos_right _ hg) hup

end Rudin.Descent
