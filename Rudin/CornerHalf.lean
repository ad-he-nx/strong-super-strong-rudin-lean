/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerSieve
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Two choices of sign in the rational halving formula. For i=1 we
bound the numerator directly. For i>1 we use the smaller abscissa.
If the denominator stays unchanged the numerator strictly decreases. -/
namespace Rudin.Corners
open Descent

set_option maxHeartbeats 1000000 in
theorem upper {A B U V j : ℕ} (ha : 0 < A) (hb : 41 ≤ B) (_hj : 0 < j) (hj' : j ≤ 9)
    (hu : A^2+B^2 = U^2) (hv : A^2+j^2*B^2 = V^2) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ M.Coprime N ∧
      IsSquare (M*N*(M+N)*(M+j^2*N)) ∧ N < B ∧ j*N < M ∧ M < (B+1)^2 := by
  have hau : A < U := by nlinarith
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hau.le
  have hd : 0 < D := by omega
  have hdb : D < B := by rw [hD] at hu; nlinarith
  have hvb : j*B < V := by
    by_contra! h
    linarith only [hv,Nat.pow_le_pow_left h 2,show 0 < A^2 by positivity]
  have hA : 2*A+1 ≤ B^2 := by nlinarith
  have hup : A+V < (B+1)^2 := by
    have ha₂ := Nat.pow_le_pow_left (by omega : 2*A ≤ B^2) 2
    have hj₂ : j^2 ≤ 81 := by nlinarith
    have hv₂ : 2*V < B^2+2*81 := by
      by_contra! h
      linarith only [hv,ha₂,Nat.mul_le_mul_right (B^2) hj₂,Nat.pow_le_pow_left h 2]
    linarith
  have hlo : j*D < A+V := by
    have := Nat.mul_le_mul_left j hdb.le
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
    have h₄ : (M+j^2*N)*c = (A+V)*(U+V) := by
      rw [add_mul,h₁,mul_assoc,h₂]; linarith
    apply cancel_sq (by unfold c; positivity : 0 < c^2)
    rw [show (c^2)^2*(M*N*(M+N)*(M+j^2*N)) =
      (M*c)*(N*c)*((M+N)*c)*((M+j^2*N)*c) by ring,h₁,h₂,h₃,h₄]
    exact ⟨(A+V)*(A+U)*(U+V)*B,by ring⟩
  · exact lt_of_le_of_lt (by rw [hn]; exact Nat.le_mul_of_pos_right _ hg) hdb
  · rw [hn,hm,← mul_assoc] at hlo
    exact Nat.lt_of_mul_lt_mul_right hlo
  · exact lt_of_le_of_lt (by rw [hm]; exact Nat.le_mul_of_pos_right _ hg) hup

set_option maxHeartbeats 1200000 in
theorem lower {A B U V i j : ℕ} (ha : 0 < A) (hb : 41 ≤ B) (hp : (i,j) ∈ pairs)
    (hu : A^2+i^2*B^2 = U^2) (hv : A^2+j^2*B^2 = V^2) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ M.Coprime N ∧
      IsSquare (M*N*(M+i^2*N)*(M+j^2*N)) ∧ N ≤ B^2 ∧ M < i*j*N ∧
      (N = B^2 → M < A^2) := by
  obtain ⟨hi,hi',hij,hj'⟩ := side_bounds hp
  have hj : 0 < j := by omega
  have hb' : 0 < B := by omega
  have hau : A < U := by nlinarith [show 0 < i^2*B^2 by positivity]
  have hav : A < V := by nlinarith [show 0 < j^2*B^2 by positivity]
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hau.le
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le hav.le
  have hd : 0 < D := by omega
  have he : 0 < E := by omega
  have hdb : D < i*B := by
    by_contra! h
    rw [hD] at hu
    linarith only [hu,Nat.mul_pos hd ha,Nat.pow_le_pow_left h 2]
  have heb : E < j*B := by
    by_contra! h
    rw [hE] at hv
    linarith only [hv,Nat.mul_pos he ha,Nat.pow_le_pow_left h 2]
  obtain ⟨g,M,N,hg,hc,hm,hn⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (B^2) (mul_pos hd he))
  have hm' : 0 < M := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hm; exact (mul_pos hd he).ne hm.symm
  have hn' : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hn; exact (pow_pos hb' 2).ne hn.symm
  have bound : M < i*j*N := by
    have hh := Nat.mul_lt_mul_of_lt_of_lt hdb heb
    rw [hm,show i*B*(j*B) = i*j*B^2 by ring,hn,←mul_assoc] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have h₀ : D*(U+A) = i^2*B^2 := by rw [hD] at hu ⊢; linarith
  have h₁ : E*(V+A) = j^2*B^2 := by rw [hE] at hv ⊢; linarith
  refine ⟨M,N,hm',hn',hc,?_,by rw [hn]; exact Nat.le_mul_of_pos_right _ hg,bound,?_⟩
  · have h₂ : (M+i^2*N)*g = D*(U+V) := by
      rw [add_mul,←hm,mul_assoc,←hn,←h₀,hE]; ring
    have h₃ : (M+j^2*N)*g = E*(U+V) := by
      rw [add_mul,←hm,mul_assoc,←hn,←h₁,hD]; ring
    apply cancel_sq (by positivity : 0 < g^2)
    rw [show (g^2)^2*(M*N*(M+i^2*N)*(M+j^2*N)) =
      (M*g)*(N*g)*((M+i^2*N)*g)*((M+j^2*N)*g) by ring,←hm,←hn,h₂,h₃]
    exact ⟨D*E*B*(U+V),by ring⟩
  · intro hn₂
    have hg₁ : g = 1 := Nat.eq_of_mul_eq_mul_left hn' (by rw [←hn,mul_one,hn₂])
    rw [hg₁,mul_one] at hm
    have hdiv : N ∣ U+A := by
      apply (Nat.Coprime.of_dvd_right (show D ∣ M from ⟨E,hm.symm⟩) hc.symm).dvd_of_dvd_mul_left
      rw [h₀,←hn₂]
      exact dvd_mul_left _ _
    have hl := Nat.le_of_dvd (show 0 < U+A by positivity) hdiv
    have hd' := Nat.mul_le_mul_right B hi'
    have hB : 6*B ≤ A := by
      rw [hn₂] at hl
      nlinarith only [hl,hD,hdb,hd',hb]
    have hbound : i*j ≤ 27 := Nat.mul_le_mul hi' hj'
    rw [hn₂] at bound
    linarith only [bound,Nat.mul_le_mul_right (B^2) hbound,Nat.pow_le_pow_left hB 2,
      show 0 < B^2 by positivity]

end Rudin.Corners
