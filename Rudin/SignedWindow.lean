/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.OppositeCheck

@[expose] public section


namespace Rudin.Opposite
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A i j k l : ℕ}

theorem Scale.no_pair (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) (hi : i ≤ n) (hj : j ≤ n)
    (hd : (δ:ℤ)*Q ∣ (x i:ℤ)+x j) : False := by
  apply s.no_sum (S:=u i+u j) r hn (by have := s.le i hi; have := s.le j hj; omega)
  apply (Nat.mul_dvd_mul_iff_left s.base.dpos).mp
  have he : δ * (A+(u i+u j)) = x i + x j := by
    rw [s.off i hi,s.off j hj,mul_add,s.twice]
    ring
  rw [he]
  exact_mod_cast hd

theorem Scale.no_repeat (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) (hi : i ≤ n) (hj : j ≤ n)
    (hd : (δ:ℤ)*Q ∣ (x i:ℤ)-x j) : i = j := by
  have hul : u n < Q := by
    have hh := pos_strict.monotone (show n ≤ 7 by omega)
    rw [show pos 7 = 22 by decide] at hh
    have hQ := (s.bounds r).1
    have hv : v n < Q := by have := r.short; omega
    by_contra! hle
    nlinarith only [Nat.pow_le_pow_left hle 2,s.eq n le_rfl,
      Nat.mul_lt_mul_of_pos_left hv s.base.positive,Nat.zero_le (A*u n)]
  have he : (δ:ℤ)*Q ∣ (δ:ℤ)*((u i:ℤ)-u j) := by
    rw [s.off i hi,s.off j hj] at hd
    push_cast at hd
    simpa only [add_sub_add_left_eq_sub,mul_sub] using hd
  have hdiv := (mul_dvd_mul_iff_left (by exact_mod_cast s.base.dpos.ne' : (δ:ℤ) ≠ 0)).mp he
  have hu := s.le i hi
  have hw := s.le j hj
  rcases lt_trichotomy i j with hl|heq|hl
  · have := s.rise i j hl hj
    have hh := Int.le_of_dvd (by omega : 0 < (u j:ℤ)-u i) (by simpa using dvd_neg.mpr hdiv : (Q:ℤ) ∣ (u j:ℤ)-u i)
    omega
  · exact heq
  · have := s.rise j i hl hi
    have hh := Int.le_of_dvd (by omega : 0 < (u i:ℤ)-u j) hdiv
    omega

def sign (x : ℕ → ℕ) (i j : ℕ) : ℤ := if j = 0 then x i else -(x i:ℤ)

theorem Scale.uniq (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) (hi : i ≤ n) (hj : j ≤ n) (hk : k < 2) (hl : l < 2)
    (hd : (δ:ℤ)*Q ∣ sign x i k - sign x j l) : i = j ∧ k = l := by
  unfold sign at hd
  split_ifs at hd with h h'
  · exact ⟨s.no_repeat r hn hi hj hd,by omega⟩
  · rw [sub_neg_eq_add] at hd
    exact (s.no_pair r hn hi hj hd).elim
  · rw [neg_sub_left,dvd_neg] at hd
    exact (s.no_pair r hn hj hi hd).elim
  · rw [neg_sub_neg] at hd
    exact ⟨(s.no_repeat r hn hj hi hd).symm, by omega⟩

end Rudin.Opposite
