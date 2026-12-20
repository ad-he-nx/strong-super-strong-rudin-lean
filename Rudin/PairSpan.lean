/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Partners

@[expose] public section


/-! If two roots represent opposite residues, their scaled separation
is at most the length of the interval of hits. When the scaled modulus
is larger than four times that length, all such pairs have the same sum. -/
namespace Rudin.Opposite
open Finset
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A i j k l S : ℕ}

def sep (S t : ℕ) := (S-2*t)+(2*t-S)

theorem Scale.div_sum (s : Scale n q a v δ Q A x u) (hi : i ≤ n) (hj : j ≤ n)
    (hd : (δ:ℤ)*Q ∣ (x i:ℤ)+x j) : Q ∣ A+(u i+u j) := by
  apply (Nat.mul_dvd_mul_iff_left s.base.dpos).mp
  have he : δ * (A+(u i+u j)) = x i + x j := by
    rw [s.off i hi,s.off j hj,mul_add,s.twice]
    ring
  rw [he]
  exact_mod_cast hd

theorem Scale.fixed_sum (s : Scale n q a v δ Q A x u)
    (hq : 4*v n < Q) (hS : S ≤ 2*u n) (hs : Q ∣ A+S)
    (hi : i ∈ paired n δ Q x) : ∃ j ≤ n, S = u i+u j := by
  obtain ⟨hi,j,hj,hd⟩ := mem_paired.mp hi
  have h := s.div_sum hi hj hd
  have hr : 2*u n < Q := by
    by_contra! hle
    have hh := Nat.mul_lt_mul_of_pos_left hq s.base.positive
    nlinarith only [hh,s.eq n le_rfl,Nat.pow_le_pow_left hle 2,Nat.zero_le (A*u n)]
  have he : S ≡ u i+u j [MOD Q] :=
    Nat.ModEq.add_left_cancel (a:=A) Nat.ModEq.rfl
      ((Nat.modEq_zero_iff_dvd.mpr hs).trans (Nat.modEq_zero_iff_dvd.mpr h).symm)
  have := s.le i hi
  have := s.le j hj
  exact ⟨j,hj,he.eq_of_lt_of_lt (by omega) (by omega)⟩

theorem Scale.pair_length (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (_hi : i ≤ n) (hj : j ≤ n) (h : Q ∣ A+(u i+u j)) : u j ≤ u i+v n := by
  by_cases hu : u j ≤ u i
  · omega
  have hl := Nat.le_of_dvd (by have := s.lead; omega : 0 < A+(u i+u j)) h
  have hv := Nat.mul_le_mul_left Q (r.le hj le_rfl)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hu)
  have ht := Nat.mul_le_mul_right d hl
  have he := s.eq j hj
  rw [hd] at he ht
  have : d ≤ v n := by
    apply Nat.le_of_mul_le_mul_left _ s.base.positive
    nlinarith only [ht,he,hv,Nat.zero_le (A*u i),Nat.zero_le (u i^2)]
  omega

theorem Scale.sep_props (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hq : 4*v n < Q) (hS : S ≤ 2*u n) (hs : Q ∣ A+S)
    (hi : i ∈ paired n δ Q x) :
    sep S (u i) ≤ v n ∧ sep S (u i)^2 ≡ S^2 [MOD 4*Q] := by
  obtain ⟨j,hj,h⟩ := s.fixed_sum hq hS hs hi
  have hi' := (mem_paired.mp hi).1
  subst S
  have hv := s.pair_length r hi' hj hs
  have hw := s.pair_length r hj hi' (by rwa [add_comm (u j)])
  refine ⟨by unfold sep; omega,?_⟩
  have hd : Q ∣ u i * u j := by
    have he := dvd_mul_of_dvd_right hs (u i)
    rw [show u i*(A+(u i+u j)) = ((u i)^2 + A*u i) + u i*u j by ring,s.eq i hi'] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_right Q (v i))).mpr he
  have he : (u i+u j)^2 = sep (u i+u j) (u i)^2 + 4*(u i*u j) := by
    rcases le_total (u i) (u j) with hh|hh
    · have h₀ : u j = u i + sep (u i+u j) (u i) := by unfold sep; omega
      nlinarith only [congrArg (fun z => z^2) h₀,
        congrArg (fun z => u i*z) h₀]
    · have h₀ : u i = u j + sep (u i+u j) (u i) := by unfold sep; omega
      nlinarith only [congrArg (fun z => z^2) h₀,
        congrArg (fun z => u j*z) h₀]
  rw [he]
  have hh := Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left 4 hd)
  simpa using hh.symm.add_left (sep (u i+u j) (u i)^2)

end Rudin.Opposite
