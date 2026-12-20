/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Shape

@[expose] public section


/-! Simultaneous choice of the center at 2 and 3. We take orders of
the square values themselves, which already include the factor of two. -/
namespace Rudin.Distances

theorem avoid_two (f g : Fin 3 → ℕ) :
    ∃ i, (∃ j, i ≠ j ∧ f i ≤ f j) ∧ (∃ j, i ≠ j ∧ g i ≤ g j) := by
  by_contra! h
  have bad (i : Fin 3) : (∀ j, i ≠ j → f j < f i) ∨ (∀ j, i ≠ j → g j < g i) := by
    by_cases h₁ : ∃ j, i ≠ j ∧ f i ≤ f j
    · exact Or.inr (h i h₁)
    · push Not at h₁
      exact Or.inl h₁
  have neq (p : Fin 3 → ℕ) (i j : Fin 3) (hne : i ≠ j)
      (hi : ∀ k, i ≠ k → p k < p i) (hj : ∀ k, j ≠ k → p k < p j) : False :=
    (hi j hne).not_ge (hj i hne.symm).le
  rcases bad 0 with h₀|h₀
  · rcases bad 1 with h₁|h₁
    · exact neq f 0 1 (by decide) h₀ h₁
    · rcases bad 2 with h₂|h₂
      · exact neq f 0 2 (by decide) h₀ h₂
      · exact neq g 1 2 (by decide) h₁ h₂
  · rcases bad 1 with h₁|h₁
    · rcases bad 2 with h₂|h₂
      · exact neq f 1 2 (by decide) h₁ h₂
      · exact neq g 0 2 (by decide) h₀ h₂
    · exact neq g 0 1 (by decide) h₀ h₁

namespace Shape
variable (s : Shape)

def location : Fin 3 → ℕ := ![s.a,s.a+s.b,s.a+s.b+s.c]

theorem interior (i : Fin 3) : 0 < s.location i ∧ s.location i < s.span := by
  have := s.ha
  have := s.hd
  fin_cases i <;> simp [location,span] <;> omega

theorem incident {i j : Fin 3} (hne : i ≠ j) :
    ∃ d : ℕ, d ∣ s.U i ∧
      (s.location i = s.location j + d ∨ s.location j = s.location i + d) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
  · refine ⟨s.b,?_,Or.inr rfl⟩
    simp [U,dvd_mul_of_dvd_left]
  · refine ⟨s.b+s.c,?_,Or.inr ?_⟩
    · simp [U,dvd_mul_of_dvd_left]
    · simp [location,add_assoc]
  · refine ⟨s.b,?_,Or.inl rfl⟩
    simp [U,dvd_mul_of_dvd_left]
  · refine ⟨s.c,?_,Or.inr rfl⟩
    simp [U,dvd_mul_of_dvd_left]
  · refine ⟨s.b+s.c,?_,Or.inl ?_⟩
    · simp [U,dvd_mul_of_dvd_left]
    · simp [location,add_assoc]
  · refine ⟨s.c,?_,Or.inl rfl⟩
    simp [U,dvd_mul_of_dvd_left]

def value (q A : ℕ) (i : Fin 3) := A+q*s.location i

theorem val_pos (q : ℕ) {A : ℕ} (hA : 0 < A) (i : Fin 3) : 0 < s.value q A i :=
  Nat.add_pos_left hA _

theorem val_cop {q A : ℕ} (hc : A.Coprime q) (i : Fin 3) : (s.value q A i).Coprime q :=
  (Nat.coprime_add_mul_left_left _ _ _).mpr hc

theorem order_le {q A p : ℕ} (hA : 0 < A) (hc : A.Coprime q) (hp : Nat.Prime p)
    {i j : Fin 3} (hne : i ≠ j)
    (h : (s.value q A i).factorization p ≤ (s.value q A j).factorization p) :
    (s.value q A i).factorization p ≤ (s.U i).factorization p := by
  let m := p^(s.value q A i).factorization p
  have hm : m ∣ s.value q A i := Nat.ordProj_dvd _ _
  have hn : m ∣ s.value q A j := (hp.pow_dvd_iff_le_factorization (s.val_pos q hA j).ne').mpr h
  obtain ⟨d,hd,he⟩ := s.incident hne
  have hd' : m ∣ q*d := by
    unfold value at hm hn
    rcases he with he|he
    · rw [he,mul_add,←add_assoc] at hm
      exact (Nat.dvd_add_iff_right hn).mpr hm
    · rw [he,mul_add,←add_assoc] at hn
      exact (Nat.dvd_add_iff_right hm).mpr hn
  have hc' := Nat.Coprime.of_dvd_left hm (s.val_cop hc i)
  exact (hp.pow_dvd_iff_le_factorization (s.pos_UV i).1.ne').mp
    ((hc'.dvd_of_dvd_mul_left hd').trans hd)

def Balanced (q A : ℕ) (i : Fin 3) : Prop :=
  (s.value q A i).factorization 2 ≤ (s.U i).factorization 2 ∧
  (s.value q A i).factorization 3 ≤ (s.U i).factorization 3

theorem balanced {q A : ℕ} (hA : 0 < A) (hc : A.Coprime q) :
    ∃ i : Fin 3, s.Balanced q A i := by
  obtain ⟨i,⟨j,hj,h₂⟩,⟨k,hk,h₃⟩⟩ :=
    avoid_two (fun i => (s.value q A i).factorization 2)
      (fun i => (s.value q A i).factorization 3)
  exact ⟨i,s.order_le hA hc Nat.prime_two hj h₂,s.order_le hA hc Nat.prime_three hk h₃⟩

end Shape
end Rudin.Distances
