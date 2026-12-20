module

public import Pivot.WindowJoin
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
D3 of the determinant note. Kravatskiy's sign-column congruence
specialized to a prime. Division by Taylor coefficients is avoided by
working from the boundary of an integer triangle.
-/
set_option autoImplicit false
noncomputable section
namespace RudinDet

theorem triangle {d : ℕ} {m z : ℤ} (cop : IsCoprime m z)
    (F : ℕ → ℕ → ℤ)
    (step : ∀ r t, z * F r t = F (r+1) t + F r (t+1))
    (edge : ∀ t, t < d → F (t+1) t = F t (t+1))
    (top : ∀ r, m ∣ F r d) : m ∣ F 0 0 := by
  have row (t : ℕ) (le : t ≤ d) : ∀ r, r ≤ t → m ∣ F r t := by
    refine Nat.decreasingInduction
      (motive := fun j _ => ∀ r, r ≤ j → m ∣ F r j)
      ?_ (fun r _ => top r) le
    intro j lt prev r hr
    have first : m ∣ F (j+1) j := by
      rw [edge j lt]
      exact prev j (Nat.le_succ j)
    refine Nat.decreasingInduction (motive := fun i _ => m ∣ F i j)
      ?_ first (hr.trans (Nat.le_succ j))
    intro i less ih
    apply cop.dvd_of_dvd_mul_left
    rw [step]
    exact dvd_add ih (prev i less.le)
  exact row 0 (Nat.zero_le d) 0 le_rfl

theorem lift_sign {ι : Type*} [Fintype ι] {d : ℕ}
    (a p q : ℤ) (c x n σ : ι → ℤ) (cop : IsCoprime p (2*a))
    (sign : ∀ i, σ i * σ i = 1)
    (localSign : ∀ i, p ∣ a - σ i * x i)
    (hit : ∀ i, x i ^ 2 = a^2 + q*n i)
    (vanish : ∀ j : ℕ, j < d → (∑ i, c i * (x i * n i ^ j)) = 0) :
    p^d ∣ ∑ i, c i * σ i := by
  let u (i : ι) := a + σ i * x i
  let v (i : ι) := a - σ i * x i
  let F (r t : ℕ) : ℤ := ∑ i, c i * (σ i * (u i ^ r * v i ^ t))
  have prod (i : ι) : u i * v i = (-q) * n i := by
    unfold u v
    calc
      _ = a^2 - (σ i*σ i) * x i ^ 2 := by ring
      _ = _ := by rw [sign,hit]; ring
  have step (r t : ℕ) : 2*a * F r t = F (r+1) t + F r (t+1) := by
    unfold F
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ,pow_succ]
    unfold u v
    ring
  have diag (t : ℕ) (lt : t < d) : F (t+1) t = F t (t+1) := by
    apply sub_eq_zero.mp
    calc
      _ = (2*(-q)^t) * ∑ i, c i * (x i * n i ^ t) := by
        unfold F
        rw [← Finset.sum_sub_distrib,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          _ = c i * σ i * (u i - v i) * (u i*v i)^t := by
            rw [mul_pow,pow_succ,pow_succ]
            ring
          _ = c i * (2*x i) * ((-q)*n i)^t := by
            rw [prod]
            have eq : σ i * (u i - v i) = 2*x i := by
              unfold u v
              calc
                _ = 2*(σ i*σ i)*x i := by ring
                _ = _ := by rw [sign]; ring
            rw [mul_assoc (c i) (σ i),eq]
          _ = _ := by rw [mul_pow]; ring
      _ = 0 := by rw [vanish t lt,mul_zero]
  have top (r : ℕ) : p^d ∣ F r d := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (localSign i) d) _) _) _
  have done := triangle (d := d) (m := p^d) cop.pow_left F step diag top
  simpa only [F,pow_zero,mul_one] using done

end RudinDet
