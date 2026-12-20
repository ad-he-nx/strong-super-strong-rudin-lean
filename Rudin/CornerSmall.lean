/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerSieve

@[expose] public section


namespace Rudin.Corners

/-- Factor the difference U²−A² to test bounded denominators. -/
private def noSmall (i j B D : ℕ) : Bool :=
  if 0 < D ∧ D ∣ i^2*B^2 then
    let A := (i^2*B^2/D - D)/2
    let t := A^2+j^2*B^2
    decide (A = 0 ∨ (A+D)^2 ≠ A^2+i^2*B^2 ∨ t.sqrt^2 ≠ t)
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem small_table : (pairs.all fun p => (List.range 41).all fun B =>
    (List.range (p.1*B)).all (noSmall p.1 p.2 B)) = true := by
  decide +kernel

theorem large_den {i j A B U V : ℕ} (hp : (i,j) ∈ pairs) (ha : 0 < A) (hb : 0 < B)
    (hu : A^2+i^2*B^2 = U^2) (hv : A^2+j^2*B^2 = V^2) : 41 ≤ B := by
  by_contra! h
  have hi := (side_bounds hp).1
  have h₀ : A < U := by nlinarith [show 0 < i^2*B^2 by positivity]
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le h₀.le
  have hd : 0 < D := by omega
  rw [hD] at hu
  have he : i^2*B^2 = D*(2*A+D) := by linarith
  have hd' : D < i*B := by
    by_contra! hle
    linarith only [he,Nat.mul_pos hd ha,Nat.pow_le_pow_left hle 2]
  have h₁ := List.all_eq_true.mp small_table _ hp
  have h₂ := List.all_eq_true.mp h₁ B (List.mem_range.mpr h)
  have h₃ : noSmall i j B D = true :=
    List.all_eq_true.mp h₂ D (List.mem_range.mpr hd')
  unfold noSmall at h₃
  have he' : (i^2*B^2/D-D)/2 = A := by rw [he,Nat.mul_div_cancel_left _ hd]; omega
  simp only [ite_eq_left (show 0 < D ∧ D ∣ i^2*B^2 from ⟨hd,_,he⟩),he',decide_eq_true_eq] at h₃
  rcases h₃ with h₃ | h₃ | h₃
  · omega
  · exact h₃ hu.symm
  · apply h₃
    rw [hv,sq V,Nat.sqrt_eq,sq]

end Rudin.Corners
