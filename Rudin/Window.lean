/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Center

@[expose] public section


/-! Move the origin to the first of five selected hits. The base value
is a positive square coprime to the step. -/
namespace Rudin.Distances

structure Valid (s : Shape) (q A : ℕ) : Prop where
  positive : 0 < A
  step : 0 < q
  primitive : A.Coprime q
  first : IsSquare A
  interior : ∀ i, IsSquare (s.value q A i)
  last : IsSquare (A+q*s.span)

theorem window {n i : ℕ} {a q : ℤ} {v : ℕ → ℕ} (h : Chain n q a v)
    (hq : 0 < q) (ha : 0 < a) (hc : IsCoprime a q) (hi : i+4 ≤ n) :
    ∃ (s : Shape) (A : ℕ), Valid s q.natAbs A ∧ v i + s.span = v (i+4) ∧
      q.natAbs * v i < A := by
  have h₁ := h.rise i (i+1) (by omega) (by omega)
  have h₂ := h.rise (i+1) (i+2) (by omega) (by omega)
  have h₃ := h.rise (i+2) (i+3) (by omega) (by omega)
  have h₄ := h.rise (i+3) (i+4) (by omega) hi
  let s : Shape := ⟨v (i+1)-v i,v (i+2)-v (i+1),v (i+3)-v (i+2),v (i+4)-v (i+3),
    by omega,by omega,by omega,by omega⟩
  let A := a.natAbs+q.natAbs*v i
  have hw : v i + s.span = v (i+4) := by unfold Shape.span s; simp; omega
  have hp := Int.natAbs_pos.mpr ha.ne'
  have hr : 0 < A := Nat.add_pos_left hp _
  refine ⟨s,A,?_,hw,by unfold A; omega⟩
  have hq' := Int.natAbs_of_nonneg hq.le
  have ha' := Int.natAbs_of_nonneg ha.le
  have hhit (k z : ℕ) (hk : k ≤ n) (hz : v i + z = v k) :
      IsSquare (A+q.natAbs*z) := by
    obtain ⟨r,he⟩ := square_as_nat (h.hit k hk)
    refine ⟨r,?_⟩
    unfold A
    rw [add_assoc,←mul_add,hz]
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [hq',ha']
    linarith
  refine ⟨hr,Int.natAbs_pos.mpr hq.ne',?_,?_,?_,hhit _ _ hi hw⟩
  · have hc' : a.natAbs.Coprime q.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr hc'
  · simpa only [mul_zero,add_zero] using hhit i 0 (by omega) (by simp)
  · intro j
    unfold Shape.value
    fin_cases j
    · exact hhit (i+1) _ (by omega) (by simp [Shape.location,s]; omega)
    · exact hhit (i+2) _ (by omega) (by simp [Shape.location,s]; omega)
    · exact hhit (i+3) _ (by omega) (by simp [Shape.location,s]; omega)

theorem close_window {n D i : ℕ} {a q : ℤ} {v : ℕ → ℕ} (h : Chain n q a v)
    (hq : 0 < q) (ha : 0 < a) (hc : IsCoprime a q) (hw : Cluster n D v i) :
    ∃ (s : Shape) (A : ℕ), Valid s q.natAbs A ∧
      s.span ≤ D ∧ q.natAbs * s.span < A := by
  obtain ⟨hi,h₁,h₂⟩ := hw
  obtain ⟨s,A,hv,he,hp⟩ := window h hq ha hc hi
  exact ⟨s,A,hv,by omega,lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hp⟩

end Rudin.Distances
