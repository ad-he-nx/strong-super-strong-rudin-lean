module

public import Pivot.OddMiddleEndpoint
public import Pivot.OddMiddleDivide
public import Pivot.OddMiddleSize
public import Pivot.OddMiddleLarge

@[expose] public section

/-! Odd-step determinant bound after PT6. The scale here is 4q. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinWindow Real

theorem result {K R a : ℕ} {r : Marks K R a} (s : Pack r)
    (start : r.n r.lo = 0) (S : Finset ℕ) (sub : S ⊆ s.oddKeys) :
    ((K:ℝ)-1)/(K:ℝ)*U K S ≤ log (4*(R:ℝ)) := by
  have h : U K S ≤ 2*log r.right-2*log (Y K) := by
    unfold U
    linarith only [s.det_lower start S sub,s.det_upper]
  have k : (22:ℝ) ≤ K := by exact_mod_cast r.many
  have k0 : 0 < (K:ℝ) := by linarith only [k]
  have k1 : 0 ≤ (K:ℝ)-1 := by linarith only [k]
  rw [div_mul_eq_mul_div,div_le_iff₀ k0,mul_comm (log _)]
  exact (mul_le_mul_of_nonneg_left h k1).trans (endpoint r)

theorem lower :
    ∀ (K q a : ℕ), 220 ≤ K → K ≤ 1999 → 1 < q → 0 < a → q.Coprime a → Odd q →
    ∀ n : Fin K → ℕ, StrictMono n → (∀ i, 8*n i < 3*K^2) →
    (∀ i, IsSquare (q*n i+a)) → (∀ i : Fin K, i.val = 0 → n i=0) →
    ∃ S : Finset ℕ, S.card+15=K ∧ (∀ p∈S, p.Prime ∧ 3 ≤ p) ∧
      ((K:ℝ)-1)/(K:ℝ)*RudinWindow.U K S ≤ Real.log (4*(q:ℝ)) := by
  intro K q a low high hq ha cp odd n mono thin hits start
  obtain ⟨r,eq⟩ := buildAt (by omega) hq ha cp odd n mono thin hits
  have first : r.n r.lo = 0 := by rw [eq]; exact start r.lo rfl
  obtain ⟨s⟩ := pack_exists r
  obtain ⟨S,sub,size⟩ := s.choose (r.large_bound (by omega) high)
  refine ⟨S,size,?_,result s first S sub⟩
  intro p hp
  have h := s.odd_spec (sub hp)
  exact ⟨h.1,h.2.1⟩

end RudinOddMiddle
