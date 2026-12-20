module

public import Pivot.DetEndpoint
public import Pivot.DetDivide
public import Pivot.DetSize

@[expose] public section

/-!
A square determinant proof of Kravatskiy's PS5 estimate, conditional
only on the precise PT4 input hypotheses and numerical M5 conclusion.
-/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open RudinMiddle RudinWindow Real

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

theorem ps5 : RudinWindow.PS5AfterM5 := by
  intro K q a low _high hq ha cp ne eight n mono thin hits start m5
  obtain ⟨R,rfl,r,eq⟩ :=
    RudinMiddle.buildAt (by omega) hq ha cp ne eight n mono thin hits
  have first : r.n r.lo = 0 := by rw [eq]; exact start r.lo rfl
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at m5
  obtain ⟨s⟩ := pack_exists r
  obtain ⟨S,sub,size⟩ := s.choose m5
  refine ⟨S,size,?_,?_⟩
  · intro p hp
    have h := s.odd_spec (sub hp)
    exact ⟨h.1,h.2.1⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact result s first S sub

end RudinDet
