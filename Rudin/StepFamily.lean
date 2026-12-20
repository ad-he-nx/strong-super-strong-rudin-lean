/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FiveColumns

@[expose] public section


namespace Rudin.Stencil

def family := [9240,10920,14280,15015,15960,17160,18480,19320,19635]

def checkedFamily :=
  (List.range' 105 123).all fun r =>
    if 3 ≤ (r.primeFactors.erase 2).card then
      (List.range' 88 (20000/r+1-88)).all fun d =>
        if 5 ≤ columns (d*r) then decide (d*r ∈ family) else true
    else true

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem family_test : checkedFamily = true := by decide +kernel

theorem possible {q : ℕ} (hq : 0 < q) (hl : q ≤ 20000) (hc : 5 ≤ columns q) :
    q ∈ family := by
  have hex : ∃ b t : ℕ, 8 ≤ b ∧ 0 < t ∧ q = b*t ∧ 4 ≤ (t.primeFactors.erase 2).card := by
    by_cases h : 8 ∣ q
    · obtain ⟨t,ht,he,hh⟩ := strip_eight (k:=4) hq hc h
      exact ⟨8,t,le_rfl,ht,he,hh⟩
    rw [columns,ite_eq_right h,add_zero] at hc
    obtain ⟨b,t,hb,ht,he,hh⟩ := strip_odd (k:=4) hq hc (by decide)
    exact ⟨b,t,by omega,ht,he,hh⟩
  obtain ⟨b,t,hb,ht,he,hh⟩ := hex
  obtain ⟨a,r,ha,hr,rfl,hu⟩ := strip_odd (k:=3) ht hh le_rfl
  rw [←mul_assoc] at he
  subst q
  have h₁ : 88 ≤ b*a := Nat.mul_le_mul hb ha
  have h₂ : 105 ≤ r := column_min hr (by unfold columns; omega)
  have h₃ := (Nat.le_div_iff_mul_le hr).mpr hl
  have h₄ := (Nat.mul_le_mul_right r h₁).trans hl
  have h := List.all_eq_true.mp family_test r (List.mem_range'_1.mpr ⟨h₂,by omega⟩)
  rw [ite_eq_left hu] at h
  have hv := List.all_eq_true.mp h (b*a) (List.mem_range'_1.mpr ⟨h₁,by omega⟩)
  rwa [ite_eq_left hc,decide_eq_true_eq] at hv

theorem size_check : family.all (fun q => decide (columns q = 5)) = true := by decide +kernel

theorem size {q : ℕ} (h : q ∈ family) : columns q = 5 :=
  of_decide_eq_true (List.all_eq_true.mp size_check q h)

end Rudin.Stencil
