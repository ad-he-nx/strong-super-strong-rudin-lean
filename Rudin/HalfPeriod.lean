/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FirstViolation

@[expose] public section


/-! When 4 divides q, translation by q/2 also preserves square
residues. Apply the same span argument to the shorter period. -/
namespace Rudin
open RudinABC Finset

theorem half_bound {r H x C q : ℕ} (hc : 2 ≤ C) (he : Even C)
    (hq : 3*C^2 + 4*C ≤ 8*q) (h : baseline r ≤ H)
    (hx : 4*q*H < x^2) : pos (r+C) < H+q+x := by
  have hroot : root (r+C) = root r + 3*C := by
    obtain ⟨k,hk⟩ := he
    unfold root
    omega
  have hinc : 8*pos (r+C) ≤ 8*pos r + (3*C^2+4*C)+6*C*r := by
    have hh := root_sq (r+C)
    rw [hroot] at hh
    have hu : root r ≤ 3*r+2 := by unfold root; omega
    linarith only [hh,root_sq r,Nat.mul_le_mul_right C hu]
  by_cases h3 : r = 3
  · subst r
    simp [baseline] at h
    rw [show pos 3 = 5 by decide] at hinc
    have h₁ : 16*q < x^2 := by linarith only [hx,Nat.mul_le_mul_left (4*q) h]
    have hh : 18*C+8 < 8*x := by
      by_contra! hle
      nlinarith only [h₁,hq,Nat.pow_le_pow_left hle 2,hc]
    linarith
  · have hb := baseline_le h
    rw [baseline,ite_eq_right h3] at h
    have hh : 6*C*r < 8*x := by
      by_contra! hle
      have hh' : 3*C^2 ≤ 8*q := by omega
      nlinarith only [Nat.pow_le_pow_left hle 2,Nat.mul_le_mul hh' hb,hx]
    omega

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

set_option maxHeartbeats 850000 in
theorem Chain.half_period {r C Q : ℕ} (_c : Chain (r+C) q a v)
    (hq : 0 < q) (hc : IsCoprime a q) (hq' : q.natAbs = 4*Q)
    (hC : capacity q.natAbs = 2*C)
    (x : ℕ → ℕ) (hx : ∀ i, i ≤ r+C → (x i:ℤ)^2 = q*(v i:ℤ)+a)
    (hr : ∀ i j, i < j → j ≤ r+C → x i < x j) :
    x r + 2*Q ≤ x (r+C) := by
  let t := q.natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr hq.ne'
  have he : (t:ℤ) = q := Int.natAbs_of_nonneg hq.le
  let _ : NeZero t := ⟨ht.ne'⟩
  have hQ : 0 < Q := by omega
  by_contra! h
  have hcap : residueCount t a ≤ 2*C :=
    (residue_le_capacity _ ht a (by rwa [he])).trans_eq hC
  have le (i j : ℕ) (hh : i ≤ j) (hj : j ≤ r+C) : x i ≤ x j := by
    rcases hh.eq_or_lt with rfl|hl
    · exact le_rfl
    · exact (hr i j hl hj).le
  let z (p : ℕ × ℕ) := x (r+p.1) + 2*Q*p.2
  let s := (range (C+1)) ×ˢ (range 2)
  have bd (p : ℕ × ℕ) (hp : p ∈ s) :
      p.1 ≤ C ∧ x r ≤ x (r+p.1) ∧ x (r+p.1) ≤ x (r+C) ∧
      (z p = x (r+p.1) ∧ p.2 = 0 ∨ z p = x (r+p.1)+2*Q ∧ p.2 = 1) := by
    simp only [s,mem_product,mem_range] at hp
    refine ⟨by omega,le _ _ (by omega) (by omega),le _ _ (by omega) le_rfl,?_⟩
    rcases (show p.2=0 ∨ p.2=1 by omega) with hh|hh <;> simp [z,hh]
  have hh : s.card ≤ (residueSet t a).card := by
    apply card_le_card_of_injOn (fun p => (z p : ZMod t))
    · intro p hp
      have hp' := (bd p hp).1
      have hsq : (z p:ℤ)^2 = q*((v (r+p.1):ℤ)+x (r+p.1)*p.2+Q*(p.2:ℤ)^2)+a := by
        have hqt : q = 4*(Q:ℤ) := by omega
        have hh := hx (r+p.1) (by omega)
        rw [hqt] at hh ⊢
        unfold z
        push_cast
        linarith only [hh]
      have hs := congrArg (fun u : ℤ => (u:ZMod t)) hsq
      simp only [Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hs
      have hzero : (q:ZMod t) = 0 := by rw [← he,Int.cast_natCast,ZMod.natCast_self]
      rw [hzero,zero_mul,zero_add] at hs
      exact (mem_residueSet _ _ _).mpr hs
    · intro p hp u hu heu
      have hmod : z p ≡ z u [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).mp heu
      obtain ⟨hp',h₁,h₂,h₃⟩ := bd p hp
      obtain ⟨hu',h₄,h₅,h₆⟩ := bd u hu
      have hzu : z p = z u := by
        rcases lt_trichotomy (z p) (z u) with hlt|heq|hlt
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hmod.dvd'
          unfold t at this
          omega
        · exact heq
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hmod.symm.dvd'
          unfold t at this
          omega
      apply Prod.ext
      · rcases lt_trichotomy p.1 u.1 with hlt|heq|hlt
        · have := hr (r+p.1) (r+u.1) (by omega) (by omega); omega
        · exact heq
        · have := hr (r+u.1) (r+p.1) (by omega) (by omega); omega
      · omega
  simp only [s,card_product,card_range,←residueCount_eq] at hh
  omega

end Rudin
