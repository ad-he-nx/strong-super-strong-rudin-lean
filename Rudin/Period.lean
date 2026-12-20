/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PeriodBound
public import Rudin.Anchor
public import Rudin.Quartets

@[expose] public section


/-! If there is a violating prefix, the first violation occurs in a
single period of roots modulo the step. No height estimate is needed. -/
namespace Rudin
open RudinABC Finset
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.span_three (c : Chain n q a v) (hq : 0 < q) (hn : 3 ≤ n) : 4 ≤ v 3 := by
  by_contra! h
  have h₁ := c.rise 0 1 (by decide) (by omega)
  have h₂ := c.rise 1 2 (by decide) (by omega)
  have h₃ := c.rise 2 3 (by decide) hn
  have ht := c.test hq (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) hn
  rw [c.start,show v 1=1 by omega,show v 2=2 by omega,show v 3=3 by omega] at ht
  revert ht
  decide

theorem Chain.period {r C : ℕ} (_c : Chain (r+C) q a v)
    (hq : 0 < q) (hc : IsCoprime a q) (hC : capacity q.natAbs ≤ C)
    (x : ℕ → ℕ) (hx : ∀ i, i ≤ r+C → (x i:ℤ)^2 = q*(v i:ℤ)+a)
    (hr : ∀ i j, i < j → j ≤ r+C → x i < x j) :
    x r + q.natAbs ≤ x (r+C) := by
  let t := q.natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr hq.ne'
  have he : (t:ℤ) = q := Int.natAbs_of_nonneg hq.le
  let _ : NeZero t := ⟨ht.ne'⟩
  by_contra! h
  have hcap : residueCount t a ≤ C :=
    (residue_le_capacity _ ht a (by rwa [he])).trans hC
  have le (i j : ℕ) (hh : i ≤ j) (hj : j ≤ r+C) : x i ≤ x j := by
    rcases hh.eq_or_lt with rfl|hl
    · exact le_rfl
    · exact (hr i j hl hj).le
  have hh : (range (C+1)).card ≤ (residueSet t a).card := by
    apply card_le_card_of_injOn (fun i => (x (r+i) : ZMod t))
    · intro i hi
      have hi' := mem_range.mp hi
      have hs := congrArg (fun z : ℤ => (z:ZMod t)) (hx (r+i) (by omega))
      simp only [Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hs
      have hzero : (q:ZMod t) = 0 := by rw [← he,Int.cast_natCast,ZMod.natCast_self]
      rw [hzero,zero_mul,zero_add] at hs
      exact (mem_residueSet _ _ _).mpr hs
    · intro i hi j hj hj'
      have hi' := mem_range.mp hi
      have hj'' := mem_range.mp hj
      have this : x (r+i) ≡ x (r+j) [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hj'
      have bad (i j : ℕ) (hij : i < j) (hj : j ≤ C)
          (he : x (r+i) ≡ x (r+j) [MOD t]) : False := by
        have h₁ := hr (r+i) (r+j) (by omega) (by omega)
        have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) he.dvd'
        have h₃ := le r (r+i) (by omega) (by omega)
        have h₄ := le (r+j) (r+C) (by omega) le_rfl
        unfold t at h₂
        omega
      exact le_antisymm (le_of_not_gt fun hl => bad j i hl (by omega) this.symm)
        (le_of_not_gt fun hl => bad i j hl (by omega) this)
  rw [card_range,←residueCount_eq] at hh
  omega

theorem Rival.period_growth {r C : ℕ} (h : Rival (r+C) q a v)
    (hC : capacity q.natAbs ≤ C) :
    ∃ x : ℕ, r < x ∧ q.natAbs*v r < x^2 ∧ v r+q.natAbs+2*x ≤ v (r+C) := by
  have hq : 0 < q := by have := h.step; omega
  obtain ⟨x,hx,hr⟩ := h.roots hq
  have he := h.period hq h.primitive hC x hx hr
  have hl := hx r (by omega)
  have hu := hx (r+C) le_rfl
  have ht : q.natAbs*v r < (x r)^2 := by
    have hh : q*(v r:ℤ) < (x r:ℤ)^2 := by have := h.positive; omega
    rw [← Int.natAbs_of_nonneg hq.le] at hh
    exact_mod_cast hh
  have hx0 : 0 < x 0 := by
    have h₀ := hx 0 (Nat.zero_le _)
    rw [h.start,Nat.cast_zero,mul_zero,zero_add] at h₀
    by_contra! hh
    rw [show x 0 = 0 by omega] at h₀
    have := h.positive
    norm_num at h₀
    omega
  have hi (i : ℕ) (hi : i ≤ r) : i < x i := by
    induction i with
    | zero => exact hx0
    | succ i ih => exact lt_of_le_of_lt (ih (by omega)) (hr i (i+1) (by omega) (by omega))
  refine ⟨x r,hi _ le_rfl,ht,?_⟩
  have hsq := Nat.pow_le_pow_left he 2
  have hsq' : ((x r:ℤ)+q)^2 ≤ (x (r+C):ℤ)^2 := by
    rw [←Int.natAbs_of_nonneg hq.le]
    exact_mod_cast hsq
  have hb : (v r:ℤ)+q+2*x r ≤ (v (r+C):ℤ) := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hsq',hl,hu]
  rw [← Int.natAbs_of_nonneg hq.le] at hb
  exact_mod_cast hb

end Rudin
