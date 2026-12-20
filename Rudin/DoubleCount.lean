/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SignedWindow

@[expose] public section


namespace Rudin.Opposite
open Finset RudinABC
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A : ℕ}

theorem Scale.many (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) : (n+1)*(2*δ) ≤ capacity q.natAbs := by
  let t := q.natAbs
  have ht : 0 < t := by unfold t; have := r.step; omega
  have he : (t:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  let _ : NeZero t := ⟨ht.ne'⟩
  let m := (δ:ℤ)*Q
  have hm : q = m*δ := by rw [s.base.eq]; unfold m; ring
  have hmp : 0 < m := mul_pos (by exact_mod_cast s.base.dpos) (by exact_mod_cast s.base.positive)
  let z (p : ℕ × ℕ × ℕ) := sign x p.1 p.2.1 + m*p.2.2
  let I := range (n+1) ×ˢ range 2 ×ˢ range δ
  have hh : I.card ≤ (residueSet t a).card := by
    apply card_le_card_of_injOn (fun p => (z p:ZMod t))
    · rintro ⟨i,j,k⟩ h
      change (i,j,k) ∈ I at h
      simp only [I,mem_product,mem_range] at h
      have hs : (sign x i j)^2 = q*(v i:ℤ)+a := by
        unfold sign
        split <;> simpa using s.root i (by omega)
      have hd : q ∣ (z (i,j,k))^2-a := by
        change q ∣ (sign x i j + m*(k:ℤ))^2-a
        rcases s.base.scale with hδ|hδ
        · refine ⟨(v i:ℤ)+2*sign x i j*k+Q*(k:ℤ)^2,?_⟩
          unfold m
          rw [s.base.eq,hδ] at hs ⊢
          norm_num at hs ⊢
          linarith only [hs]
        · refine ⟨(v i:ℤ)+sign x i j*k+Q*(k:ℤ)^2,?_⟩
          unfold m
          rw [s.base.eq,hδ] at hs ⊢
          norm_num at hs ⊢
          linarith only [hs]
      rw [←he,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,sub_eq_zero] at hd
      exact (mem_residueSet _ _ _).mpr hd
    · rintro ⟨i,j,k⟩ hp ⟨l,b,c⟩ hu heu
      change (i,j,k) ∈ I at hp
      change (l,b,c) ∈ I at hu
      simp only [I,mem_product,mem_range] at hp hu
      have hmod : q ∣ z (i,j,k) - z (l,b,c) := by
        rw [←he,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
        exact heu
      change q ∣ sign x i j + m*(k:ℤ) - (sign x l b + m*(c:ℤ)) at hmod
      have hd : m ∣ sign x i j - sign x l b := by
        have h₀ := (show m ∣ q from ⟨_,hm⟩).trans hmod
        rw [show sign x i j - sign x l b = sign x i j + m*k - (sign x l b + m*c) -
          m*((k:ℤ)-c) by ring]
        exact dvd_sub h₀ (dvd_mul_right _ _)
      obtain ⟨rfl,rfl⟩ := s.uniq r hn (by omega) (by omega) hp.2.1 hu.2.1 hd
      rw [hm,add_sub_add_left_eq_sub,←mul_sub,mul_dvd_mul_iff_left hmp.ne'] at hmod
      rcases s.base.scale with h|h <;> rw [h] at hmod <;> norm_num at hmod <;>
        have : k = c := by omega
      all_goals rw [this]
  simp only [I,card_product,card_range,←residueCount_eq] at hh
  exact hh.trans (residue_le_capacity _ ht a (by rw [he]; exact r.primitive))

theorem Scale.double (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) : 2*(n+1) ≤ slots q.natAbs := by
  have h := s.many r hn
  have he := s.base.eq
  rcases s.base.scale with hδ|hδ <;> rw [hδ] at h he <;> norm_num at h he
  · have := s.base.odd hδ
    rw [slots,ite_eq_right (by omega : ¬4 ∣ q.natAbs)]
    omega
  · rw [slots,ite_eq_left (by omega : 4 ∣ q.natAbs)]
    omega

end Rudin.Opposite

theorem Rudin.Rival.four_columns {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (h : Rudin.Rival n q a v) : 4 ≤ Rudin.columns q.natAbs := by
  obtain ⟨m,_,hm,h'⟩ := h.shortest_prefix
  by_contra! hle
  have hh : slots q.natAbs ≤ 8 := by
    rw [slots_eq (by have := h.step; omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show columns q.natAbs ≤ 3 by omega)
  obtain ⟨δ,Q,A,x,u,s⟩ := Opposite.scale h'
  have := s.double h' (by omega)
  have := h'.many
  omega
