/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FourColumns

@[expose] public section


namespace Rudin.Opposite
open Finset RudinABC
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A i j k l : ℕ}

-- The result type is explicit for elaboration under Lean 4.35.0.
noncomputable def paired (n δ Q : ℕ) (x : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun i => ∃ j ≤ n, (δ:ℤ)*Q ∣ (x i:ℤ)+x j)

theorem mem_paired : i ∈ paired n δ Q x ↔
    i ≤ n ∧ ∃ j ≤ n, (δ:ℤ)*Q ∣ (x i:ℤ)+x j := by
  classical
  simp [paired]

theorem paired_sub : paired n δ Q x ⊆ range (n+1) :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_paired.mp hi).1)

theorem Scale.distinct (s : Scale n q a v δ Q A x u) (hv : v n < Q) (hi : i ≤ n) (hj : j ≤ n)
    (hd : (δ:ℤ)*Q ∣ (x i:ℤ)-x j) : i = j := by
  have hul : u n < Q := by
    by_contra! hle
    nlinarith only [Nat.pow_le_pow_left hle 2,s.eq n le_rfl,
      Nat.mul_lt_mul_of_pos_left hv s.base.positive,Nat.zero_le (A*u n)]
  have he : (δ:ℤ)*Q ∣ (δ:ℤ)*((u i:ℤ)-u j) := by
    rw [s.off i hi,s.off j hj] at hd
    push_cast at hd
    simpa only [add_sub_add_left_eq_sub,mul_sub] using hd
  have hdiv := (mul_dvd_mul_iff_left (by exact_mod_cast s.base.dpos.ne' : (δ:ℤ) ≠ 0)).mp he
  have hu := s.le i hi
  have hw := s.le j hj
  rcases lt_trichotomy i j with hl|heq|hl
  · have := s.rise i j hl hj
    have hh := Int.le_of_dvd (by omega : 0 < (u j:ℤ)-u i) (by simpa using dvd_neg.mpr hdiv : (Q:ℤ) ∣ (u j:ℤ)-u i)
    omega
  · exact heq
  · have := s.rise j i hl hi
    have hh := Int.le_of_dvd (by omega : 0 < (u i:ℤ)-u j) hdiv
    omega


theorem Scale.separate (s : Scale n q a v δ Q A x u) (hv : v n < Q)
    (hi : i ≤ n) (hj : j ≤ n) (hk : k < 2) (hl : l < 2)
    (hx : k = 1 → i ∉ paired n δ Q x) (hy : l = 1 → j ∉ paired n δ Q x)
    (hd : (δ:ℤ)*Q ∣ sign x i k - sign x j l) : i = j ∧ k = l := by
  unfold sign at hd
  split_ifs at hd with h h'
  · exact ⟨s.distinct hv hi hj hd,by omega⟩
  · rw [sub_neg_eq_add,add_comm] at hd
    exact (hy (by omega) (mem_paired.mpr ⟨hj,i,hi,hd⟩)).elim
  · rw [neg_sub_left,dvd_neg,add_comm] at hd
    exact (hx (by omega) (mem_paired.mpr ⟨hi,j,hj,hd⟩)).elim
  · rw [neg_sub_neg] at hd
    exact ⟨(s.distinct hv hj hi hd).symm, by omega⟩

theorem Scale.partner_capacity (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hv : v n < Q) :
    (n+1)*(2*δ) - (paired n δ Q x).card * δ ≤ capacity q.natAbs := by
  let t := q.natAbs
  have ht : 0 < t := by unfold t; have := r.step; omega
  have he : (t:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  let _ : NeZero t := ⟨ht.ne'⟩
  let m := (δ:ℤ)*Q
  have hm : q = m*δ := by rw [s.base.eq]; unfold m; ring
  have hmp : 0 < m := mul_pos (by exact_mod_cast s.base.dpos) (by exact_mod_cast s.base.positive)
  let z (p : ℕ × ℕ × ℕ) := sign x p.1 p.2.1 + m*p.2.2
  let I := (range (n+1) ×ˢ range 2 ×ˢ range δ) \ (paired n δ Q x ×ˢ {1} ×ˢ range δ)
  have hh : I.card ≤ (residueSet t a).card := by
    apply card_le_card_of_injOn (fun p => (z p:ZMod t))
    · rintro ⟨i,j,k⟩ h
      change (i,j,k) ∈ I at h
      simp only [I,mem_sdiff,mem_product,mem_range,mem_singleton] at h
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
      simp only [I,mem_sdiff,mem_product,mem_range,mem_singleton] at hp hu
      have hmod : q ∣ z (i,j,k) - z (l,b,c) := by
        rw [←he,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
        exact heu
      change q ∣ sign x i j + m*(k:ℤ) - (sign x l b + m*(c:ℤ)) at hmod
      have hd : m ∣ sign x i j - sign x l b := by
        have h₀ := (show m ∣ q from ⟨_,hm⟩).trans hmod
        rw [show sign x i j - sign x l b = sign x i j + m*k - (sign x l b + m*c) -
          m*((k:ℤ)-c) by ring]
        exact dvd_sub h₀ (dvd_mul_right _ _)
      obtain ⟨rfl,rfl⟩ := s.separate hv (by omega) (by omega) hp.1.2.1 hu.1.2.1
        (fun h h' => hp.2 ⟨h',h,hp.1.2.2⟩) (fun h h' => hu.2 ⟨h',h,hu.1.2.2⟩) hd
      rw [hm,add_sub_add_left_eq_sub,←mul_sub,mul_dvd_mul_iff_left hmp.ne'] at hmod
      rcases s.base.scale with h|h <;> rw [h] at hmod <;> norm_num at hmod <;>
        have : k = c := by omega
      all_goals rw [this]
  have hsub : (paired n δ Q x ×ˢ {1} ×ˢ range δ) ⊆
      (range (n+1) ×ˢ range 2 ×ˢ range δ) := by
    rintro ⟨i,j,k⟩ ha
    simp only [mem_product,mem_singleton,mem_range,mem_paired] at ha ⊢
    omega
  simp only [I,card_sdiff_of_subset hsub,card_product,card_range,card_singleton,
    one_mul,←residueCount_eq] at hh
  exact hh.trans (residue_le_capacity _ ht a (by rw [he]; exact r.primitive))

theorem Scale.partner_count (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hv : v n < Q) : 2*(n+1) ≤ slots q.natAbs + (paired n δ Q x).card := by
  have h := s.partner_capacity r hv
  have he := s.base.eq
  rcases s.base.scale with hδ|hδ <;> rw [hδ] at h he ⊢ <;> norm_num at h he
  · have := s.base.odd hδ
    rw [slots,ite_eq_right (by omega : ¬4 ∣ q.natAbs)]
    omega
  · rw [slots,ite_eq_left (by omega : 4 ∣ q.natAbs)]
    omega

end Rudin.Opposite
