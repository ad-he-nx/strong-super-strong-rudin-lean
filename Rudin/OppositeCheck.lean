/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.RootScale
public import Rudin.OppositeTable

@[expose] public section


namespace Rudin.Opposite
open Finset
variable {n : ℕ} {a q : ℤ} {v x u : ℕ → ℕ} {δ Q A R S : ℕ}

theorem tested (hn : 4 ≤ n) (hu : n < 8) : passed n = true := by
  interval_cases n
  · exact test4
  · exact test5
  · exact test6
  · exact test7

private theorem residue_ok (h : residueCheck n R S = true)
    (hQ : 27 ≤ Q) (hR : 0 < R) (he : R^2 ≡ S*R [MOD Q])
    (h₀ : S = R → Q ≤ R^2) : accept n R S Q = true := by
  unfold residueCheck at h
  by_cases hh : S = R
  · rw [ite_eq_left hh] at h
    exact List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le (h₀ hh)))
  rw [ite_eq_right hh] at h
  let D := R * (R-S + (S-R))
  have hd : 0 < D := Nat.mul_pos hR (by omega)
  have he' : Q ∣ D := by
    unfold D
    rcases lt_or_gt_of_ne hh with hlt|hlt
    · rw [Nat.sub_eq_zero_of_le hlt.le,add_zero,Nat.mul_sub,mul_comm R S,←sq]
      exact he.symm.dvd'
    · rw [Nat.sub_eq_zero_of_le hlt.le,zero_add,Nat.mul_sub,mul_comm R S,←sq]
      exact he.dvd'
  obtain ⟨k,hk⟩ := he'
  have hk' : 0 < k := Nat.pos_of_ne_zero fun ht => by rw [ht,mul_zero] at hk; omega
  have hdiv : k ∣ D := by rw [hk]; exact dvd_mul_left _ _
  have hle : k ≤ D/27 := (Nat.le_div_iff_mul_le (by decide : 0 < 27)).mpr
    (by rw [hk,mul_comm k 27]; exact Nat.mul_le_mul_right _ hQ)
  have ht := List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  have heq : D/k = Q := by rw [hk,Nat.mul_div_cancel _ hk']
  change (if 0 < k ∧ k ∣ D then accept n R S (D/k) else true) = true at ht
  rwa [ite_eq_left (And.intro hk' hdiv),heq] at ht

theorem Scale.no_sum (s : Scale n q a v δ Q A x u) (r : Rival n q a v)
    (hn : n < 8) (hs : S ≤ 2*u n) (hz : Q ∣ A+S) : False := by
  obtain ⟨hQ,hne⟩ := s.bounds r
  let R := u n
  have ha := s.lead
  have h₀ : 0 < R := by
    have := s.rise 0 n (by have := r.many; omega) le_rfl
    unfold R
    omega
  have hfit (i : ℕ) (hi : i ≤ n) : (u i)^2 ≡ S*u i [MOD Q] := by
    have hh : (u i)^2 + A*u i ≡ 0 [MOD Q] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨_,s.eq i hi⟩
    have he : S*u i + A*u i ≡ 0 [MOD Q] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [←add_mul,add_comm]
      exact dvd_mul_of_dvd_left hz _
    exact Nat.ModEq.add_right_cancel Nat.ModEq.rfl (hh.trans he.symm)
  have hr : R^2 + A*R ≤ Q*pos n := (s.eq n le_rfl).trans_le (Nat.mul_le_mul_left _ r.short)
  have hbound : R ≤ 2*pos n := by
    have hh := Nat.le_of_dvd (by omega : 0 < A+S) hz
    have he : Q ≤ 2*(A+R) := by unfold R; omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Q)
    nlinarith only [hr,Nat.mul_le_mul_right R he]
  have hLo : Q-S%Q ≤ A := by
    have he : Q ∣ A+S%Q := ((Nat.mod_modEq S Q).add_left A).dvd_iff dvd_rfl |>.mpr hz
    have := Nat.le_of_dvd (by omega : 0 < A+S%Q) he
    omega
  have hhi : R^2+R*(Q-S%Q) ≤ Q*pos n :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left R hLo) _) (by rwa [mul_comm R A])
  have ht := List.all_eq_true.mp (tested r.many hn) R
    (List.mem_range.mpr (Nat.lt_succ_of_le hbound))
  have htest := List.all_eq_true.mp ht S (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  have hsq (he : S = R) : Q ≤ R^2 := by
    have h₁ := s.rise 0 1 (by decide) (by have := r.many; omega)
    have h₂ : u 1 < R := s.rise 1 n (by have := r.many; omega) le_rfl
    have he' := hfit 1 (by have := r.many; omega)
    rw [he,sq] at he'
    have hlt : u 1*u 1 < R*u 1 := Nat.mul_lt_mul_of_pos_right h₂ (by omega)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) he'.dvd'
    have : R*u 1 ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul_left _ h₂.le
    omega
  have hb := residue_ok htest hQ h₀ (hfit n le_rfl) hsq
  unfold accept at hb
  rw [ite_eq_left (show 27 ≤ Q ∧ Q ≠ 54 ∧ R^2+R*(Q-S%Q) ≤ Q*pos n
    from ⟨hQ,hne,hhi⟩),decide_eq_true_eq,List.countP_eq_length_filter] at hb
  let t := (List.range (R+1)).filter (fit S Q)
  have hc : (range (n+1)).card ≤ t.toFinset.card := by
    apply card_le_card_of_injOn u
    · intro i hi
      have hh := Nat.le_of_lt_succ (mem_range.mp hi)
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.lt_succ_of_le (s.le _ hh)),beq_iff_eq.mpr (hfit i hh)⟩)
    · intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((s.rise i j hl (by omega)).ne he).elim
      · exact hl
      · exact ((s.rise j i hl (by omega)).ne he.symm).elim
  rw [card_range] at hc
  exact Nat.not_succ_le_self n (hc.trans (t.toFinset_card_le.trans hb))

end Rudin.Opposite
