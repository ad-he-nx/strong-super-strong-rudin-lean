/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.TorsionPass

@[expose] public section


namespace Rudin.Elliptic.Split
variable (E : Split) {P Q G : E.Pt}

theorem correct_point (hp : E.Outer P) (hg : E.Outer G) {s : ℤ} (hs : Odd s)
    (he : s • (G+G) = P+P) :
    ∃ G' : E.Pt, E.Outer G' ∧ s • G' = P ∧ G'+G' = G+G := by
  let T := P-s • G
  have ht : E.Outer T := E.outer_sub hp (E.outer_int hg _)
  have he' : T+T=0 := by
    unfold T
    rw [show P-s • G+(P-s • G)=P+P-s • (G+G) by rw [zsmul_add]; abel,he,sub_self]
  have hw : s • T = T := by
    obtain ⟨a,ha⟩ := hs
    rw [ha,add_zsmul,one_zsmul,mul_comm, mul_zsmul,two_zsmul,he',zsmul_zero,zero_add]
  refine ⟨G+T,E.outer_add hg ht,?_,?_⟩
  · rw [zsmul_add,hw]; unfold T; abel
  · rw [show G+T+(G+T) = G+G+(T+T) by abel,he',add_zero]

theorem cancel_twice (hc : E.Clean) (hg : E.Outer G) (h : E.Twice (Q-P))
    {s k : ℤ} (hs : Odd s) (hk : Odd k) (he : s • G = P)
    (hf : k • (G+G) = Q+Q) : k • G = Q := by
  obtain ⟨R,hr,hr'⟩ := h
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hk
  let S := R + (a-b) • G
  have hx : E.Outer S := E.outer_add hr (E.outer_int hg _)
  have hh : S+S = Q - k • G := by
    unfold S
    rw [show R+(a-b) • G+(R+(a-b) • G)=R+R+((a-b)+(a-b)) • G by
      rw [add_zsmul]; abel,hr',show (a-b)+(a-b)=s-k by omega,sub_zsmul,he]
    abel
  have hz : (2:ℤ) • (S+S) = 0 := by
    rw [two_zsmul,hh,show Q-k • G+(Q-k • G) = Q+Q-k • (G+G) by rw [zsmul_add]; abel,hf,sub_self]
  have ht := hc S hx 2 (by decide) hz
  rw [hh,sub_eq_zero] at ht
  exact ht.symm

theorem generator_int (h : E.Binary P) (hc : E.Clean) (ho : E.OddClass P)
    (hp : E.Outer P) (hq : E.Outer Q) (hd : E.Twice (Q-P)) :
    ∃ (G : E.Pt) (s k : ℤ), E.Outer G ∧ 0 < s ∧ Odd s ∧ Odd k ∧ s • G = P ∧ k • G = Q := by
  obtain ⟨m,l,hm,he⟩ := E.relation h hp hq
  obtain ⟨s,k,hs,hsk,hrel⟩ := E.reduce_relation hc hp hq hm he
  obtain ⟨G,hg,h₁,h₂⟩ := E.bezout_point hp hq hsk hrel
  have h₀ : E.Twice (P-P) := ⟨0,E.outer_zero,by simp⟩
  have hs' := E.odd_coeff ho h₀ hg h₁
  have hk := E.odd_coeff ho hd hg h₂
  obtain ⟨G',hg',hp',he'⟩ := E.correct_point hp hg hs' h₁
  exact ⟨G',s,k,hg',hs,hs',hk,hp',E.cancel_twice hc hg' hd hs' hk hp' (by rw [he',h₂])⟩

private theorem abs_odd {s : ℤ} (h : Odd s) : Odd s.natAbs := by
  obtain ⟨a,ha⟩ := h
  rw [Nat.odd_iff]
  omega

theorem generator (h : E.Binary P) (hc : E.Clean) (ho : E.OddClass P)
    (hp : E.Outer P) (hq : E.Outer Q) (hd : E.Twice (Q-P)) :
    ∃ (G : E.Pt) (s k : ℕ), E.Outer G ∧ Odd s ∧ Odd k ∧ s • G = P ∧
      (Q = k • G ∨ Q = -(k • G)) := by
  obtain ⟨G,s,k,hg,hs,hs',hk,h₁,h₂⟩ := E.generator_int h hc ho hp hq hd
  refine ⟨G,s.natAbs,k.natAbs,hg,abs_odd hs',abs_odd hk,?_,?_⟩
  · rw [← natCast_zsmul,Int.natAbs_of_nonneg hs.le]
    exact h₁
  · rcases le_total 0 k with he|he
    · left
      rw [← natCast_zsmul,Int.natAbs_of_nonneg he,h₂]
    · right
      rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos he,neg_smul,h₂,neg_neg]

end Rudin.Elliptic.Split
