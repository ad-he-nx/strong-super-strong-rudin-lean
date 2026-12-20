/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CornerHalf
public import Rudin.CornerTranslate
public import Rudin.CornerSmall

@[expose] public section


namespace Rudin.Corners

variable {i j A B U V : ℕ}

theorem point (ha : 0 < A) (hb : 41 ≤ B) (hp : (i,j) ∈ pairs)
    (hu : A^2+i^2*B^2 = U^2) (hv : A^2+j^2*B^2 = V^2) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ M.Coprime N ∧
      IsSquare (M*N*(M+i^2*N)*(M+j^2*N)) ∧ N ≤ B^2 ∧ (N = B^2 → M < A^2) ∧
      ((M < i*j*N ∧ i ≠ 1) ∨ (i*j*N < M ∧ M < (B+1)^2)) := by
  by_cases hi : i = 1
  · subst i
    obtain ⟨_,_,hj,hj'⟩ := side_bounds hp
    simp only [one_pow,one_mul] at hu ⊢
    obtain ⟨M,N,hm,hn,hc,h,hl,hlo,hhi⟩ := upper ha hb (by omega : 0 < j) hj' hu hv
    have hn' : N < B^2 := by nlinarith
    exact ⟨M,N,hm,hn,hc,h,hn'.le,fun he => (hn'.ne he).elim,Or.inr ⟨hlo,hhi⟩⟩
  · obtain ⟨M,N,hm,hn,hc,h,hl,hlo,hhi⟩ := lower ha hb hp hu hv
    exact ⟨M,N,hm,hn,hc,h,hl,hhi,Or.inl ⟨hlo,hi⟩⟩

private theorem scale {d e r s u t c E : ℕ}
    (hi : 0 < i) (hj : 0 < j) (h₁ : d*c^2 = i*j) (h₂ : e = i*E)
    (h₃ : third d e*c^2 = j*E) (hu : d*r^2+i^2*s^2 = e*u^2)
    (ht : d*r^2+j^2*s^2 = third d e*t^2) :
    j*r^2+i*(c*s)^2 = E*(c*u)^2 ∧ i*r^2+j*(c*s)^2 = E*t^2 := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hi
    calc
      _ = c^2*(d*r^2+i^2*s^2) := by
        linarith only [congrArg (fun x => r^2*x) h₁]
      _ = _ := by rw [hu,h₂]; ring
  · apply Nat.eq_of_mul_eq_mul_left hj
    calc
      _ = c^2*(d*r^2+j^2*s^2) := by
        linarith only [congrArg (fun x => r^2*x) h₁]
      _ = third d e*c^2*t^2 := by rw [ht]; ring
      _ = _ := by rw [h₃]; ring

set_option maxHeartbeats 1300000 in
theorem descend (hp : (i,j) ∈ pairs) (ha : 0 < A) (hb : 0 < B) (h : Twin i j A B) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (y < B ∨ y = B ∧ x < A) ∧ Twin i j x y := by
  obtain ⟨hi,_,hij,_⟩ := side_bounds hp
  have hj : 0 < j := by omega
  obtain ⟨U,hu⟩ := h.1.exists_sq _
  obtain ⟨V,hv⟩ := h.2.exists_sq _
  have hb' := large_den hp ha hb hu hv
  obtain ⟨M,N,hm,hn,hc,hp',hl,hA,hdir⟩ := point ha hb' hp hu hv
  obtain ⟨d,e,r,s,u,t,hr,hs,hu',ht',hg⟩ := classified hm hn hp hc hp'
  have hr' : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hr; omega
  have hs' : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hs; omega
  rw [hr,hs] at hu' ht' hdir hA
  rw [hs] at hl
  rcases hg with ⟨rfl,rfl⟩ | ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  · simp only [show third 1 1 = 1 by decide,one_mul] at hu' ht' hA
    refine ⟨r,s,hr',hs',?_,⟨⟨u,by rw [hu',sq]⟩,⟨t,by rw [ht',sq]⟩⟩⟩
    by_cases hlt : s < B
    · exact Or.inl hlt
    · have he : s = B := by nlinarith
      right
      exact ⟨he,by have := hA (by rw [he]); nlinarith⟩
  · let c := Nat.sqrt (i*j/d)
    have hpos : 0 < c := h₀
    have hc' : d*c^2 = i*j := h₁
    obtain ⟨hu'',ht''⟩ := scale hi hj hc' h₂ h₃ hu' ht'
    rw [← hc',mul_assoc,←mul_pow] at hdir
    have hd : 0 < d := Nat.pos_of_ne_zero fun he => by simp [he] at hr; omega
    rcases hdir with ⟨hlo,hne⟩|⟨hhi,hup⟩
    · have hc₁ : c = 1 := h₅.resolve_right (fun h => hne h.1)
      have hh := Nat.lt_of_mul_lt_mul_left hlo
      obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le hh.le
      have hh' : H < B^2 := by rw [hc₁,one_mul] at hH; nlinarith
      obtain ⟨x,y,hx,hy,hy',htw⟩ :=
        translate hi hj hr' (by omega : 0 < H) h₄ (hH.trans (add_comm _ _)) ((add_comm _ _).trans ht'') ((add_comm _ _).trans hu'') hh'
      exact ⟨x,y,hx,hy,Or.inl hy',htw⟩
    · have hh := Nat.lt_of_mul_lt_mul_left hhi
      obtain ⟨H,hH⟩ := Nat.exists_eq_add_of_le hh.le
      have hrB : r ≤ B := by
        by_contra! h
        exact (not_le_of_gt hup) ((Nat.pow_le_pow_left h 2).trans (Nat.le_mul_of_pos_left _ hd))
      have hh' : H < B^2 := by
        have := Nat.pow_le_pow_left hrB 2
        have : 0 < (c*s)^2 := by positivity
        omega
      obtain ⟨x,y,hx,hy,hy',htw⟩ :=
        translate hi hj (mul_pos hpos hs') (by omega : 0 < H) h₄
          (hH.trans (add_comm _ _)) hu'' ht'' hh'
      exact ⟨x,y,hx,hy,Or.inl hy',htw⟩

theorem no_twin (hp : (i,j) ∈ pairs) (ha : 0 < A) (hb : 0 < B) (h : Twin i j A B) :
    False := by
  induction B using Nat.strong_induction_on generalizing A with
  | h B ih =>
    induction A using Nat.strong_induction_on with
    | h A ihA =>
      obtain ⟨x,y,hx,hy,hsmall,hxy⟩ := descend hp ha hb h
      rcases hsmall with hy'|⟨rfl,hx'⟩
      · exact ih y hy' hx hy hxy
      · exact ihA x hx' hx hxy

end Rudin.Corners
