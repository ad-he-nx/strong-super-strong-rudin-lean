/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanLedger

@[expose] public section


/-!
The primitive step can be fixed throughout the descent. All auxiliary
progressions have the same least common multiple with 24. In the zero
class modulo 9 the common factor 9 cancels, which is essential here.
-/
namespace Rudin.Span.Exact
open Finset RudinABC
variable {n q a k d : ℕ} {v : ℕ → ℕ}

def Fixed (k m : ℕ) : Prop := ∀ b, Nat.lcm b 24 = m → Clear k b

theorem same {u : ℕ} (h : q ∣ u) (hu : u ∣ Nat.lcm q 24) :
    Nat.lcm u 24 = Nat.lcm q 24 :=
  Nat.dvd_antisymm (Nat.lcm_dvd hu (Nat.dvd_lcm_right _ _))
    (Nat.lcm_dvd (dvd_trans h (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))

theorem coprime_class (r : Rival n q a v) {d : ℕ} (t : ℕ)
    (cp : Nat.Coprime q d) (hd : d ∣ 24) :
    Nat.lcm (effectiveStep ((q:ℤ)*d) ((q:ℤ)*t+a)) 24 = Nat.lcm q 24 := by
  apply same (preserves r d t)
  let A := (q:ℤ)*t+a
  let Q := (q:ℤ)*d
  have dvd : Int.gcd A Q ∣ Q.natAbs := Nat.gcd_dvd_right _ _
  have div : effectiveStep Q A ∣ Q.natAbs :=
    ⟨Int.gcd A Q,(Nat.div_mul_cancel dvd).symm⟩
  apply dvd_trans div
  rw [show Q = (q:ℤ)*d by rfl, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _) (dvd_trans hd (Nat.dvd_lcm_right _ _))

theorem zero_class (r : Rival n q a v) {t : ℕ} (hz : (q*t+a)%9=0) :
    Nat.lcm (effectiveStep ((q:ℤ)*(9:ℕ)) ((q:ℤ)*(↑(t%9):ℤ)+a)) 24 = Nat.lcm q 24 := by
  have h : 9 ∣ q*(t%9)+a := by
    have e : (q*(t%9)+a)%9=(q*t+a)%9 :=
      (Nat.ModEq.refl q |>.mul (Nat.mod_modEq _ _)).add_right _
    exact Nat.dvd_of_mod_eq_zero (e.trans hz)
  have hc : Nat.Coprime (q*(t%9)+a) q :=
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (coprime r)).symm
  have hg : Nat.gcd (q*(t%9)+a) (q*9) = 9 := by
    apply Nat.dvd_antisymm
    · have cop := hc.of_dvd_left (Nat.gcd_dvd_left (q*(t%9)+a) (q*9))
      exact cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd h (dvd_mul_left _ _)
  rw [effectiveStep, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add,
    Int.gcd_natCast_natCast,Int.natAbs_natCast,hg,Nat.mul_div_cancel _ (by decide)]

theorem folded {q : ℕ} (ne : ¬8 ∣ q) : Nat.lcm (2*q) 24 = Nat.lcm q 24 := by
  apply same (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := Nat.dvd_lcm_left q 24
  have eu : 2 ∣ u := by
    by_contra nod
    have co : Nat.Coprime 8 u :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 3
    have hd := Nat.dvd_lcm_right q 24
    rw [hu] at hd
    exact ne (co.dvd_of_dvd_mul_right (dvd_trans (by decide : 8 ∣ 24) hd))
  rw [hu,mul_comm 2]
  exact Nat.mul_dvd_mul_left _ eu

theorem even (r : Rival n q a v) (eq : 2 ∣ q) :
    ∃ (s : ℕ) (u : ℕ → ℕ), Nat.lcm s 24 = Nat.lcm q 24 ∧ 8 ∣ s ∧ Rival n s a u := by
  by_cases e : 8 ∣ q
  · exact ⟨q,v,rfl,e,r⟩
  have r₁ := double_step r eq e
  by_cases f : 8 ∣ 2*q
  · exact ⟨_,_,folded e,f,r₁⟩
  exact ⟨_,_,(folded f).trans (folded e),by show 8 ∣ 2*(2*q); omega,
    double_step r₁ (by omega) f⟩

theorem class_at (r : Rival n q a v) (hk : 4 ≤ k)
    (hd : 0 < d) (width : pos n < d * pos k)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d)
    (heq : ∀ i ∈ S, Clear k (effectiveStep ((q:ℤ)*d) ((q:ℤ)*(↑(v i%d):ℤ)+a))) :
    S.card ≤ k := by
  by_contra! h
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let f (i : ℕ) := v i / d
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy e
    have ex := Nat.mod_add_div (v x) d
    change v x / d = v y / d at e
    rw [same _ hx _ hy,e,Nat.mod_add_div] at ex
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact False.elim ((r.rise x y hxy (inside y hy)).ne ex.symm)
    · exact hxy
    · exact False.elim ((r.rise y x hxy (inside x hx)).ne ex)
  let Q : ℤ := (q:ℤ)*d
  let A : ℤ := (q:ℤ)*(v j % d : ℕ)+a
  have sub : S.image f ⊆ squareIndices (pos k) Q A := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hi' := inside i hi
    apply (mem_squareIndices _ _ _ _).mpr
    refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,?_⟩
    · rw [mul_comm]
      exact ((r.le hi' le_rfl).trans r.short).trans_lt width
    · have eq : Q * (f i:ℤ) + A = (q:ℤ)*(v i:ℤ)+a := by
        unfold Q A f
        rw [←same i hi j hj,mul_assoc,←Nat.cast_mul,←add_assoc,←mul_add,
          ←Nat.cast_add,add_comm (d * _),Nat.mod_add_div]
      rw [eq]
      exact r.hit i hi'
  have H := card_le_card sub
  rw [card_image_of_injOn inj] at H
  have hq : 0 < Q := mul_pos (by have := r.step; omega) (by omega)
  have he := (local_rigidity (q:=Q) (a:=A) (heq j hj) hk (N:=pos k) (by omega) hq (h.trans_le H)).1
  omega

theorem local_class_bound (r : Rival n q a v) (hs : Fixed k (Nat.lcm q 24)) (hk : 4 ≤ k)
    (hd : 0 < d) (width : pos n < d * pos k)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d)
    (heq : ∀ i ∈ S, Nat.lcm (effectiveStep ((q:ℤ)*d) ((q:ℤ)*(↑(v i%d):ℤ)+a)) 24 =
      Nat.lcm q 24) : S.card ≤ k := by
  exact class_at r hk hd width S inside same (fun i hi => hs _ (heq i hi))

theorem local_no_odd (r : Rival n q a v) (hn : 8 ≤ n)
    (ih : ∀ k, 4 ≤ k → k < n → Fixed k (Nat.lcm q 24)) (odd : Odd q) : False := by
  let P (i : ℕ) := (q * v i + a) % 8 = 1
  let I := range (n+1)
  have cq := Nat.coprime_two_left.mpr odd
  have up : (I.filter P).card ≤ n/2 := by
    refine local_class_bound r (ih _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 8) (odd_width hn) _ ?_ ?_
      (fun _ _ => coprime_class r _ (cq.pow_left 3).symm (by decide))
    · intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi j hj
      have ei : (q*v i+a)%8=1 := (mem_filter.mp hi).2
      have ej : (q*v j+a)%8=1 := (mem_filter.mp hj).2
      exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 8 q = 1 from cq.pow_left 3)
        (Nat.ModEq.add_right_cancel' a (ei.trans ej.symm))
  have low : (I.filter (fun i => ¬ P i)).card ≤ (n+1)/2 := by
    have ins (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) : i ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have even (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) :
        (q*v i+a)%4=0 := (square_residue (natural_hit r (ins i hi))).resolve_left
          (mem_filter.mp hi).2
    refine local_class_bound r (ih _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 4) ((even_width n).resolve_right (by omega)) _ ins ?_
      (fun _ _ => coprime_class r _ (cq.pow_left 2).symm (by decide))
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 4 q = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' a ((even i hi).trans (even j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega


theorem split_three (r : Rival n q a v) (ne : ¬3 ∣ q)
    (hu : 4 ≤ k) (hv : 4 ≤ n-k)
    (wu : pos n < 3*pos k) (wv : pos n < 9*pos (n-k))
    (ih : ∀ i, i = k ∨ i = n-k → Fixed i (Nat.lcm q 24)) : False := by
  let P (i : ℕ) := (q * v i + a) % 3 = 1
  let I := range (n+1)
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr ne
  have up : (I.filter P).card ≤ k := by
    refine local_class_bound r (ih _ (Or.inl rfl)) hu (by decide : 0 < 3) wu _ ?_ ?_
      (fun _ _ => coprime_class r _ cq.symm (by decide))
    · intro i hi
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi j hj
      have ei : (q*v i+a)%3=1 := (mem_filter.mp hi).2
      have ej : (q*v j+a)%3=1 := (mem_filter.mp hj).2
      exact Nat.ModEq.cancel_left_of_coprime cq (Nat.ModEq.add_right_cancel' a (ei.trans ej.symm))
  have low : (I.filter (fun i => ¬ P i)).card ≤ n-k := by
    have ins (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) : i ≤ n :=
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have zero (i : ℕ) (hi : i ∈ I.filter (fun i => ¬ P i)) :
        (q*v i+a)%9=0 := (square_three (natural_hit r (ins i hi))).resolve_left
          (mem_filter.mp hi).2
    refine local_class_bound r (ih _ (Or.inr rfl)) hv (by decide : 0 < 9) wv _ ins ?_
      (fun i hi => zero_class r (zero i hi))
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 9 q = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' a ((zero i hi).trans (zero j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega


theorem descend {Q A : ℤ} (r : Rival n Q A v) :
    ∃ (j b : ℕ) (w : ℕ → ℕ), j ≤ n ∧ 12 ≤ j ∧ j < 219 ∧
      Rival j (Nat.lcm Q.natAbs 24) b w := by
  induction n using Nat.strong_induction_on generalizing Q A v with
  | h n ih =>
    by_cases small : n < 12
    · exact (base n r.many small r).elim
    by_cases large : 219 ≤ n
    · exact (excludes large r).elim
    have hq : (Q.natAbs:ℤ) = Q := Int.natAbs_of_nonneg (by have := r.step; omega)
    have ha : (A.natAbs:ℤ) = A := Int.natAbs_of_nonneg (by have := r.positive; omega)
    have nr : Rival n Q.natAbs A.natAbs v := by rwa [hq,ha]
    by_contra fail
    have prior (j : ℕ) (hj : j < n) : Fixed j (Nat.lcm Q.natAbs 24) := by
      intro b he q a u eq t
      obtain ⟨k,c,w,le,lo,hi,z⟩ := ih j hj t
      rw [eq,he] at z
      exact fail ⟨k,c,w,by omega,lo,hi,z⟩
    by_cases dv : 2 ∣ Q.natAbs
    · obtain ⟨s,w,hs,es,t⟩ := even nr dv
      by_cases ds : 3 ∣ s
      · have he : Nat.lcm s 24 = s :=
          Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl (by omega)) (Nat.dvd_lcm_left _ _)
        rw [←hs,he] at fail
        exact fail ⟨n,A.natAbs,w,le_rfl,by omega,by omega,t⟩
      have wid := three_width ⟨n,by omega⟩ (show 12 ≤ n by omega)
      apply split_three t ds (k:=5*n/8) (by omega) (by omega) wid.1 wid.2
      intro j hj
      rw [hs]
      exact prior _ (by omega)
    exact local_no_odd nr (by omega) (fun j _ hj => prior j hj) (Nat.odd_iff.mpr (by omega))

end Rudin.Span.Exact
