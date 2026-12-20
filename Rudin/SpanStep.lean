/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanLarge
public import Rudin.Normalized

@[expose] public section


/-! Localize the odd-step descent at multiples of the original
primitive step. This makes an absolute step bound apply to individual
progressions even while the finite enumeration is unfinished. -/
namespace Rudin.Span
open RudinABC Finset

def Clear (n d : ℕ) : Prop :=
  ∀ ⦃Q A : ℤ⦄ ⦃v : ℕ → ℕ⦄, Q.natAbs = d → Rival n Q A v → False

section
variable {n N : ℕ} {a q : ℤ}

theorem local_rigidity (h : Clear n (effectiveStep q a)) (hn : 4 ≤ n)
    {N : ℕ} (hN : N ≤ pos n + 1) (hq : 0 < q) (hc : n < QZ N q a) :
    N = pos n + 1 ∧ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  obtain ⟨s,w,hl,c⟩ := extract hc
  obtain ⟨b,g,Q,A,u,hb,hg,hQ,he,hcop,cu,hq',ha',hw⟩ := c.compress_step hq
  have hw' := hw n le_rfl
  have hlt : u n ≤ g * u n := Nat.le_mul_of_pos_left _ hg
  have hm : u n ≤ pos n := by omega
  rw [effectiveStep_shift] at he
  rw [he] at h
  obtain ⟨hQ24,hA1,hu⟩ := primitive_rigidity (fun r => h rfl r) hn cu hQ hcop hm
  subst Q A
  have hu0 : 0 < u n := by
    rw [hu,← pos_zero]
    exact pos_strict (by omega)
  have hg1 : g = 1 := by
    have h : g*u n ≤ 1*u n := by omega
    have := Nat.le_of_mul_le_mul_right h hu0
    omega
  subst g
  simp only [one_mul,mul_one,Nat.cast_one] at hw' hq' ha'
  have hs : s = 0 := by omega
  simp only [hs,Nat.cast_zero,mul_zero,zero_add] at ha'
  exact ⟨by omega,b,hb,hq',ha'⟩

theorem local_bound (hN : 6 ≤ N) (hq : 0 < q)
    (h : Clear (QZ N 24 1) (effectiveStep q a)) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! hbad
  have := (local_rigidity h hk (Nat.le_succ_of_le hl) hq hbad).1
  omega

theorem local_scales (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : Clear (QZ N 24 1-1) (effectiveStep q a)) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
    rw [reference_count,Nat.add_sub_cancel] at h
    rw [reference_count] at he
    exact (local_rigidity h hi le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb


end

variable {n q a k d : ℕ} {v : ℕ → ℕ}

theorem preserves (r : Rival n q a v) (d t : ℕ) :
    q ∣ effectiveStep ((q:ℤ)*d) ((q:ℤ)*t+a) := by
  let A := (q:ℤ)*t+a
  let Q := (q:ℤ)*d
  have hc : IsCoprime A (q:ℤ) := by
    obtain ⟨x,y,hxy⟩ := r.primitive
    exact ⟨x,y-x*t,by unfold A; linarith⟩
  have co : q.Coprime A.natAbs := by
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hc.symm
  have h : q.Coprime (Int.gcd A Q) := co.of_dvd_right (Nat.gcd_dvd_left _ _)
  apply h.dvd_of_dvd_mul_left
  change q ∣ Int.gcd A Q * (Q.natAbs / Int.gcd A Q)
  rw [Nat.mul_div_cancel' (show Int.gcd A Q ∣ Q.natAbs from Nat.gcd_dvd_right _ _)]
  rw [show Q = (q:ℤ)*d by rfl, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_right _ _

theorem local_class_bound (r : Rival n q a v) (hs : ∀ b, q ∣ b → Clear k b) (hk : 4 ≤ k)
    (hd : 0 < d) (width : pos n < d * pos k)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i ≤ n)
    (same : ∀ i ∈ S, ∀ j ∈ S, v i % d = v j % d) : S.card ≤ k := by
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
  have he := (local_rigidity (q:=Q) (a:=A) (hs _ (preserves r d (v j % d))) hk (N:=pos k) (by omega) hq (h.trans_le H)).1
  omega

theorem local_no_odd (r : Rival n q a v) (hn : 8 ≤ n)
    (ih : ∀ k, 4 ≤ k → k < n → ∀ b, q ∣ b → Clear k b) (odd : Odd q) : False := by
  let P (i : ℕ) := (q * v i + a) % 8 = 1
  let I := range (n+1)
  have cq := Nat.coprime_two_left.mpr odd
  have up : (I.filter P).card ≤ n/2 := by
    refine local_class_bound r (ih _ (by omega) (by omega)) (by omega)
      (by decide : 0 < 8) (odd_width hn) _ ?_ ?_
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
    intro i hi j hj
    exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 4 q = 1 from cq.pow_left 2)
      (Nat.ModEq.add_right_cancel' a ((even i hi).trans (even j hj).symm))
  have sum := card_filter_add_card_filter_not (s:=I) P
  rw [show I.card = n+1 from card_range _] at sum
  omega


set_option exponentiation.threshold 1000 in
theorem short_step (r : Rival n q a v) (dv : 8 ∣ q) (lo : 12 ≤ n) (hi : n < 219) :
    q < 10^954 ∧ (n < 28 → q ≤ 10^660) ∧ (21 ≤ n → 4*10^23 ≤ q ∧ 18 ≤ q.primeFactors.card) := by
  let z (i : Fin (n+1)) := v i.val
  have mono : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have th (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  have hq : 0 < q := by have := r.step; omega
  have ha : 0 < a := by have := r.positive; omega
  have neq : q ≠ 24 := by have := r.other; omega
  have cp := coprime r
  have odd := roots r dv
  have cap := RudinMean.averaged.sharp _ q a (by omega : 13 ≤ n+1)
    (by omega) hq ha cp z mono th odd
  refine ⟨Test.log_decimal hq (cap.trans (by norm_num)),first_cap r dv,?_⟩
  intro hl
  have rank := RudinMiddle.short _ q a (by omega : 22 ≤ n+1) (by omega)
    hq ha cp neq dv z mono th odd
  exact ⟨RudinWindow.step_of_support hq dv rank,rank⟩

/-- A rival at a fixed primitive step forces one at a multiple of that
step, with at most as many hits and the prescribed even orientation. -/
theorem descend_step {Q A : ℤ} (r : Rival n Q A v) :
    ∃ (k s b : ℕ) (u : ℕ → ℕ), k ≤ n ∧ 12 ≤ k ∧ k < 219 ∧
      Q.natAbs ∣ s ∧ 8 ∣ s ∧ Rival k s b u := by
  induction n using Nat.strong_induction_on generalizing Q A v with
  | h n ih =>
    by_cases small : n < 12
    · exact (base n r.many small r).elim
    by_cases large : 219 ≤ n
    · exact (excludes large r).elim
    have hq : (Q.natAbs:ℤ) = Q := Int.natAbs_of_nonneg (by have := r.step; omega)
    have ha : (A.natAbs:ℤ) = A := Int.natAbs_of_nonneg (by have := r.positive; omega)
    have nr : Rival n Q.natAbs A.natAbs v := by rwa [hq,ha]
    by_cases even : 2 ∣ Q.natAbs
    · by_cases d : 8 ∣ Q.natAbs
      · exact ⟨n,Q.natAbs,A.natAbs,v,le_rfl,by omega,by omega,dvd_refl _,d,nr⟩
      have nr' := double_step nr even d
      by_cases d' : 8 ∣ 2*Q.natAbs
      · exact ⟨n,_,_,_,le_rfl,by omega,by omega,dvd_mul_left _ _,d',nr'⟩
      exact ⟨n,2*(2*Q.natAbs),_,_,le_rfl,by omega,by omega,
        dvd_mul_of_dvd_right (dvd_mul_left _ _) _,by omega,double_step nr' (by omega) d'⟩
    by_contra fail
    apply local_no_odd nr (by omega) _ (Nat.odd_iff.mpr (by omega))
    intro j _ hj m hd q a u he t
    obtain ⟨k,s,b,w,lk,lo,hi,dv,es,rr⟩ := ih j hj t
    rw [he] at dv
    exact fail ⟨k,s,b,w,by omega,lo,hi,dvd_trans hd dv,es,rr⟩

end Rudin.Span
