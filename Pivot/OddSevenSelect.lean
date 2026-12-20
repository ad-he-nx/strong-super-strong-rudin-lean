module

public import Pivot.OddSevenCount

@[expose] public section

/-!
Recover odd positive roots in a selected layer. The common residue,
divisibility of the shifted start and ordering argument adapt the
FoldClass proof. The width and output here are specific to averaged PS3.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinWindow

namespace RudinOddSeven

theorem odd_form {A j : ℕ} (hit : IsSquare A) (dv : 4^j ∣ A)
    (nd : ¬ 4^(j+1) ∣ A) :
    ∃ x : ℕ, 0 < x ∧ Odd x ∧ A = 4^j*x^2 := by
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ hit
  have h : (2^j)^2 ∣ y^2 := by rw [two_four,← hy]; exact dv
  obtain ⟨x,hx⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
  have form : A = 4^j*x^2 := by rw [hy,hx,mul_pow,two_four]
  have unit : ¬ 2 ∣ x := by
    rintro ⟨u,hu⟩
    apply nd
    exact ⟨u^2,by rw [form,hu,mul_pow,pow_succ 4 j]; ring⟩
  have pos : 0 < x := Nat.pos_of_ne_zero fun e => unit (by rw [e]; exact dvd_zero 2)
  exact ⟨x,pos,Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr unit),form⟩

/-- Compression does not claim that the new marks exhaust the hits at
their step. PS3 only needs an increasing list in its strict window. -/
theorem compress {K q a d w : ℕ} (good : IsNontrivial q a)
    (n : Fin K → ℕ) (mono : StrictMono n) (thin : ∀ i, 8*n i < 3*K^2)
    (I : Finset (Fin K)) (count : 13 ≤ I.card) (density : K^2 ≤ d*I.card^2)
    (cp : d.Coprime q) (de : d = w*8) (wp : 0 < w)
    (form : ∀ i ∈ I, ∃ x : ℕ, 0 < x ∧ Odd x ∧ q*n i+a = w*x^2) :
    ∃ b : ℕ, 0 < b ∧ (8*q).Coprime b ∧ ∃ m : Fin I.card → ℕ,
      StrictMono m ∧ (∀ i, 8*m i < 3*I.card^2) ∧ OddHits (8*q) b m := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  let c := n j % d
  have residue (i : Fin K) (hi : i ∈ I) : q*n i+a ≡ w [MOD d] := by
    obtain ⟨x,_,xo,sq⟩ := form i hi
    have u : x^2 ≡ 1 [MOD 8] :=
      unit_square (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr xo))
    rw [sq,de]
    simpa only [mul_one] using u.mul_left' w
  have same (i : Fin K) (hi : i ∈ I) : n i % d = c := by
    have sum : q*n i+a ≡ q*n j+a [MOD d] :=
      (residue i hi).trans (residue j hj).symm
    exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' a sum)
  have base : w ∣ q*c+a := by
    have divisor : w ∣ (d*q)*(n j/d) := by
      rw [de,mul_assoc,mul_assoc]
      exact dvd_mul_right _ _
    apply (Nat.dvd_add_iff_right divisor).mpr
    rw [reindex (same j hj)]
    obtain ⟨x,_,_,sq⟩ := form j hj
    exact ⟨x^2,sq⟩
  obtain ⟨b,hb⟩ := base
  have pos : 0 < b := by
    have h := good.2.1
    by_contra! ne
    rw [show b=0 by omega,mul_zero] at hb
    omega
  have primitive : q.Coprime b := by
    have h := (Nat.coprime_mul_left_add_right q a c).mpr good.2.2.1
    rw [hb] at h
    exact (Nat.coprime_mul_iff_right.mp h).2
  have marks (i : Fin K) (hi : i ∈ I) :
      ∃ x : ℕ, 0 < x ∧ Odd x ∧ (8*q)*(n i/d)+b = x^2 := by
    obtain ⟨x,hx,xo,sq⟩ := form i hi
    rw [← reindex (same i hi) q a,hb,show d*q=w*(8*q) by rw [de,mul_assoc],
      mul_assoc w (8*q),← mul_add] at sq
    exact ⟨x,hx,xo,Nat.eq_of_mul_eq_mul_left wp sq⟩
  have unit : Nat.Coprime 8 b := by
    obtain ⟨x,_,xo,sq⟩ := marks j hj
    apply (Nat.coprime_mul_left_add_right 8 b (q*(n j/d))).mp
    rw [← mul_assoc,sq]
    exact ((Nat.coprime_two_left.mpr xo).pow_left 3).pow_right 2
  let h := I.orderEmbOfFin (show I.card = I.card from rfl)
  have inside (i : Fin I.card) : h i ∈ I := I.orderEmbOfFin_mem rfl i
  refine ⟨b,pos,Nat.coprime_mul_iff_left.mpr ⟨unit,primitive⟩,fun i => n (h i)/d,
    ?_,?_,fun i => marks _ (inside i)⟩
  · intro i j lt
    have v := mono (h.strictMono lt)
    have weak : n (h i)/d ≤ n (h j)/d := Nat.div_le_div_right v.le
    apply lt_of_le_of_ne weak
    intro eqn
    have x := Nat.mod_add_div (n (h i)) d
    have y := Nat.mod_add_div (n (h j)) d
    rw [same _ (inside i),eqn] at x
    rw [same _ (inside j)] at y
    exact v.ne (x.symm.trans y)
  · intro i
    have bound : 8*(d*(n (h i)/d)) < 3*K^2 :=
      (Nat.mul_le_mul_left 8 (Nat.mul_div_le _ _)).trans_lt (thin _)
    have strict : d*(8*(n (h i)/d)) < d*(3*I.card^2) := by
      rw [mul_left_comm d 8,mul_left_comm d 3]
      exact bound.trans_le (Nat.mul_le_mul_left 3 density)
    apply lt_of_not_ge
    intro bad
    exact strict.not_ge (Nat.mul_le_mul_left d bad)

theorem odd_packet {K q a : ℕ} (good : IsNontrivial q a) (odd : Odd q)
    (many : 220 ≤ K) (few : K ≤ 1999) (n : Fin K → ℕ)
    (mono : StrictMono n) (thin : ∀ i, 8*n i < 3*K^2)
    (hits : ∀ i, IsSquare (q*n i+a)) :
    ∃ z b : ℕ, 13 ≤ z ∧ z ≤ K ∧ 0 < b ∧ (8*q).Coprime b ∧
      ∃ m : Fin z → ℕ, StrictMono m ∧ (∀ i, 8*m i < 3*z^2) ∧ OddHits (8*q) b m := by
  let g : Fin K → ℕ := fun i => q*n i+a
  obtain ⟨j,_,count,density⟩ := select_size (tail:=(deep g 7).card)
    (fun j => (layer g j).card) many (layer_count g) (deep_bound (a:=a) few odd n mono thin)
  let I := layer g j
  have size : I.card ≤ K := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ I)
  have two := Nat.coprime_two_left.mpr odd
  have cp : Nat.Coprime (4^j*8) q :=
    Nat.coprime_mul_iff_left.mpr ⟨(two.pow_left 2).pow_left j,two.pow_left 3⟩
  have dens : K^2 ≤ (4^j*8)*I.card^2 := by
    rw [Nat.mul_comm (4^j) 8]
    exact density
  have form (i : Fin K) (hi : i ∈ I) :
      ∃ x : ℕ, 0 < x ∧ Odd x ∧ q*n i+a = 4^j*x^2 := by
    obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hi
    exact odd_form (j:=j) (hits i) (Finset.mem_filter.mp mem).2 nd
  obtain ⟨b,pos,co,rest⟩ := compress (w:=4^j) good n mono thin I count dens cp rfl
    (by positivity) form
  exact ⟨I.card,b,count,size,pos,co,rest⟩

end RudinOddSeven
