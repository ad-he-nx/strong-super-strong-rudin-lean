module

public import Pivot.MiddlePacket

@[expose] public section

/-! Counting one class up to reversal. An oriented pair of
residue classes gives a product bound for the extreme roots. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort

theorem spaced {K T m M : ℕ} {x : Fin K → ℕ} (mono : StrictMono x)
    (tp : 0 < T) (I : Finset (Fin K)) (low : ∀ i ∈ I, m ≤ x i)
    (high : ∀ i ∈ I, x i ≤ M)
    (div : ∀ i ∈ I, ∀ j ∈ I, i < j → T ∣ x j-x i) : I.card*T ≤ M-m+T := by
  let f (i : Fin K) := (x i-m)/T
  have inc (i : Fin K) (hi : i ∈ I) (j : Fin K) (hj : j ∈ I) (lt : i<j) : f i ≠ f j := by
    intro e
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt (mono lt)) (div i hi j hj lt)
    have a := Nat.mod_add_div (x i-m) T
    have b := Nat.mod_add_div (x j-m) T
    unfold f at e
    rw [e] at a
    have := low i hi
    have := Nat.mod_lt (x j-m) tp
    omega
  have card : I.card ≤ (Finset.range ((M-m)/T+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.sub_le_sub_right (high i hi) _)))
    · intro i hi j hj e
      exact le_antisymm (le_of_not_gt (fun h => inc j hj i hi h e.symm))
        (le_of_not_gt (fun h => inc i hi j hj h e))
  rw [Finset.card_range] at card
  have up := Nat.mul_le_mul_right T card
  rw [Nat.add_mul,one_mul] at up
  have := Nat.div_mul_le_self (M-m) T
  omega

theorem opposites {K T m M : ℕ} {x : Fin K → ℕ} (mono : StrictMono x)
    (tp : 0 < T) (mp : 0 < m) (I : Finset (Fin K)) (high : ∀ i ∈ I, x i ≤ M)
    (div : ∀ i ∈ I, T ∣ x i+m) : I.card*T ≤ M+m := by
  let f (i : Fin K) := (x i+m)/T-1
  have pos (i : Fin K) (hi : i ∈ I) : 0 < (x i+m)/T :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (div i hi)) tp
  have card : I.card ≤ (Finset.range ((M+m)/T)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_range.mpr
      have a : (x i+m)/T ≤ (M+m)/T := Nat.div_le_div_right (Nat.add_le_add_right (high i hi) m)
      have := pos i hi
      unfold f
      omega
    · intro i hi j hj e
      have hi' := pos i hi
      have hj' := pos j hj
      unfold f at e
      have eq : (x i+m)/T = (x j+m)/T := by omega
      have p := Nat.mul_div_cancel' (div i hi)
      rw [eq,Nat.mul_div_cancel' (div j hj)] at p
      exact mono.injective (Nat.add_right_cancel p.symm)
  rw [Finset.card_range] at card
  exact (Nat.mul_le_mul_right T card).trans (Nat.div_mul_le_self _ _)

theorem interval_product {A B T k : ℕ} (both : k*T ≤ A+B+T)
    (narrow : k*T ≤ A+A+2*T) (ab : A ≤ B) (two : 2 ≤ k) :
    T^2*k*(k-2) ≤ 4*A*B := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le two
  rw [Nat.add_sub_cancel_left]
  have x : z*T ≤ 2*A := by linarith only [narrow]
  rcases le_total g T with small|large
  · have y : (z+1)*T ≤ A+(A+g) := by linarith only [both]
    linarith only [Nat.pow_le_pow_left y 2,Nat.pow_le_pow_left small 2]
  · have y : (2+z)*T ≤ 2*(A+g) := by linarith only [x,large]
    linarith only [Nat.mul_le_mul x y]

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

theorem spacing {T : ℕ} (tp : 0 < T) {I : Finset (Fin K)} (two : 2 ≤ I.card)
    (e : Fin K → Bool)
    (same : ∀ i ∈ I, ∀ j ∈ I, e i=e j → T ∣ r.x j-r.x i)
    (diff : ∀ i ∈ I, ∀ j ∈ I, e i≠e j → T ∣ r.x j+r.x i) :
    T^2*I.card*(I.card-2) < 6*R*K^2 := by
  obtain ⟨z,hz,low⟩ := I.exists_min_image r.x (Finset.card_pos.mp (by omega))
  let m := r.x z
  let M := r.x r.hi
  let P (i : Fin K) := e i = e z
  let A := I.filter P
  let B := I.filter fun i => ¬ P i
  have count : A.card + B.card = I.card := I.card_filter_add_card_filter_not P
  have high (i : Fin K) : r.x i ≤ M := r.sorted.monotone (r.above i)
  have one : A.card*T ≤ M-m+T := by
    apply spaced r.sorted tp A
    · exact fun i hi => low i (Finset.mem_filter.mp hi).1
    · exact fun i _ => high i
    intro i hi j hj _
    obtain ⟨a1,a2⟩ := Finset.mem_filter.mp hi
    obtain ⟨b1,b2⟩ := Finset.mem_filter.mp hj
    exact same i a1 j b1 (Eq.trans a2 (Eq.symm b2))
  have other : B.card*T ≤ M-m+T := by
    apply spaced r.sorted tp B
    · exact fun i hi => low i (Finset.mem_filter.mp hi).1
    · exact fun i _ => high i
    intro i hi j hj _
    obtain ⟨a1,a2⟩ := Finset.mem_filter.mp hi
    obtain ⟨b1,b2⟩ := Finset.mem_filter.mp hj
    exact same i a1 j b1
      ((show ∀ x y z : Bool, x ≠ z → y ≠ z → x=y by decide) _ _ _ a2 b2)
  have sum : B.card*T ≤ M+m := by
    apply opposites r.sorted tp (r.positive z) B (fun i _ => high i)
    intro i hi
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
    exact diff z hz i mem (Ne.symm h)
  have comb : I.card*T = A.card*T+B.card*T := by rw [←Nat.add_mul,count]
  have bound := interval_product (A:=M-m) (B:=M+m) (T:=T) (k:=I.card)
    (by omega) (by omega) (by omega) two
  have eq : (M-m)*(M+m) = 4*R*(r.n r.hi-r.n z) := r.pair (r.above z)
  have thin : 8*(r.n r.hi-r.n z) < 3*K^2 := by have := r.thin r.hi; omega
  linarith only [bound,eq,Nat.mul_lt_mul_of_pos_left thin r.pos]

include r
theorem packet_span (U : Finset ℕ) (sub : U ⊆ R.primeFactors)
    {m T k : ℕ} (size : m=2^(U.card-1)) (period : T=2*∏ p ∈ U, pp R p)
    (non : 0 < U.card) (minimum : 2 ≤ k) (room : m*(k-1)<K) :
    T^2*(k-2) < 6*R*m^2*k := by
  have kpos : 0<K := by omega
  obtain ⟨e,I,econ,fixed⟩ := Chart.paired r.chart kpos U non
  rw [←size] at econ
  have many : k ≤ I.card := le_of_not_gt fun h => room.not_ge
    (econ.trans (Nat.mul_le_mul_left m (show I.card≤k-1 by omega)))
  have tp : 0<T := by
    rw [period]
    exact Nat.mul_pos (by decide) (Finset.prod_pos (fun _ hp => pp_pos (sub hp)))
  have spacing : T^2*I.card*(I.card-2) < 6*R*K^2 := by
    rw [period] at tp ⊢
    apply r.spacing tp (minimum.trans many) e
    · intro i hi j hj eq
      refine halved U sub (odd_minus (r.odd _) (r.odd _)) ?_
      intro p hp
      exact r.agree (sub hp) ((Chart.matching _ fixed hi hj hp).mpr eq)
    · intro i hi j hj ne
      refine halved U sub (odd_plus (r.odd _) (r.odd _)) ?_
      intro p hp
      exact r.differ (sub hp) ((Chart.matching _ fixed hi hj hp).not.mpr ne)
  have bound := spacing.trans_le (Nat.mul_le_mul_left (6*R) (Nat.pow_le_pow_left econ 2))
  have reduced : T^2*(I.card-2) < 6*R*m^2*I.card := by
    by_contra! ge
    linarith only [bound,Nat.mul_le_mul_right I.card ge]
  by_contra! ge
  have up := Nat.mul_lt_mul_of_pos_right reduced (show 0<k by omega)
  have co : (k-2)*I.card ≤ (I.card-2)*k := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm I.card k]
    omega
  linarith only [up,Nat.mul_le_mul_right I.card ge,Nat.mul_le_mul_left (T^2) co]

end Marks
end RudinMiddle
