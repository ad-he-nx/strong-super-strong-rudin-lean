module

public import Pivot.MiddleSpacing
public import Pivot.OddMiddleBudget

@[expose] public section

/-! The PT5 packet spacing argument, using even roots. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort
open RudinMiddle hiding Marks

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
      refine halved U sub (Nat.dvd_sub (r.even _) (r.even _)) ?_
      intro p hp
      exact r.agree (sub hp) ((Chart.matching _ fixed hi hj hp).mpr eq)
    · intro i hi j hj ne
      refine halved U sub (dvd_add (r.even _) (r.even _)) ?_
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

end RudinOddMiddle
