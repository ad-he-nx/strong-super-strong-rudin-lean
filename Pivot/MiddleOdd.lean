module

public import Pivot.MiddlePacket

@[expose] public section

/-! Each column outside the fixed set contributes at least its weight
on any packet of odd cardinality. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort

theorem val_sum {K : ℕ} (d : RudinShort.Chart K)
    (I : Finset (Fin K)) (odd : Odd I.card) (p : ℕ) :
    1 ≤ (∑ i ∈ I, d.sign p i)^2 := by
  let S := I.filter fun i => d.bit p i = true
  have eq : (∑ i ∈ I, d.sign p i) = 2*(S.card:ℝ)-(I.card:ℝ) := by
    calc
      _ = ∑ i ∈ I, ((if d.bit p i = true then (2:ℝ) else 0)-1) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold RudinShort.Chart.sign val
        cases h : d.bit p i <;> norm_num
      _ = _ := by
        unfold S
        rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
        ring
  rw [eq]
  obtain ⟨k,hk⟩ := odd
  by_cases small : 2*S.card ≤ I.card
  · have e : 2*(S.card:ℝ)+1 ≤ I.card := by
      exact_mod_cast (show 2*S.card+1 ≤ I.card by omega)
    have h : (1:ℝ) ≤ (I.card:ℝ)-2*S.card := by linarith only [e]
    linarith only [pow_le_pow_left₀ (by norm_num) h 2]
  · have e : (I.card:ℝ)+1 ≤ 2*(S.card:ℝ) := by
      exact_mod_cast (show I.card+1 ≤ 2*S.card by omega)
    have h : (1:ℝ) ≤ 2*S.card-(I.card:ℝ) := by linarith only [e]
    linarith only [pow_le_pow_left₀ (by norm_num) h 2]

theorem fixed_odd {K : ℕ} (d : RudinShort.Chart K)
    {I : Finset (Fin K)} {U : Finset ℕ} (odd : Odd I.card)
    (sub : U ⊆ d.S) (fix : Chart.Fixed d U I) :
    d.total + ((I.card:ℝ)^2-1)*(∑ p ∈ U, d.w p) ≤
      ∑ i ∈ I, ∑ j ∈ I, d.gram i j := by
  rw [d.first,Finset.mul_sum]
  unfold RudinShort.Chart.total
  have split : d.S.filter (· ∈ U) = U := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [← split,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases mem : p ∈ U
  · obtain ⟨b,hb⟩ := fix p mem
    have eq : (∑ i ∈ I, d.sign p i) = (I.card:ℝ) * val b := by
      rw [←nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => congrArg val (hb i hi)
    rw [ite_eq_left mem,eq,mul_pow,show val b ^ 2 = 1 by rw [sq,val_mul]]
    exact le_of_eq (by ring)
  · rw [ite_eq_right mem,add_zero]
    exact le_mul_of_one_le_right (d.pos p hp) (val_sum d I odd p)

theorem turn_val {K : ℕ} (d : RudinShort.Chart K) (e : Fin K → Bool) (p : ℕ) (i : Fin K) :
    (Chart.turn d e).sign p i = d.sign p i * val (e i) := by
  simp only [RudinShort.Chart.sign,Chart.turn]
  cases h : d.bit p i <;> cases g : e i <;> norm_num [val]

theorem turn_gram {K : ℕ} (d : RudinShort.Chart K) (e : Fin K → Bool) (i j : Fin K) :
    (Chart.turn d e).gram i j = if e i=e j then d.gram i j else -d.gram i j := by
  unfold RudinShort.Chart.gram
  simp_rw [turn_val]
  change (∑ p ∈ d.S, d.w p * (d.sign p i * val (e i)) * (d.sign p j * val (e j))) = _
  by_cases b : e i=e j
  · rw [ite_eq_left b,b]
    apply Finset.sum_congr rfl
    intro p _
    cases g : e j <;> norm_num [val]
  · rw [ite_eq_right b,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases g : e j <;> cases f : e i <;> simp [g,f,val] at b ⊢

end RudinMiddle
