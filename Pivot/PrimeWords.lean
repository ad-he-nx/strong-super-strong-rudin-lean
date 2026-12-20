module

public import Pivot.PrimeCenter
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-! Full sign words, spacing and a single restricted class. -/

set_option autoImplicit false
noncomputable section
namespace RudinShort

namespace Chart
variable {K : ℕ} (d : Chart K)

def word (U : Finset ℕ) (i : Fin K) : U → Bool := fun p => d.bit p.val i

theorem fiber (U : Finset ℕ) (room : 2^U.card * 8192 ≤ K) :
    ∃ I : Finset (Fin K), 8192 ≤ I.card ∧
      ∀ p ∈ U, ∃ b : Bool, ∀ i ∈ I, d.bit p i = b := by
  classical
  have hn : Fintype.card (U → Bool) * 8192 ≤ Fintype.card (Fin K) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] using room
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (d.word U) hn
  refine ⟨Finset.univ.filter (fun i => d.word U i = b), hb, ?_⟩
  intro p hp
  refine ⟨b ⟨p,hp⟩, ?_⟩
  intro i hi
  exact congrFun (Finset.mem_filter.mp hi).2 ⟨p,hp⟩

end Chart

/-- If twice the number of words is at most K then at least two
height buckets occur. The square of their combined span is too large. -/
theorem spacing {q R K d : ℕ} (hq : 0 < q) (hk : 0 < K)
    (high : 16*R^2 < q) (short : d^2 ≤ 4*q*K^2)
    (count : K ≤ R * (d/q+1)) : K < 2*R := by
  apply lt_of_not_ge
  intro low
  let t := d/q
  change K ≤ R*(t+1) at count
  have tall : K ≤ 2*R*t := by nlinarith only [low,count]
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,mul_zero] at tall
    exact hk.not_ge tall
  have pay : q*t ≤ d := Nat.mul_div_le d q
  have le : (q*t)^2 ≤ 4*q*(2*R*t)^2 :=
    (Nat.pow_le_pow_left pay 2).trans
      (short.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tall 2)))
  have gt := Nat.mul_lt_mul_of_pos_right high (show 0 < q*t^2 by positivity)
  nlinarith only [le,gt]

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

def height (i : Fin K) : ℕ := 2*(r.x i-r.x r.lo)
def buckets := r.height r.hi / q + 1

def tag (i : Fin K) : Fin r.buckets :=
  ⟨r.height i/q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left 2
    (Nat.sub_le_sub_right (r.sorted.monotone (r.above i)) (r.x r.lo))))⟩

def code (i : Fin K) : (q.primeFactors → Bool) × Fin r.buckets :=
  (r.chart.word q.primeFactors i, r.tag i)

theorem separate {i j : Fin K} (lt : i < j) : r.code i ≠ r.code j := by
  intro eqn
  have eqw : r.chart.word q.primeFactors i = r.chart.word q.primeFactors j :=
    congrArg Prod.fst eqn
  have eft : r.height i/q = r.height j/q :=
    congrArg Fin.val (congrArg Prod.snd eqn)
  have dvd := r.full_word (i:=i) (j:=j) (fun p hp => congrFun eqw ⟨p,hp⟩)
  have pos := Nat.sub_pos_of_lt (r.sorted lt)
  have step := Nat.le_of_dvd (show 0 < 2*(r.x j-r.x i) by positivity) dvd
  have add : r.height i + q ≤ r.height j := by
    have start := r.sorted.monotone (r.below i)
    unfold height
    omega
  have jump := Nat.div_le_div_right (c:=q) add
  rw [Nat.add_div_right _ r.step] at jump
  omega

theorem unique : Function.Injective r.code := by
  intro i j same
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact r.separate h same
  · exact r.separate h same.symm

include r in
theorem enough_primes {m : ℕ} (dyad : 2^m ≤ K) (big : 7100 < Real.log (q:ℝ)) :
    m ≤ q.primeFactors.card := by
  have count := Fintype.card_le_of_injective _ r.unique
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe] at count
  have short : r.height r.hi ^ 2 ≤ 4*q*K^2 := by
    have le := (r.range_sq (r.below r.hi)).trans (Nat.mul_le_mul_left _ r.width)
    unfold height
    nlinarith only [le]
  have few := spacing r.step (lt_of_lt_of_le (by decide : 0 < 2000) r.many)
    (period_large r.step big) short count
  by_contra bad
  have e := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show q.primeFactors.card + 1 ≤ m by omega)).trans dyad
  rw [pow_succ'] at e
  exact few.not_ge e

include r in
theorem projected {m : ℕ} (hm : 67 ≤ m) (dyad : 2^m ≤ K)
    (top : K < 2^(m+1)) (big : 7100 < Real.log (q:ℝ))
    (cap : Real.log (q:ℝ) ≤ 700*(m:ℝ)) : False := by
  have count := r.enough_primes dyad big
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq
    (show m-13 ≤ q.primeFactors.card by omega)
  have room : 2^U.card * 8192 ≤ K := by
    rw [card,show (8192:ℕ)=2^13 by decide,← pow_add,Nat.sub_add_cancel (by omega : 13 ≤ m)]
    exact dyad
  obtain ⟨I,ht,fixed⟩ := r.chart.fiber U room
  have off (i j : Fin K) (ne : i ≠ j) : r.chart.gram i j ≤ budget m :=
    (le_add_of_nonneg_right (shift_nonneg r.step r.length_pos)).trans (r.off top i j ne).2
  have pay := r.chart.projection U I sub fixed ht (budget_nonneg m) off
  rw [r.total] at pay
  change 8192*((∑ p ∈ U, weight q p) - budget m) ≤ Real.log (q:ℝ) at pay
  have lo := weight_min U sub
  have c : (U.card:ℝ) = (m:ℝ) - 13 := by
    rw [card, Nat.cast_sub (by omega : 13 ≤ m), Nat.cast_ofNat]
  have em : (67:ℝ) ≤ m := by exact_mod_cast hm
  unfold budget at pay
  linarith only [pay,lo,c,em,cap]

include r in
theorem moderate {m : ℕ} (hm : m ≤ 66) (top : K < 2^(m+1))
    (big : 7100 < Real.log (q:ℝ)) (cap : Real.log (q:ℝ) ≤ 4*((K:ℝ)-1)) : False := by
  have kpos := lt_of_lt_of_le (by decide : 0 < 2000) r.many
  have u := r.chart.centered kpos (shift_nonneg r.step r.length_pos)
    (r.total.trans_le cap) (r.off top)
  have v : 6*r.chart.total ≤ r.chart.squares + 4608 := weight_sq_min q
  rw [r.total] at u v
  have b : budget m ≤ 96 := by
    have em : (m:ℝ) ≤ 66 := by exact_mod_cast hm
    unfold budget
    linarith only [em]
  have s := sq_le_sq' (by linarith only [budget_nonneg m] : -(96:ℝ) ≤ budget m) b
  linarith only [s,u,v,big]

end Row
end RudinShort
