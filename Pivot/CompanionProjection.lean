module

public import Pivot.PrimeWords
public import Pivot.CompanionBands
public import Pivot.CompanionPrimes

@[expose] public section

/-!
Kravatskiy's heaviest projection with the companion's one-third split.
The full support is weighted by the logs of the prime powers in q.
-/
set_option autoImplicit false
noncomputable section
namespace RudinCompanion
open RudinShort

theorem heaviest (S : Finset ℕ) (w : ℕ → ℝ) {h : ℕ} (room : h ≤ S.card) :
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = h ∧
    (∀ V : Finset ℕ, V ⊆ S → V.card = h → (∑ p ∈ V, w p) ≤ ∑ p ∈ U, w p) ∧
    (h:ℝ)*(∑ p ∈ S, w p) ≤ (S.card:ℝ)*(∑ p ∈ U, w p) := by
  obtain ⟨T,subT,cT⟩ := Finset.exists_subset_card_eq room
  obtain ⟨U,mem,maximal⟩ := (S.powersetCard h).exists_max_image
    (fun V => ∑ p ∈ V, w p) ⟨T,Finset.mem_powersetCard.mpr ⟨subT,cT⟩⟩
  obtain ⟨sub,e⟩ := Finset.mem_powersetCard.mp mem
  refine ⟨U,sub,e,fun V s c => maximal V (Finset.mem_powersetCard.mpr ⟨s,c⟩),?_⟩
  have outside (p : ℕ) (hp : p ∈ S \ U) :
      (h:ℝ)*w p ≤ ∑ r ∈ U, w r := by
    rw [← e,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨sp,nu⟩ := Finset.mem_sdiff.mp hp
    have fresh : p ∉ U.erase r := fun he => nu ((Finset.erase_subset r U) he)
    have inside : insert p (U.erase r) ⊆ S :=
      Finset.insert_subset sp ((Finset.erase_subset _ _).trans sub)
    have card : (insert p (U.erase r)).card = h := by
      rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_add_one hr,e]
    have swap := maximal _ (Finset.mem_powersetCard.mpr ⟨inside,card⟩)
    rw [Finset.sum_insert fresh,← U.add_sum_erase w hr] at swap
    exact le_of_add_le_add_right swap
  have combined := Finset.sum_le_sum outside
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.sum_sdiff_eq_sub sub,
    Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),e] at combined
  linarith only [combined]

theorem upper_pair {K m h d N q a : ℕ} (r : Row K N q a)
    (b : Band K m h d) (width : 8*N < 3*K^2) {i j : Fin K} (lt : i < j) :
    r.chart.gram i j ≤ (3*(h:ℝ)+4)*Real.log 2 := by
  have length : 4*N ≤ 2^(3*h+4) := by
    calc
      _ ≤ 2*K^2 := by omega
      _ ≤ 2*(2^(m+1))^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b.top.le 2)
      _ = 2^(1+(m+1)*2) := by rw [pow_add (2:ℕ) 1 ((m+1)*2),pow_one,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have := b.split
        have := b.left
        omega)
  let z := 2*(r.x j-r.x i)
  have zpos : 0 < z := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (r.sorted lt))
  have span : z^2 ≤ q * 2^(3*h+4) := by
    unfold z
    nlinarith only [r.range_sq lt.le, Nat.mul_le_mul_left q length]
  have hq := r.step
  have cap := Real.log_le_log (by positivity : (0:ℝ) < (z:ℝ)^2)
    (show (z:ℝ)^2 ≤ (q:ℝ)*2^(3*h+4) by exact_mod_cast span)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at cap
  push_cast at cap
  have pay : Real.log (q:ℝ) + r.chart.gram i j ≤ 2*Real.log (z:ℝ) := r.log_plus lt
  linarith only [pay,cap]

theorem project {K m h d N q a : ℕ} (r : Row K N q a)
    (b : Band K m h d) (width : 8*N < 3*K^2)
    {U : Finset ℕ} (sub : U ⊆ q.primeFactors) (card : U.card = h) :
    ∃ t : ℕ, 2^d ≤ t ∧
      (t:ℝ) * ((∑ p ∈ U, weight q p) - (3*(h:ℝ)+4)*Real.log 2) ≤ r.chart.total := by
  classical
  have bound (i j : Fin K) (ne : i ≠ j) :
      r.chart.gram i j ≤ (3*(h:ℝ)+4)*Real.log 2 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact upper_pair r b width lt
    · rw [r.chart.symmetric]
      exact upper_pair r b width gt
  have room : Fintype.card (U → Bool)*(2^d-1) < Fintype.card (Fin K) := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin,card]
      using b.room
  obtain ⟨v,hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (r.chart.word U) room
  let I := Finset.univ.filter fun i => r.chart.word U i = v
  have giant : 2^d-1 < I.card := hv
  have size : 2^d ≤ I.card := by omega
  have fixed (p : ℕ) (hp : p ∈ U) : ∃ a : Bool, ∀ i ∈ I, r.chart.bit p i = a := by
    refine ⟨v ⟨p,hp⟩,?_⟩
    intro i hi
    exact congrFun (Finset.mem_filter.mp hi).2 ⟨p,hp⟩
  have nb : 0 ≤ (3*(h:ℝ)+4)*Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have raw := (r.chart.fixed_lower U I sub fixed).trans
    (matrix_upper I r.chart.gram nb r.chart.diagonal bound)
  have positive : (0:ℝ) < I.card := by exact_mod_cast (show 0 < I.card by omega)
  refine ⟨I.card,size,?_⟩
  change (I.card:ℝ)*((∑ p ∈ U, r.chart.w p) - (3*(h:ℝ)+4)*Real.log 2) ≤ _
  apply le_of_mul_le_mul_left _ positive
  nlinarith only [raw]

theorem contradiction {W P : ℝ} {h t s : ℕ}
    (seven : 7 ≤ h) (sixteen : 16 ≤ t) (pos : 0 ≤ P)
    (avg : (h:ℝ)*W ≤ (s:ℝ)*P)
    (cost : (t:ℝ)*(P - (3*(h:ℝ)+4)*Real.log 2) ≤ W)
    (a b : ℕ) (ratio : b*s ≤ a*(h*t))
    (margin : (b:ℝ)*((3*(h:ℝ)+4)*Real.log 2) < ((b:ℝ)-(a:ℝ))*P) :
    False := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have frac : (b:ℝ)*s ≤ (a:ℝ)*(h*t:ℝ) := by exact_mod_cast ratio
  have lhs := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left cost hp.le).trans avg) (Nat.cast_nonneg (α:=ℝ) b)
  have rhs := mul_le_mul_of_nonneg_right frac pos
  have gt := mul_lt_mul_of_pos_left margin (mul_pos hp tp)
  nlinarith only [lhs,rhs,gt]

theorem projection_impossible {K m h d N q a : ℕ} (r : Row K N q a)
    (b : Band K m h d) (width : 8*N < 3*K^2)
    (many : m ≤ q.primeFactors.card) (few : 15*q.primeFactors.card < 6*h*d^2) :
    False := by
  have side := b.side
  have split := b.split
  have seven := b.seven
  have room : h ≤ q.primeFactors.card := by omega
  obtain ⟨U,sub,card,largest,avg⟩ := heaviest _ (weight q) room
  obtain ⟨t,giant,cost⟩ := project r b width sub card
  have sixteen : 16 ≤ t :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) side).trans giant
  have pos : 0 ≤ ∑ p ∈ U, weight q p := Finset.sum_nonneg
    fun p hp => weight_nonneg (sub hp)
  have c : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ h by exact_mod_cast seven) c.le
  have hit := contradiction (s := q.primeFactors.card) seven sixteen pos avg cost
  by_cases short : q.primeFactors.card ≤ h+8
  · obtain ⟨V,s,e,lo⟩ := first_floor (show h+4 ≤ q.primeFactors.card by omega)
    apply hit 15 112
    · nlinarith only [short,seven,Nat.mul_le_mul_left h sixteen]
    · norm_num only [Nat.cast_ofNat]
      linarith only [hc,c,lo.trans (largest V s e)]
  by_cases medium : q.primeFactors.card ≤ h+17
  · obtain ⟨V,s,e,lo⟩ := second_floor (show h+9 ≤ q.primeFactors.card by omega)
    apply hit 3 14
    · nlinarith only [medium,seven,Nat.mul_le_mul_left h sixteen]
    · norm_num only [Nat.cast_ofNat]
      linarith only [hc,c,lo.trans (largest V s e)]
  · obtain ⟨V,s,e,lo⟩ := third_floor (show h+18 ≤ q.primeFactors.card by omega)
    apply hit 2 5
    · nlinarith only [few,Nat.mul_le_mul_left h ((square_dominated side).trans giant)]
    · norm_num only [Nat.cast_ofNat]
      linarith only [hc,c,lo.trans (largest V s e)]

end RudinCompanion
