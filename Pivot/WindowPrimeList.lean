module

public import Pivot.WindowHypotheses

@[expose] public section

/-!
Finite prime floors. Reuse PT3's slab and weighted replacement argument.
The determinant comparison needs only a set of K−15 distinct odd primes,
without ordering or an assumption on how the primes were chosen.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture RudinCompanion RudinShort

/-- Kravatskiy's prime theorem, restricted to the relevant orientation.
The input is a count of distinct prime divisors of the actual step. -/
def Support : Prop :=
  ∀ N q a : ℕ, 0 < N → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    22 ≤ Q N q a → 8*(N-1) ≤ 3*(Q N q a)^2 → Q N q a - 4 ≤ q.primeFactors.card

theorem primorial {r : ℕ} (pos : 0 < r) (count : 18 ≤ r.primeFactors.card) :
    10^23 ≤ r := by
  have prod : 10^23 ≤ ∏ p ∈ slab 0 64, p := by decide
  have lower := replacement (q:=r) (A:=0) (B:=64) (U:=r.primeFactors)
    (by decide) (Finset.Subset.refl _) (fun _ _ => Nat.zero_le _)
  rw [count64,all_weights pos] at lower
  have partialBound : Real.log ((∏ p ∈ slab 0 64, p : ℕ):ℝ) ≤ Real.log (r:ℝ) := by
    apply le_trans _ lower
    apply le_add_of_nonneg_left
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast count))
      (Real.log_nonneg (by norm_num))
  have aux := Real.log_le_log (by positivity : (0:ℝ)<10^23)
    (show (10:ℝ)^23 ≤ ((∏ p ∈ slab 0 64, p : ℕ):ℝ) by exact_mod_cast prod)
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp (aux.trans partialBound)

theorem step_of_support {q : ℕ} (hq : 0 < q) (dv : 8 ∣ q)
    (count : 18 ≤ q.primeFactors.card) : 4*10^23 ≤ q := by
  obtain ⟨r,rfl⟩ := dv
  have pos : 0 < 2*r := by omega
  have sub := Nat.primeFactors_mono (show 8*r ∣ (2*r)^3 from ⟨r^2,by ring⟩)
    (show (2*r)^3 ≠ 0 by positivity)
  rw [Nat.primeFactors_pow (2*r) (by decide : 3 ≠ 0)] at sub
  have bound := primorial pos (count.trans (Finset.card_le_card sub))
  exact (Nat.mul_le_mul_left 4 bound).trans_eq (by ring)

theorem Support.lower (h : Support) : Lower := by
  intro N q a len hq ha cop ne dv large span
  have count : 18 ≤ q.primeFactors.card := by
    have := h N q a len hq ha cop ne dv large span
    omega
  exact step_of_support hq dv count

/-!
Use a superset of the odd primes. Checking the necessary residues only
avoids a large single reduction through the primality decider. Each
interval has at most 32 entries. The aggregate needs only addition,
multiplication and an interval split.
-/
def wheel : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

def strip (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun p => p ∈ wheel ∨ ∀ d ∈ wheel, ¬ d ∣ p

theorem strip_prime {a b p : ℕ} (lo : a ≤ p) (hi : p < b) (prime : p.Prime) :
    p ∈ strip a b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,?_⟩
  by_cases mem : p ∈ wheel
  · exact Or.inl mem
  refine Or.inr ?_
  intro d hd dv
  have pd : d.Prime := (show ∀ d ∈ wheel, d.Prime by decide) d hd
  exact mem (((Nat.prime_dvd_prime_iff_eq pd prime).mp dv) ▸ hd)

theorem strip_range {a b p : ℕ} (mem : p ∈ strip a b) : a ≤ p ∧ p < b :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1

def Block (a b k v : ℕ) : Prop :=
  (strip a b).card = k ∧ (∏ p ∈ strip a b, p) = v

theorem Block.join {a b c j k u v : ℕ} (l : Block a b j u) (r : Block b c k v)
    (ab : a ≤ b) (bc : b ≤ c) : Block a c (j+k) (u*v) := by
  have split : strip a c = strip a b ∪ strip b c := by
    ext p
    simp only [strip,Finset.mem_filter,Finset.mem_Ico,Finset.mem_union]
    constructor
    · rintro ⟨⟨lo,hi⟩,h⟩
      rcases lt_or_ge p b with small|big
      · exact Or.inl ⟨⟨lo,small⟩,h⟩
      · exact Or.inr ⟨⟨big,hi⟩,h⟩
    · rintro (⟨⟨lo,hi⟩,h⟩|⟨⟨lo,hi⟩,h⟩)
      · exact ⟨⟨lo,hi.trans_le bc⟩,h⟩
      · exact ⟨⟨ab.trans lo,hi⟩,h⟩
  have dis : Disjoint (strip a b) (strip b c) :=
    Finset.disjoint_left.mpr fun _ x y => (strip_range x).2.not_ge (strip_range y).1
  unfold Block
  rw [split,Finset.card_union_of_disjoint dis,Finset.prod_union dis,l.1,r.1,l.2,r.2]
  exact ⟨rfl,rfl⟩

theorem b3 : Block 3 35 10 100280245065 := by
  unfold Block
  decide +kernel

theorem b35 : Block 35 67 7 584803025179 := by
  unfold Block
  decide +kernel

theorem b67 : Block 67 99 7 19657257924641 := by
  unfold Block
  decide +kernel

theorem b99 : Block 99 131 6 1741209542339 := by
  unfold Block
  decide +kernel

theorem b131 : Block 131 163 6 8811899415119 := by
  unfold Block
  decide +kernel

theorem b163 : Block 163 195 7 5624351580503521 := by
  unfold Block
  decide +kernel

theorem b195 : Block 195 227 4 1844618759 := by
  unfold Block
  decide +kernel

theorem b227 : Block 227 259 7 45002749555625027 := by
  unfold Block
  decide +kernel

theorem b259 : Block 259 291 6 422327968991627 := by
  unfold Block
  decide +kernel

theorem b291 : Block 291 323 5 2775683761181 := by
  unfold Block
  decide +kernel

theorem b323 : Block 323 355 5 4768562748373 := by
  unfold Block
  decide +kernel

theorem b355 : Block 355 387 5 7133576592433 := by
  unfold Block
  decide +kernel

theorem b387 : Block 387 419 4 25328401897 := by
  unfold Block
  decide +kernel

theorem b419 : Block 419 451 7 2874589750762769821 := by
  unfold Block
  decide +kernel

theorem b451 : Block 451 483 5 21819787184543 := by
  unfold Block
  decide +kernel

theorem b483 : Block 483 515 5 30548983671341 := by
  unfold Block
  decide +kernel

theorem b515 : Block 515 547 3 147413303 := by
  unfold Block
  decide +kernel

theorem b547 : Block 547 579 6 32156968791364271 := by
  unfold Block
  decide +kernel

theorem b579 : Block 579 611 5 76064634028763 := by
  unfold Block
  decide +kernel

theorem b611 : Block 611 643 5 94694264750329 := by
  unfold Block
  decide +kernel

theorem b643 : Block 643 675 6 79639838960691551 := by
  unfold Block
  decide +kernel

theorem b675 : Block 675 707 4 223978038881 := by
  unfold Block
  decide +kernel

theorem b707 : Block 707 739 4 271652377961 := by
  unfold Block
  decide +kernel

theorem b739 : Block 739 771 6 182675399263485151 := by
  unfold Block
  decide +kernel

theorem b771 : Block 771 803 3 484855747 := by
  unfold Block
  decide +kernel

theorem b803 : Block 803 835 6 303929186933024711 := by
  unfold Block
  decide +kernel

theorem b835 : Block 835 867 5 454669449217223 := by
  unfold Block
  decide +kernel

theorem b867 : Block 867 899 4 605145523777 := by
  unfold Block
  decide +kernel

theorem b899 : Block 899 931 4 705434815027 := by
  unfold Block
  decide +kernel

theorem b931 : Block 931 963 4 795741657047 := by
  unfold Block
  decide +kernel

theorem b963 : Block 963 995 5 893649959517317 := by
  unfold Block
  decide +kernel

theorem b995 : Block 995 1027 5 1060219276168951 := by
  unfold Block
  decide +kernel

theorem b1027 : Block 1027 1059 5 1219980077383603 := by
  unfold Block
  decide +kernel

theorem b1059 : Block 1059 1091 4 1310556949529 := by
  unfold Block
  decide +kernel

theorem b1091 : Block 1091 1123 6 1787358919049122249 := by
  unfold Block
  decide +kernel

theorem b1123 : Block 1123 1155 4 1682590099301 := by
  unfold Block
  decide +kernel

theorem b1155 : Block 1155 1187 3 1608372013 := by
  unfold Block
  decide +kernel

theorem b1187 : Block 1187 1219 5 2510646389805311 := by
  unfold Block
  decide +kernel

theorem b1219 : Block 1219 1251 5 2858699665546201 := by
  unfold Block
  decide +kernel

theorem b1251 : Block 1251 1278 2 1607743 := by
  unfold Block
  decide +kernel

theorem inventory : Block 3 1278 205 929540853338047759324182846443848519805270315494867885200522846049061580847022829484456492609744980421230466203174884994778839700606992243854750161360637938893556153031494531942820934247499761003293956102831720142566130793921940454031589134916617801387636827523483086559388419271423116902687884803761195191650095282871876818598270884231813753995847240794026097989835602003026726257529396751342679400528640959817910499379786462132613955944166424262152367479262870246874107285862271070567991834692336737772064929376421693558611771555 := by
  have a0 := b3
  have a1 := a0.join b35 (by decide) (by decide)
  have a2 := a1.join b67 (by decide) (by decide)
  have a3 := a2.join b99 (by decide) (by decide)
  have a4 := a3.join b131 (by decide) (by decide)
  have a5 := a4.join b163 (by decide) (by decide)
  have a6 := a5.join b195 (by decide) (by decide)
  have a7 := a6.join b227 (by decide) (by decide)
  have a8 := a7.join b259 (by decide) (by decide)
  have a9 := a8.join b291 (by decide) (by decide)
  have a10 := a9.join b323 (by decide) (by decide)
  have a11 := a10.join b355 (by decide) (by decide)
  have a12 := a11.join b387 (by decide) (by decide)
  have a13 := a12.join b419 (by decide) (by decide)
  have a14 := a13.join b451 (by decide) (by decide)
  have a15 := a14.join b483 (by decide) (by decide)
  have a16 := a15.join b515 (by decide) (by decide)
  have a17 := a16.join b547 (by decide) (by decide)
  have a18 := a17.join b579 (by decide) (by decide)
  have a19 := a18.join b611 (by decide) (by decide)
  have a20 := a19.join b643 (by decide) (by decide)
  have a21 := a20.join b675 (by decide) (by decide)
  have a22 := a21.join b707 (by decide) (by decide)
  have a23 := a22.join b739 (by decide) (by decide)
  have a24 := a23.join b771 (by decide) (by decide)
  have a25 := a24.join b803 (by decide) (by decide)
  have a26 := a25.join b835 (by decide) (by decide)
  have a27 := a26.join b867 (by decide) (by decide)
  have a28 := a27.join b899 (by decide) (by decide)
  have a29 := a28.join b931 (by decide) (by decide)
  have a30 := a29.join b963 (by decide) (by decide)
  have a31 := a30.join b995 (by decide) (by decide)
  have a32 := a31.join b1027 (by decide) (by decide)
  have a33 := a32.join b1059 (by decide) (by decide)
  have a34 := a33.join b1091 (by decide) (by decide)
  have a35 := a34.join b1123 (by decide) (by decide)
  have a36 := a35.join b1155 (by decide) (by decide)
  have a37 := a36.join b1187 (by decide) (by decide)
  have a38 := a37.join b1219 (by decide) (by decide)
  have a39 := a38.join b1251 (by decide) (by decide)
  exact a39

theorem price {S : Finset ℕ} {B : ℕ} (hb : 0 < B)
    (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((S.card:ℝ) - ((strip 3 B).card:ℝ)) * Real.log B +
    Real.log ((∏ p ∈ strip 3 B, p : ℕ):ℝ) ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
  have sub : S.filter (· < B) ⊆ strip 3 B := by
    intro p hp
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hp
    exact strip_prime (ps p mem).2 lt (ps p mem).1
  let c := Real.log (B:ℝ)
  have step : (∑ p ∈ S, (c - Real.log (p:ℝ))) ≤
      ∑ p ∈ strip 3 B, (c - Real.log (p:ℝ)) := by
    calc
      _ ≤ ∑ p ∈ S.filter (· < B), (c - Real.log (p:ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro p _
        by_cases small : p < B
        · rw [ite_eq_left small]
        · rw [ite_eq_right small]
          exact sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast hb)
            (by exact_mod_cast le_of_not_gt small))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by
        intro p hp _
        have ep := strip_range hp
        have p0 : 0 < p := by omega
        exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast p0)
          (by exact_mod_cast ep.2.le)))
  have pos (p : ℕ) (hp : p ∈ strip 3 B) : (p:ℝ) ≠ 0 := by
    have low := (strip_range hp).1
    exact_mod_cast (show p ≠ 0 by omega)
  rw [Nat.cast_prod,Real.log_prod pos]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at step
  unfold c at step
  linarith only [step]

set_option exponentiation.threshold 2048 in
theorem primes_1278 :
    (strip 3 1278).card = 205 ∧ 2^1763 ≤ ∏ p ∈ strip 3 1278, p := by
  refine ⟨inventory.1,?_⟩
  rw [inventory.2]
  decide +kernel

theorem price_floor {S : Finset ℕ} {K : ℕ} (lo : 220 ≤ K) (size : S.card+15=K)
    (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    0.693 * (1763 + 10*((K:ℝ)-220)) ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
  have p := price (by decide : 0 < 1278) ps
  rw [primes_1278.1] at p
  norm_num only [Nat.cast_ofNat] at p
  have bound := Real.log_le_log (by positivity : (0:ℝ)<2^1763)
    (show (2:ℝ)^1763 ≤ ((∏ p ∈ strip 3 1278, p : ℕ):ℝ) by exact_mod_cast primes_1278.2)
  rw [Real.log_pow,Nat.cast_ofNat] at bound
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2^10)
    (show (2:ℝ)^10 ≤ 1278 by norm_num)
  rw [Real.log_pow,Nat.cast_ofNat] at b
  have gap : 10 * 0.693 ≤ Real.log 1278 := by linarith only [b,Real.log_two_gt_d9]
  have sz : (S.card:ℝ)+15 = K := by exact_mod_cast size
  have cap : (220:ℝ) ≤ K := by exact_mod_cast lo
  have pos : 0 ≤ (S.card:ℝ) - 205 := by linarith only [sz,cap]
  linarith only [p,bound,Real.log_two_gt_d9,sz,mul_le_mul_of_nonneg_left gap pos]

end RudinWindow
