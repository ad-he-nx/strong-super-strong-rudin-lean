/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanLayers

@[expose] public section


/-! Restrictions on a single competitor. The shorter blocks at both
ends prevent an even step from being folded at an early failure. -/
namespace Rudin.Span
open RudinABC Layers
variable {n q a k d : ℕ} {v : ℕ → ℕ}

theorem segment {a q : ℤ} (r : Rival n q a v) (h : Initial 13)
    (i k : ℕ) (hl : i+k ≤ n) : v i + spacing 13 k ≤ v (i+k) := by
  rw [spacing]
  split
  next hk =>
    let w := fun j => v (i+j)-v i
    have hq : 0 < q := by have := r.step; omega
    have ha := r.positive
    have he (j : ℕ) (hj : j ≤ k) : v i ≤ v (i+j) := r.le (by omega) (by omega)
    by_contra! hlt
    have r' : Rival k q (q*v i+a) w := by
      refine ⟨⟨by simp [w],?_,?_⟩,hk.1,r.step,by positivity,?_,r.other,?_⟩
      · intro j l hj hj'
        have := he j (by omega)
        have := r.rise (i+j) (i+l) (by omega) (by omega)
        unfold w; omega
      · intro j hj
        unfold w
        rw [Nat.cast_sub (he j hj),show q*((v (i+j):ℤ)-v i)+(q*v i+a)=q*v (i+j)+a by ring]
        exact r.hit _ (by omega)
      · obtain ⟨x,y,hxy⟩ := r.primitive
        exact ⟨x,y-x*v i,by linarith⟩
      · unfold w; omega

    exact h k hk.1 hk.2 r'
  next => exact r.toChain.distance i k hl

theorem half_table : ∀ i : Fin 21, 13 ≤ i.val →
    pos i.val < 2*(58+spacing 13 (i.val-12)) := by decide +kernel

theorem no_half {a q : ℤ} (init : Initial 13) (r : Rival n q a v)
    (lo : 13 ≤ n) (hi : n ≤ 20) : pos n < 2*v n := by
  have first := segment r init 0 12 (by omega)
  rw [zero_add,r.start,zero_add,show spacing 13 12 = 58 by decide] at first
  have last := segment r init 12 (n-12) (by omega)
  rw [show 12+(n-12)=n by omega] at last
  have bound : pos n < 2*(58+spacing 13 (n-12)) := half_table ⟨n,by omega⟩ lo
  omega

theorem early_multiple (init : Initial 13) (r : Rival n q a v) (hi : n ≤ 20) :
    24 ∣ q := by
  have lo : 13 ≤ n := le_of_not_gt (fun h => init _ r.many h r)
  have even : 2 ∣ q := by
    by_contra ht
    have := (odd_obstruction init r (Nat.odd_iff.mpr (by omega))).1
    omega
  have eight : 8 ∣ q := by
    by_contra ht
    have h : pos n < 2*(v n/2) := no_half init (double_step r even ht) lo hi
    have := r.short
    omega
  have three : 3 ∣ q := by
    by_contra ht
    have wid := three_width ⟨n,by omega⟩ (show 12 ≤ n by omega)
    apply split_three r ht (k:=5*n/8) (by omega) (by omega) wid.1 wid.2
    intro i he b _ Q A u _ t
    exact init i t.many (by omega) t
  omega

theorem big_mono (h : Big d) (dv : d ∣ q) (hq : 0 < q) : Big q :=
  ⟨h.1.trans (Nat.le_of_dvd hq dv),h.2.trans
    (Finset.card_le_card (Nat.primeFactors_mono dv hq.ne'))⟩

theorem big_even (r : Rival n q a v) (lo : 21 ≤ n) (hi : n < 219) (even : 2 ∣ q) :
    Big (4*q) := by
  have hp : 0 < 4*q := by have := r.step; omega
  by_cases e : 8 ∣ q
  · exact big_mono ((short_step r e (by omega) hi).2.2 lo) (dvd_mul_left _ _) hp
  have r₁ := double_step r even e
  by_cases f : 8 ∣ 2*q
  · exact big_mono ((short_step r₁ f (by omega) hi).2.2 lo)
      (by rw [show 4*q=2*(2*q) by omega];exact dvd_mul_left _ _) hp
  rw [show 4*q=2*(2*q) by omega]
  exact ((short_step (double_step r₁ (by omega) f) (by omega) (by omega) hi).2.2 lo)

theorem restrictions (init : Initial 13) {Q A : ℤ} (r : Rival n Q A v) :
    13 ≤ n ∧ n < 219 ∧ (n ≤ 20 → 24 ∣ Q.natAbs) ∧ (n ≤ 34 → 2 ∣ Q.natAbs) ∧
    (21 ≤ n → Big (8*Q.natAbs)) := by
  have hq : (Q.natAbs:ℤ) = Q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have ha : (A.natAbs:ℤ) = A := Int.natAbs_of_nonneg (by have := r.positive; omega)
  have nr : Rival n Q.natAbs A.natAbs v := by rwa [hq,ha]
  have hi : n < 219 := lt_of_not_ge (fun h => excludes h r)
  refine ⟨le_of_not_gt (fun h => init _ r.many h r),hi,early_multiple init nr,?_,?_⟩
  · intro hn
    by_contra ht
    have := (odd_obstruction init nr (Nat.odd_iff.mpr (by omega))).1
    omega
  · intro lo
    by_cases even : 2 ∣ Q.natAbs
    · exact big_mono (big_even nr lo hi even)
        (by rw [show 8*Q.natAbs = 2*(4*Q.natAbs) by omega]; exact dvd_mul_left _ _)
        (by have := r.step; omega)
    exact (odd_obstruction init nr (Nat.odd_iff.mpr (by omega))).2

/-- Sufficient conditions for excluding a primitive step at every length
or at a specified hit count. -/
def Safe (n d : ℕ) : Prop :=
  n < 13 ∨ 219 ≤ n ∨ (n ≤ 20 ∧ ¬24 ∣ d) ∨ (n ≤ 34 ∧ Odd d) ∨
    (21 ≤ n ∧ ¬ Big (8*d)) ∨ (¬24 ∣ d ∧ ¬ Big (8*d))

theorem safe_clear (init : Initial 13) (h : Safe n d) : Clear n d := by
  intro Q A w hd r
  obtain ⟨lo,hi,hu,he,hb⟩ := restrictions init r
  rw [hd] at hu he hb
  rcases h with h|h|⟨h,z⟩|⟨h,z⟩|⟨h,z⟩|⟨t,z⟩
  · omega
  · omega
  · exact z (hu h)
  · have := Nat.odd_iff.mp z; have := he h; omega
  · exact z (hb h)
  · by_cases s : n ≤ 20
    · exact t (hu s)
    · exact z (hb (by omega))

end Rudin.Span
