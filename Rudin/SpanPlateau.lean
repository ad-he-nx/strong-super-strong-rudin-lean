/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanQuarter

@[expose] public section


/-! Any failure admits a normalized progression whose count ties at
one jump and stays unchanged through the following jump. The step
is the least common multiple of the original primitive step and 24. -/
namespace Rudin.Span
open RudinABC Finset Layers Test
set_option exponentiation.threshold 1000
variable {n q b : ℕ}

theorem super_span : SuperStrong ↔ SpanLaw := by
  refine ⟨?_,super_of_span⟩
  intro h n hn q a v r
  have hm := pos_strict.monotone hn
  rw [show pos 4=7 by decide] at hm
  have hj : Jump (pos n+1) := (jump_iff _).mpr ⟨n,rfl⟩
  have ref := (h _ 24 1 (by omega) hj (by decide) (by simp)).mpr ⟨rfl,rfl⟩
  have hq : 0 < q := by have := r.step; omega
  have sq : Squarefree (Int.gcd a q) := by
    rw [Int.isCoprime_iff_gcd_eq_one.mp r.primitive]; simp
  have he : QZ (pos n+1) q a = Qmax (pos n+1) := by
    apply le_antisymm (le_Qmax _ _ hq)
    rw [←ref,reference_count]
    exact r.many_hits
  exact r.other (((h _ _ _ (by omega) hj hq sq).mp he).1)

theorem super_implies_strong (h : SuperStrong) : Strong :=
  strong_of_span (super_span.mp h)

theorem row_rival (hl : 13 ≤ n) (hq : 100000 < q) (hb : 0 < b)
    (co : q.Coprime (b^2)) (bad : n < hits n q b) :
    ∃ (c : ℕ) (u : ℕ → ℕ), Rival n q c u := by
  rw [hits_eq] at bad
  obtain ⟨s,w,hlast,c⟩ := extract bad
  have hp : IsCoprime ((b:ℤ)^2) q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd_def] using co.symm.gcd_eq_one
  obtain ⟨x,y,hxy⟩ := hp
  refine ⟨q*s+b^2,w,?_⟩
  push_cast
  exact ⟨c,by omega,by omega,by positivity,⟨x,y-x*s,by linarith⟩,by omega,by omega⟩

theorem hits_mono (n q b : ℕ) : hits n q b ≤ hits (n+1) q b := by
  rw [hits_eq,hits_eq]
  apply Finset.card_le_card
  intro i hi
  rw [mem_squareIndices] at hi ⊢
  exact ⟨hi.1.trans_le (Nat.succ_le_succ (pos_strict.monotone (by omega))),hi.2⟩

structure Flat (j q b : ℕ) : Prop where
  lo : 13 ≤ j
  hi : j < 219
  step : 24 ∣ q
  floor : 100000 < q
  cap : q ≤ upper j
  support : 21 ≤ j → Big q
  positive : 0 < b
  first : 4*b < q
  primitive : q.Coprime (b^2)
  equal : hits j q b = j+1
  next : hits (j+1) q b = j+1

theorem last_jump (h : 13 ≤ n) (high : n < 219) (div : 24 ∣ q)
    (floor : 100000 < q) (hb : 0 < b) (small : 4*b < q)
    (cp : q.Coprime (b^2)) (bad : n < hits n q b) :
    ∃ j, n ≤ j ∧ Flat j q b := by
  let S := (range 220).filter (fun j => j < hits j q b)
  have mem : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩
  have nonempty : S.Nonempty := ⟨n,mem⟩
  let j := S.max' nonempty
  have hle : n ≤ j := le_max' S n mem
  have hj : j < hits j q b := (mem_filter.mp (S.max'_mem nonempty)).2
  obtain ⟨a,u,r⟩ := row_rival (show 13 ≤ j by omega) floor hb cp hj
  have hu := (restrictions13 r).2.1
  have stop : hits (j+1) q b ≤ j+1 := by
    by_contra! hbad
    have := le_max' S (j+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hbad⟩)
    exact Nat.not_succ_le_self j this
  have inc := hits_mono j q b
  obtain ⟨cap,short,large⟩ := short_step r (dvd_trans (by decide : 8 ∣ 24) div) (by omega) hu
  refine ⟨j,hle,⟨by omega,hu,div,floor,?_,large,hb,small,cp,by omega,by omega⟩⟩
  unfold upper
  split
  next he => exact short he
  · omega

theorem flat_of_rival {Q A : ℤ} {v : ℕ → ℕ} (r : Rival n Q A v) :
    ∃ j b, Flat j (Nat.lcm Q.natAbs 24) b := by
  obtain ⟨k,c,u,_,_,hi,t⟩ := Exact.descend r
  have div := Nat.dvd_lcm_right Q.natAbs 24
  obtain ⟨b,w,hb,hb',z,_⟩ := quarter t (dvd_trans (by decide : 8 ∣ 24) div)
  have lo := (restrictions13 z).1
  have floor := floor100k z
  rw [Int.natAbs_natCast] at floor
  have co : (Nat.lcm Q.natAbs 24).Coprime (b^2) := by
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp z.primitive.symm
  have bad : k < hits k (Nat.lcm Q.natAbs 24) b := by rw [hits_eq]; exact z.many_hits
  obtain ⟨j,_,hj⟩ := last_jump lo hi div floor hb hb' co bad
  exact ⟨j,b,hj⟩

theorem no_flat_iff : (¬ ∃ j q b, Flat j q b) ↔ Strong ∧ SuperStrong ∧ AllScales := by
  constructor
  · intro test
    have E : SpanLaw := by
      intro i _ q a v r
      obtain ⟨j,b,h⟩ := flat_of_rival r
      exact test ⟨j,_,b,h⟩
    exact ⟨strong_of_span E,super_of_span E,allScales_of_span E⟩
  · rintro ⟨_,h,_⟩ ⟨j,q,b,bad⟩
    obtain ⟨a,u,r⟩ := row_rival bad.lo bad.floor bad.positive bad.primitive
      (by rw [bad.equal];omega)
    exact super_span.mp h _ r.many r

end Rudin.Span
