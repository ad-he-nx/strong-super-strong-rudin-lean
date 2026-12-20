/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanHeight

@[expose] public section


/-!
A finite quartet certificate in the spirit of Kravatskiy's rank-window
calculation. A single rank-one witness works in both orientations, with
signed dilation. The test only uses the certified square residue masks
in Rudin.QuickMasks. It can leave additional shapes undecided.
-/
namespace Rudin.Span
open Elliptic Finset

/-- W is the full diameter of a selected window, J its minimum number of
hits, H the upper bound for the canonical height and B a step floor. -/
structure Parameters where
  W : ℕ
  J : ℕ
  H : ℕ
  B : ℕ
  deriving Repr

def earlyRange : Parameters := ⟨156,13,1948,20001⟩
def middleRange : Parameters := ⟨1800,21,2340,4*10^23⟩

def trials (r : Parameters) (p : Pattern) (d : ℤ) (M : ℕ) :=
  (List.range' 3 ((M-1)/2) 2).all fun k =>
    let x := p.ratioPair d k
    if r.B*Int.gcd x.1 x.2 ≤ x.1.natAbs then
      decide ((Pattern.pool x.1 x.2 r.W (2*r.W+1)).length < r.J)
    else true

def arithmetic (r : Parameters) (p : Pattern) (d : ℤ) (j L M : ℕ) (mods : List ℕ) :=
  decide (0 < d) && p.groupTest mods j && decide (p.c ≤ 2048) && p.oddTest &&
    p.parentFree && heightTest p r.H L M && trials r p d M

private theorem ratio_eq {A B V q : ℤ} (hp : 0 < V) (hc : IsCoprime V q)
    (he : V*A = B*q) : q.natAbs * Int.gcd A B = A.natAbs := by
  obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_right (show V ∣ B*q by rw [←he]; exact dvd_mul_right _ _)
  have ha : A = q*t := mul_left_cancel₀ hp.ne' (by rw [he,ht]; ring)
  rw [ha,ht,Int.gcd_mul_right,Int.isCoprime_iff_gcd_eq_one.mp hc.symm,one_mul,Int.natAbs_mul]

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i j L M : ℕ}
    {d e : ℤ} {P : Parameters}

theorem slope (o : Occurs n v p i e) (r : Rival n q a v) {k : ℕ}
    (he : (o.frame r).Q = k • p.P ∨ (o.frame r).Q = -(k • p.P)) :
    q.natAbs * Int.gcd (p.ratioPair e k).1 (p.ratioPair e k).2 = (p.ratioPair e k).1.natAbs := by
  have hg : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  have ht := ((hg.ladder k).1.sign he)
  apply ratio_eq (o.frame r).vp (o.primitive r)
  obtain ⟨_,hx⟩ := ht
  change Ladder.Tracks _ (p.E.pack (o.frame r).Q_outer) at hx
  rw [(o.frame r).pack] at hx
  obtain ⟨c,hc,hc'⟩ := hx
  dsimp only [Pattern.ratioPair]
  rw [hc,hc']
  linarith only [congrArg (fun z => c*z) (o.recovers r)]

theorem trial_exclusion (o : Occurs n v p i e) (r : Rival n q a v)
    (hc : ValueBound n q a v P.H) (floor : P.B ≤ q.natAbs)
    {l m : ℕ} (hm : m ≤ n) (hl : l ≤ i) (hi : i ≤ m)
    (wide : v m - v l ≤ P.W) (many : P.J ≤ m+1-l)
    (hd : e = d ∨ e = -d) (hr : GroupTests p) (hs : p.c ≤ 2048)
    (ho : p.oddTest = true) (hf : p.parentFree = true)
    (ht : heightTest p P.H L M = true) (hx : trials P p d M = true) : False := by
  obtain ⟨k,hk,hk',heq⟩ := o.multiple_P r hr hs ho hf
  have hc' := height_limit o r hc hs heq ht
  have hg : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  have ht' := (hg.ladder k).1.sign heq
  have step : P.B * Int.gcd (p.ratioPair d k).1 (p.ratioPair d k).2 ≤
      (p.ratioPair d k).1.natAbs := by
    have hh := (Nat.mul_le_mul_right _ floor).trans_eq (slope o r heq)
    rcases hd with hh'|hh'
    · rwa [←hh']
    · rw [hh'] at hh
      simpa only [Pattern.ratioPair,mul_neg,neg_mul,Int.gcd_neg] using hh
  obtain ⟨x,hx'⟩ := hk
  have test := List.all_eq_true.mp hx k (List.mem_range'.mpr ⟨x-1,by omega,by omega⟩)
  dsimp only at test
  rw [ite_eq_left step,decide_eq_true_eq] at test
  apply test.not_ge
  refine many.trans ?_
  rw [← Nat.card_Icc]
  apply le_trans _ (List.toFinset_card_le _)
  let f := fun t => if e=d then P.W+v i-v t else P.W+v t-v i
  have hv := r.le hl (hi.trans hm)
  have hw := r.le hi hm
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    have h₃ := r.le h₁ (h₂.trans hm)
    have h₄ := r.le h₂ hm
    rw [Finset.mem_coe,List.mem_toFinset,Pattern.pool,List.mem_filter,List.mem_range]
    constructor
    · unfold f; split <;> omega
    · apply quickSquare_of_square
      have hh := o.filter_square r ht' (h₂.trans hm)
      change IsSquare (p.filterValue d ((P.W:ℤ)-f t)
        (Ladder.pair p.E.B p.E.C (p.base,1) k).1)
      by_cases h : e=d
      · rw [←h,show (P.W:ℤ)-f t = (v t:ℤ)-v i by simp only [f,h,↓reduceIte]; omega]
        exact hh
      · rw [hd.resolve_left h] at hh
        rw [show (P.W:ℤ)-f t = -((v t:ℤ)-v i) by simp only [f,h,↓reduceIte]; omega]
        convert hh using 1
        unfold Pattern.filterValue
        ring
  · intro t ht u hu eq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hu
    have := r.le h₁ (h₂.trans hm)
    have := r.le h₂ hm
    have := r.le h₃ (h₄.trans hm)
    have := r.le h₄ hm
    rcases lt_trichotomy t u with h|h|h
    · have := r.rise t u h (h₄.trans hm)
      unfold f at eq; split at eq <;> omega
    · exact h
    · have := r.rise u t h (h₂.trans hm)
      unfold f at eq; split at eq <;> omega

end Rudin.Span
