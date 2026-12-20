/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.GroupCheck

@[expose] public section


/-! Twenty Newton steps are used as a source of witnesses between
consecutive squares. Failure to find a witness never excludes a hit. -/
namespace Rudin.Elliptic

def approx (n : ℕ) : ℕ → ℕ
  | 0 => 2^(n.log2/2+1)
  | j+1 => let t := approx n j
           (t+n/t)/2

def canSquareSlow (z : ℤ) :=
  let n := z.natAbs
  let t := approx n 20
  decide (0 ≤ z) && !(decide (t*t < n ∧ n < (t+1)*(t+1)))

theorem canSquareSlow_of_square {z : ℤ} (h : IsSquare z) : canSquareSlow z = true := by
  obtain ⟨x,rfl⟩ := h
  simp only [canSquareSlow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    Int.natAbs_mul]
  refine ⟨mul_self_nonneg _,?_⟩
  let t := approx (x.natAbs*x.natAbs) 20
  rintro ⟨hl,hu⟩
  rcases le_or_gt x.natAbs t with hh|hh
  · exact hl.not_ge (Nat.mul_le_mul hh hh)
  · exact hu.not_ge (Nat.mul_le_mul hh hh)

def cheap (n m : ℕ) :=
  if m = 0 then true else
    (List.range m).any fun t => n%m == t^2%m

def trial : List ℕ := [19,13,11,17,31,37,29,53,41,43,47,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229]

def canSquare (z : ℤ) := decide (0 ≤ z) &&
  trial.all (cheap z.natAbs) && canSquareSlow z

theorem canSquare_of_square {z : ℤ} (h : IsSquare z) : canSquare z = true := by
  rw [canSquare,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,canSquareSlow_of_square h⟩
  · obtain ⟨x,rfl⟩ := h; exact mul_self_nonneg x
  · obtain ⟨x,rfl⟩ := h
    apply List.all_eq_true.mpr
    intro m _
    rw [cheap]
    split
    · rfl
    next hn =>
      refine List.any_eq_true.mpr ⟨x.natAbs%m,List.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)),?_⟩
      rw [beq_iff_eq,Int.natAbs_mul,←sq]
      exact ((Nat.mod_modEq _ _).pow 2).symm

namespace Pattern
variable (p : Pattern)

/-- A projective pair (A,B) for the ratio of the step to the
square at the anchor. A zero pair is inconclusive. -/
def ratioPair (d : ℤ) (k : ℕ) :=
  let x := (Ladder.pair p.E.B p.E.C (p.base,1) k).1
  (x.1-p.base*x.2,p.scale*d*x.2)

def possibleAt (A B j : ℤ) :=
  decide (840*Int.gcd A B ≤ A.natAbs) && canSquare (B*(B+j*A))

def fifth (d j : ℤ) (k : ℕ) :=
  let x := p.ratioPair d k
  possibleAt x.1 x.2 j

theorem possible_of_square {A B V q j : ℤ} (hp : 0 < V) (hc : IsCoprime V q)
    (hq : 840 ≤ q.natAbs) (he : V*A = B*q) (hs : IsSquare (B*(B+j*A))) :
    possibleAt A B j = true := by
  obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_right (show V ∣ B*q by rw [←he]; exact dvd_mul_right _ _)
  have ha : A = q*t := mul_left_cancel₀ hp.ne' (by rw [he,ht]; ring)
  rw [possibleAt,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,canSquare_of_square hs⟩
  rw [ha,ht,Int.gcd_mul_right,Int.isCoprime_iff_gcd_eq_one.mp hc.symm,one_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ hq

end Pattern
namespace Occurs
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ}

theorem fifth_hit (o : Occurs n v p i d) (r : Rival n q a v) {k : ℕ}
    (he : (o.frame r).Q = k • p.P ∨ (o.frame r).Q = -(k • p.P)) {l : ℕ} (hl : l ≤ n) :
    p.fifth d ((v l:ℤ)-v i) k = true := by
  have hg : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  have ht := ((hg.ladder k).1.sign he)
  have hs := o.filter_square r ht hl
  have hq := four_min (by have := r.step; omega) r.four_columns
  apply Pattern.possible_of_square (o.frame r).vp (o.primitive r) hq _ hs
  obtain ⟨ho,hx⟩ := ht
  change Ladder.Tracks _ (p.E.pack (o.frame r).Q_outer) at hx
  rw [(o.frame r).pack] at hx
  obtain ⟨c,hc,hc'⟩ := hx
  rw [hc,hc']
  linarith only [congrArg (fun z => c*z) (o.recovers r)]

end Occurs
end Rudin.Elliptic
