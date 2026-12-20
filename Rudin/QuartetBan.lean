/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Block

@[expose] public section


/-! A sufficient certificate for excluding one oriented quartet.
The two remaining group conditions are separate from the arithmetic
and from the spectral comparison. -/
namespace Rudin.Elliptic

structure Plan where
  levels : ℕ
  cap : ℕ
  mods : List ℕ
  high : Bool
  deriving Repr

namespace Split.Coord
variable {E : Split}

def cover (z : E.Coord) (pl : Plan) :=
  decide (0 < z.lower pl.levels ∧ 584400*4^pl.levels ≤
    69*((pl.cap:ℤ)+1)^2*z.lower pl.levels)

theorem covered (z : E.Coord) {pl : Plan} (hc : z.cover pl = true)
    {k : ℕ} {large : Bool} (ha : z.allowed pl.levels k large = true) : k ≤ pl.cap := by
  rw [cover,decide_eq_true_eq] at hc
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq] at ha
  by_contra! h
  have he : (pl.cap:ℤ)+1 ≤ k := by omega
  have hh := pow_le_pow_left₀ (by positivity) he 2
  linarith only [hc.2,ha.1,mul_le_mul_of_nonneg_right hh hc.1.le]

theorem weaken (z : E.Coord) {k j n : ℕ} {high : Bool} (hh : high = true → 152 ≤ n)
    (ha : z.allowed j k (decide (152 ≤ n)) = true) : z.allowed j k high = true := by
  cases high
  · rw [allowed,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,rfl⟩
  · rwa [decide_eq_true (hh rfl)] at ha

end Split.Coord

/-- Only binary descent and control of the torsion in the outer
component are needed. Neither a basis nor a rank assertion is assumed. -/
structure GroupTests (p : Pattern) : Prop where
  rank : p.E.Binary p.P
  torsion : p.E.Clean

def Pattern.ban (p : Pattern) (pl : Plan) (b : Band) (d : ℤ) :=
  decide (p.c ≤ 2048) && p.oddTest && p.parentFree && p.z₀.cover pl &&
  Test.scan (fun k =>
    if k%2=1 ∧ k ≠ 1 ∧ p.z₀.allowed pl.levels k pl.high = true then
      decide ((p.positions d p.base k b.T pl.mods).card < b.J)
    else true) 1 pl.cap

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ} {b : Band}

theorem Occurs.multiple_P (o : Occurs n v p i d) (r : Rival n q a v) (hg : GroupTests p)
    (hc : p.c ≤ 2048) (ho : p.oddTest = true) (hf : p.parentFree = true) :
    ∃ k : ℕ, Odd k ∧ k ≠ 1 ∧ ((o.frame r).Q = k • p.P ∨ (o.frame r).Q = -(k • p.P)) := by
  obtain ⟨G,s,k,hG,hs,hk,he,h⟩ := p.E.generator hg.rank hg.torsion (p.odd_sound ho)
    p.outer_P (o.frame r).Q_outer (o.frame r).same_class
  obtain rfl' := Pattern.generator_of_free hc hg.torsion hf hG hs he
  rw [rfl'] at h
  refine ⟨k,hk,?_,h⟩
  intro hk'
  rw [hk',one_smul] at h
  exact h.elim (o.frame r).different.1 (o.frame r).different.2

theorem Occurs.no_ban (o : Occurs n v p i d) (r : Rival n q a v) (hc : Profile.Comparison)
    (hg : GroupTests p) (hb : Near b n v i) (pl : Plan) (hh : pl.high = true → 152 ≤ n) :
    p.ban pl b d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Pattern.ban,Bool.and_eq_true,decide_eq_true_eq,Test.scan_iff] at h
  obtain ⟨⟨⟨⟨hs,ho⟩,hf⟩,ht⟩,hx⟩ := h
  obtain ⟨k,hk,hk',he⟩ := o.multiple_P r hg hs ho hf
  have hu := o.multiplier r hc hs p.outer_P he pl.levels
  rw [p.pack_P] at hu
  have hl := p.z₀.covered ht hu
  have ha := p.z₀.weaken hh hu
  have hd := Nat.odd_iff.mp hk
  have he' := hx k (by omega) (by omega)
  rw [ite_eq_left (And.intro hd (And.intro hk' ha)),decide_eq_true_eq] at he'
  have hg' : Ladder.Shows (p.base,1) p.P :=
    ⟨p.outer_P,by rw [p.pack_P]; exact ⟨1,by simp [Pattern.z₀],by simp [Pattern.z₀]⟩⟩
  exact he'.not_ge (o.block r hb hg' he pl.mods)

end Rudin.Elliptic
