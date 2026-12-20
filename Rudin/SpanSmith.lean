/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanPlateau
public import Pivot.SmallWideAssume
public import Pivot.SmallWideNumber

@[expose] public section


/-!
Comparison with Evan Sinclair Smith's formulation. The equivalence
is pointwise in the length. Compression takes care of negative starts,
zero hits and nonprimitive steps before applying the coprime result.
-/
namespace Rudin.Span
open RudinABC

variable {N n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem upstreamCount (N q a : ℕ) : RudinsConjecture.Q N q a = QZ N q a :=
  RudinABC.Upstream.count_eq_integer N q a

theorem upstreamBenchmark (N : ℕ) : RudinsConjecture.Q N 24 1 = QZ N 24 1 := by
  rw [upstreamCount,Nat.cast_ofNat,Nat.cast_one]

theorem smithBase : RudinWindow.Base := by
  intro N q a hN hu good _ _ _ _ _
  rw [upstreamBenchmark,upstreamCount,← maximum59 hN (by omega)]
  exact le_Qmax _ _ (by have := good.1; omega)

theorem chain_hits (c : Chain n q a v) (hu : v n < N) : n < QZ N q a := by
  have h : (Finset.range (n+1)).card ≤ (squareIndices N q a).card := by
    apply Finset.card_le_card_of_injOn v
    · intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (mem_squareIndices _ _ _ _).mpr ⟨(c.le hi' le_rfl).trans_lt hu,c.hit _ hi'⟩
    · intro i hi j hj he
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((c.rise i j hl hj').ne he).elim
      · exact hl
      · exact ((c.rise j i hl hi').ne he.symm).elim
  rw [Finset.card_range] at h
  exact h

theorem integer_iff (hN : 6 ≤ N) :
    (RudinsConjecture.Q N 24 1 = RudinsConjecture.Qmax N) ↔ Qmax N = QZ N 24 1 := by
  rw [RudinPivotTransfer.score_iff]
  constructor
  · intro h
    obtain ⟨q,a,hq,he⟩ := attained N
    apply le_antisymm _ (le_Qmax N 1 (by norm_num : (0:ℤ) < 24))
    by_contra! hbad
    let k := QZ N 24 1
    have hk : 4 ≤ k := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
    have hl : N ≤ pos k := le_of_not_gt fun hlt => (lt_irrefl k) ((more_iff k N).mpr hlt)
    have hc : k < QZ N q a := he.symm ▸ hbad
    obtain ⟨s,w,hlast,c⟩ := extract hc
    obtain ⟨b,g,Q,A,u,_,hg,hQ,hcop,cu,_,_,hw⟩ := c.compress hq
    have uu : u k < N := by
      have := Nat.le_mul_of_pos_left (u k) hg
      have := hw k le_rfl
      omega
    have rr : Rival k Q A u := by
      by_contra ht
      have := (primitive_rigidity ht hk cu hQ hcop (by omega)).2.2
      omega
    have hs := rr.step
    have hp := rr.positive
    have good : RudinsConjecture.IsNontrivial Q.natAbs A.natAbs := by
      refine ⟨by omega,by omega,?_,?_⟩
      · simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
      · intro ee
        have ee' : Q.natAbs = 1 := congrArg Prod.fst ee
        omega
    have hle := h _ _ good
    rw [upstreamBenchmark,upstreamCount,Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_pos hQ,abs_of_pos hp] at hle
    exact (chain_hits cu uu).not_ge hle
  · intro e q a good
    rw [upstreamBenchmark,upstreamCount,← e]
    exact le_Qmax _ _ (by have := good.1; omega)

theorem fromSmith {G : ℕ} (sound : RudinSmall.Dual.PackedOK G)
    (done : RudinSmall.Dual.starts G = true) (hN : 6 ≤ N) (hi : N ≤ 156) :
    Qmax N = QZ N 24 1 :=
  (integer_iff hN).mp (RudinSmall.Dual.through smithBase sound done N hN hi)

end Rudin.Span
