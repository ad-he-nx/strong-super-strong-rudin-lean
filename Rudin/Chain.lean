/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Benchmark
public import RudinABC.Normalize

@[expose] public section


/-! Extract a chain of n+1 arbitrary square hits, retaining the exact
compression and scaling factors for the equality case. -/
namespace Rudin
open RudinABC

structure Chain (n : ℕ) (q a : ℤ) (v : ℕ → ℕ) : Prop where
  start : v 0 = 0
  rise : ∀ i j, i < j → j ≤ n → v i < v j
  hit : ∀ i, i ≤ n → IsSquare (q * (v i : ℤ) + a)

variable {n N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.le (c : Chain n q a v) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) : v i ≤ v j := by
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact (c.rise _ _ hl hj).le

theorem Chain.first (c : Chain n q a v) : IsSquare a := by
  simpa [c.start] using c.hit 0 (Nat.zero_le _)

theorem Chain.subchain (c : Chain n q a v) {m : ℕ} (h : m ≤ n) : Chain m q a v :=
  ⟨c.start,fun i j hl hj => c.rise i j hl (hj.trans h),fun i hi => c.hit i (hi.trans h)⟩

theorem extract (hc : n < QZ N q a) :
    ∃ (s : ℕ) (v : ℕ → ℕ), s + v n < N ∧ Chain n q (q * (s : ℤ) + a) v := by
  let S := squareIndices N q a
  let e := S.orderEmbOfFin rfl
  let j := fun i : ℕ => if hi : i < S.card then e ⟨i,hi⟩ else 0
  have hn : n < S.card := hc
  have hm (i : ℕ) (hi : i ≤ n) : j i ∈ S := by
    dsimp [j]
    rw [dite_eq_left (hi.trans_lt hn)]
    exact S.orderEmbOfFin_mem rfl _
  have hs (i k : ℕ) (h : i < k) (hk : k ≤ n) : j i < j k := by
    dsimp [j]
    rw [dite_eq_left (h.trans (hk.trans_lt hn)),dite_eq_left (hk.trans_lt hn)]
    exact e.strictMono (show (⟨i,_⟩ : Fin S.card) < ⟨k,_⟩ from h)
  have hl (i : ℕ) (hi : i ≤ n) : j 0 ≤ j i := by
    by_cases hz : i = 0
    · subst i; exact le_rfl
    · exact (hs 0 i (by omega) hi).le
  refine ⟨j 0, fun i => j i - j 0, ?_, Nat.sub_self _, ?_, ?_⟩
  · have := ((mem_squareIndices _ _ _ _).mp (hm n le_rfl)).1
    have := hl n le_rfl
    change j 0 + (j n - j 0) < N
    omega
  · intro i k h hk
    have := hs i k h hk
    have := hl i (by omega)
    omega
  · intro i hi
    rw [Nat.cast_sub (hl i hi),show q*((j i:ℤ)-j 0)+(q*j 0+a)=q*j i+a by ring]
    exact ((mem_squareIndices _ _ _ _).mp (hm i hi)).2

/-- An anchored chain compresses exactly. The common square is b² and
the leftover squarefree gcd is g. In particular no end slack is lost. -/
theorem Chain.compress (c : Chain n q a v) (hq : 0 < q) :
    ∃ (b g : ℕ) (Q A : ℤ) (u : ℕ → ℕ),
      0 < b ∧ 0 < g ∧ 0 < Q ∧ IsCoprime A Q ∧ Chain n Q A u ∧
      q = Q * (b:ℤ)^2 * g ∧ a = A * ((b:ℤ)*g)^2 ∧
      (∀ i, i ≤ n → v i = g * u i) := by
  have hd : 0 < Int.gcd a q := by
    by_contra! hz
    exact hq.ne' (Int.gcd_eq_zero_iff.mp (by omega : Int.gcd a q = 0)).2
  obtain ⟨X,Q,hc,ha,hQ⟩ := Int.exists_gcd_one hd
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨g,b,hg,hb,hgb,hfree⟩ := Nat.sq_mul_squarefree_of_pos hd
  have he : (Int.gcd a q : ℤ) = (b:ℤ)^2*g := by exact_mod_cast hgb.symm
  have hp : 0 < Q := by
    have hpos : (0:ℤ) < Int.gcd a q := by exact_mod_cast hd
    exact pos_of_mul_pos_left (hQ ▸ hq : 0 < Q * (Int.gcd a q : ℤ)) hpos.le
  have H (i : ℕ) (hi : i ≤ n) : ∃ t : ℤ, X+Q*(v i:ℤ) = (g:ℤ)*t^2 := by
    apply (isSquare_sq_mul_squarefree_iff hb hfree _).mp
    rw [← he,show (Int.gcd a q:ℤ)*(X+Q*(v i:ℤ)) =
        Q*(Int.gcd a q:ℤ)*(v i:ℤ) + X*(Int.gcd a q:ℤ) by ring, ← ha,← hQ]
    exact c.hit i hi
  obtain ⟨r, hr⟩ := H 0 (Nat.zero_le _)
  simp only [c.start, Nat.cast_zero, mul_zero, add_zero] at hr
  rw [hr] at hcop
  have hgQ : IsCoprime (g:ℤ) Q := hcop.of_isCoprime_of_dvd_left (dvd_mul_right _ _)
  have hrQ : IsCoprime (r^2) Q := hcop.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
  let u := fun i => v i / g
  have hv (i : ℕ) (hi : i ≤ n) : v i = g * u i := by
    obtain ⟨t,ht⟩ := H i hi
    have hdiv : (g:ℤ) ∣ Q*(v i:ℤ) := ⟨t^2-r^2, by rw [hr] at ht; linarith⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp
      (hgQ.dvd_of_dvd_mul_left hdiv))).symm
  refine ⟨b,g,Q,r^2,u,hb,hg,hp,hrQ,⟨?_,?_,?_⟩,?_,?_,hv⟩
  · simp [u,c.start]
  · intro i j hij hj
    have ht := c.rise i j hij hj
    rw [hv i (hij.le.trans hj),hv j hj] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · intro i hi
    obtain ⟨t,ht⟩ := H i hi
    rw [hr,hv i hi,Nat.cast_mul] at ht
    refine ⟨t, mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega) ?_⟩
    calc
      _ = (g:ℤ) * r^2 + Q * ((g:ℤ) * (u i:ℤ)) := by ring
      _ = _ := by rw [ht]; ring
  · calc
      _ = _ := hQ
      _ = _ := by rw [he]; ring
  · calc
      _ = _ := ha
      _ = _ := by rw [hr,he]; ring

end Rudin
