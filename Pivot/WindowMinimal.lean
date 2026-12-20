module

public import Pivot.WindowHypotheses

@[expose] public section

/-!
An induction hypothesis at every shorter target length. Endpoints are
forced only after the base comparison has ruled out fewer than 13 hits.
-/
set_option autoImplicit false
noncomputable section
namespace RudinWindow
open RudinsConjecture RudinPivotTransfer

theorem count_image {K M q a : ℕ} (I : Finset (Fin K)) (f : Fin K → ℕ)
    (bound : ∀ i ∈ I, f i < M) (hit : ∀ i ∈ I, IsSquare (q*f i+a))
    (inj : ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j) :
    I.card ≤ Q M q a := by
  let H := {j : ℕ | j < M ∧ IsSquare (q*j+a)}
  have hf : H.Finite := (Set.finite_lt_nat M).subset fun _ h => h.1
  have into (i : Fin K) (hi : i ∈ (I : Set (Fin K))) : f i ∈ H := ⟨bound i hi,hit i hi⟩
  have distinct : Set.InjOn f (I : Set (Fin K)) := fun i hi j hj e => inj i hi j hj e
  have u := Set.ncard_le_ncard_of_injOn f into distinct hf
  rw [Set.ncard_coe_finset] at u
  exact u

theorem score_mono {M N : ℕ} (le : M ≤ N) (q a : ℕ) : Q M q a ≤ Q N q a := by
  have sub : {i : ℕ | i<M ∧ IsSquare (q*i+a)} ⊆ {i : ℕ | i<N ∧ IsSquare (q*i+a)} :=
    fun _ hi => ⟨hi.1.trans_le le,hi.2⟩
  exact Set.ncard_le_ncard sub ((Set.finite_lt_nat N).subset fun _ h => h.1)

structure Row (K N q a : ℕ) where
  hN : 6 ≤ N
  earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M
  good : IsNontrivial q a
  score : Q N q a = K
  strict : Q N 24 1 < K
  many : 13 ≤ K
  n : Fin K → ℕ
  mono : StrictMono n
  bound : ∀ i, n i < N
  hit : ∀ i, IsSquare (q*n i+a)

namespace Row
variable {K N q a : ℕ} (r : Row K N q a)

def lo : Fin K := ⟨0,by have := r.many; omega⟩
def hi : Fin K := ⟨K-1,by have := r.many; omega⟩

include r

theorem width : 8*N < 3*K^2 :=
  lt_of_not_ge fun ge => r.strict.not_ge (canonical_rank _ _ ge)

theorem smaller {M p b : ℕ} (short : M < N) (six : 6 ≤ M) (valid : IsNontrivial p b) :
    Q M p b ≤ Q M 24 1 :=
  (score_iff M).mp (r.earlier M short six) p b valid

theorem long : 13 ≤ N := by
  have size := Fintype.card_le_of_injective (fun i => (⟨r.n i,r.bound i⟩ : Fin N))
    (fun _ _ e => r.mono.injective (congrArg Fin.val e))
  rw [Fintype.card_fin,Fintype.card_fin] at size
  exact r.many.trans size

theorem preceding : K-1 ≤ Q (N-1) 24 1 := by
  have len := r.long
  have enough : K-1 ≤ Q (N-1) q a := by
    have span (i : Fin K) (hi : i ∈ Finset.univ.erase r.hi) : r.n i < N-1 := by
      have ne := (Finset.mem_erase.mp hi).1
      have lt : i < r.hi := lt_of_le_of_ne (show i.val ≤ K-1 by omega) ne
      have f := r.mono lt
      have := r.bound r.hi
      omega
    have u := count_image _ r.n span (fun i _ => r.hit i) (fun _ _ _ _ e => r.mono.injective e)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at u
  exact enough.trans (r.smaller (by omega) (by omega) r.good)

theorem above_base : 53 ≤ N := by
  have many := r.many
  have h := (benchmark_iff (N:=N-1) (by decide : 0<12)).mp
    ((show 12 ≤ K-1 by omega).trans r.preceding)
  rw [show t 12 = 51 by decide] at h
  omega

theorem shrink {p b : ℕ} (good : IsNontrivial p b)
    (f : Fin K → ℕ) (sorted : StrictMono f) (bound : ∀ i, f i < N-1)
    (hit : ∀ i, IsSquare (p*f i+b)) : False := by
  have len := r.long
  have payoff := count_image Finset.univ f (fun i _ => bound i) (fun i _ => hit i)
    (fun _ _ _ _ e => sorted.injective e)
  rw [Finset.card_univ,Fintype.card_fin] at payoff
  have le := payoff.trans (r.smaller (by omega) (by omega) good)
  exact r.strict.not_ge (le.trans (score_mono (Nat.sub_le _ _) 24 1))

theorem first : r.n r.lo = 0 := by
  by_contra ne
  have pos (i : Fin K) : 1 ≤ r.n i :=
    (Nat.pos_of_ne_zero ne).trans_le (r.mono.monotone (Nat.zero_le i.val))
  have hq := r.good.1
  have ha := r.good.2.1
  have alt : IsNontrivial q (q+a) := by
    refine ⟨hq,by omega,?_,?_⟩
    · simpa using (Nat.coprime_mul_left_add_right q a 1).mpr r.good.2.2.1
    · intro e
      have h : q+a=1 := congrArg Prod.snd e
      omega
  refine r.shrink alt (fun i => r.n i-1) ?_ ?_ ?_
  · intro i j lt
    change r.n i-1 < r.n j-1
    have := r.mono lt
    have := pos i
    omega
  · intro i
    have := r.bound i
    have := pos i
    omega
  · intro i
    have e : q*(r.n i-1)+(q+a)=q*r.n i+a := by
      rw [← add_assoc,← mul_add_one,Nat.sub_add_cancel (pos i)]
    rw [e]
    exact r.hit i

theorem last : r.n r.hi = N-1 := by
  by_contra ne
  refine r.shrink r.good r.n r.mono ?_ r.hit
  intro i
  have le := r.mono.monotone (show i ≤ r.hi from show i.val ≤ K-1 by omega)
  have := r.bound r.hi
  omega

theorem endpoints : IsSquare a ∧ IsSquare (q*(N-1)+a) :=
  ⟨by simpa [r.first] using r.hit r.lo,by simpa [r.last] using r.hit r.hi⟩

theorem step : 2 ≤ q := by
  by_contra! small
  have hq := r.good.1
  have one : q=1 := by omega
  have few : (ResidueBounds.roots q a).card ≤ q := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show ResidueBounds.roots q a ⊆ Finset.range q from Finset.filter_subset _ _)
  have up := (r.score.symm.trans_le (ResidueBounds.original_upper N a hq)).trans
    (Nat.mul_le_mul_left _ few)
  simp only [one,one_mul,Nat.div_one,mul_one] at up
  have hi := Nat.pow_le_pow_left up 2
  have many := r.many
  have lo : 11 ≤ N.sqrt := by omega
  nlinarith only [hi,r.width,Nat.sqrt_le' N,lo,Nat.mul_le_mul_right N.sqrt lo]

end Row
end RudinWindow
