/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanBlocks

@[expose] public section


/-!
For steps prime to six, split by the 2-adic order of the square
root and then distinguish squares modulo 3 and modulo 9. On each
of the ten resulting classes, use the proved block bound. The same
bounds give larger verified lengths at several other steps.
-/
namespace Rudin.Span.Blocks
open Finset Layers
variable {n q a d : ℕ} {v : ℕ → ℕ}

def five (f : ℕ → ℕ) := f 8 + f 32 + f 128 + f 512 + f 256

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checks : ∀ i : Fin 219, 21 ≤ i.val →
    five (third i.val) ≤ i.val ∧
    (i.val < 100 → five (bound i.val) ≤ i.val) ∧
    (i.val < 35 → third i.val 1 ≤ i.val) ∧
    (i.val < 41 → bound i.val 2 ≤ i.val) ∧
    (i.val < 81 → bound i.val 4 ≤ i.val) ∧
    (i.val < 87 → third i.val 2 ≤ i.val) ∧
    (i.val < 176 → third i.val 4 ≤ i.val) := by
  decide +kernel

theorem odd_sum (r : Rival n q a v) (odd : Odd q) (f : ℕ → ℕ)
    (h : ∀ d w : ℕ, 0 < d → d.Coprime 3 → d.Coprime q → (group n q a v d w).card ≤ f d) :
    n < five f := by
  have cq := Nat.coprime_two_left.mpr odd
  let S := group n q a v
  have h₀ : (S 8 1).card ≤ f 8 := h 8 1 (by decide) (by decide) (cq.pow_left 3)
  have h₁ : (S 32 4).card ≤ f 32 := h 32 4 (by decide) (by decide) (cq.pow_left 5)
  have h₂ : (S 128 16).card ≤ f 128 := h 128 16 (by decide) (by decide) (cq.pow_left 7)
  have h₃ : (S 512 64).card ≤ f 512 := h 512 64 (by decide) (by decide) (cq.pow_left 9)
  have ht : (S 256 0).card ≤ f 256 := h 256 0 (by decide) (by decide) (cq.pow_left 8)
  have sub : range (n+1) ⊆ S 8 1 ∪ S 32 4 ∪ S 128 16 ∪ S 512 64 ∪ S 256 0 := by
    intro i hi
    simp only [S,group,mem_union,mem_filter,hi,true_and]
    have := square_split (natural_hit r (i:=i) (by have := mem_range.mp hi; omega))
    tauto
  have le := card_le_card sub
  rw [card_range] at le
  have combine {U V : Finset ℕ} {k l : ℕ} (u : U.card ≤ k) (v : V.card ≤ l) :
      (U ∪ V).card ≤ k+l := (card_union_le _ _).trans (Nat.add_le_add u v)
  exact le.trans (combine (combine (combine (combine h₀ h₁) h₂) h₃) ht)

theorem divisibility (r : Rival n q a v) (even : 2 ∣ q) {i : ℕ} (hi : i ≤ n) :
    (¬8 ∣ q → v i%2=0) ∧ (¬4 ∣ q → v i%4=0) := by
  have h := one_mod r even hi
  have h₀ := one_mod r even (Nat.zero_le _)
  rw [r.start,mul_zero,zero_add] at h₀
  have hd : (q*v i)%8=0 := by omega
  rw [Nat.mul_mod] at hd
  have tab : ∀ x y : Fin 8, (x.val*y.val)%8=0 →
      (x.val ≠ 0 → y.val%2=0) ∧ (x.val%4≠0 → y.val%4=0) := by decide
  have t : (q%8 ≠ 0 → (v i%8)%2=0) ∧ ((q%8)%4≠0 → (v i%8)%4=0) :=
    tab ⟨q%8,by omega⟩ ⟨v i%8,by omega⟩ hd
  omega

theorem uniform (init : Initial 21) (r : Rival n q a v) (hd : 0 < d)
    (same : ∀ i ≤ n, v i % d = 0) : n < bound n d := by
  have h := single init r hd (range (n+1)) (fun _ x => Nat.le_of_lt_succ (mem_range.mp x))
    (fun i hi j hj => (same i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (same j (Nat.le_of_lt_succ (mem_range.mp hj))).symm)
  rw [card_range] at h
  exact h

theorem uniform3 (init : Initial 21) (r : Rival n q a v) (hd : 0 < d)
    (h3 : d.Coprime 3) (cp : Nat.Coprime 3 q)
    (same : ∀ i ≤ n, v i % d = 0) : n < third n d := by
  have h := split3 init r hd h3 cp (range (n+1)) (fun _ x => Nat.le_of_lt_succ (mem_range.mp x))
    (fun i hi j hj => (same i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (same j (Nat.le_of_lt_succ (mem_range.mp hj))).symm)
  rw [card_range] at h
  exact h

def Necessary (n d : ℕ) : Prop :=
  (2 ∣ d ∨ 3 ∣ d) ∧ (n < 100 → 2 ∣ d) ∧ (n < 35 → 3 ∣ d) ∧
  (n < 41 → 8 ∣ d) ∧ (n < 81 → 4 ∣ d) ∧
  (n < 87 → 8 ∣ d ∨ 3 ∣ d) ∧ (n < 176 → 4 ∣ d ∨ 3 ∣ d)

set_option maxHeartbeats 1000000 in
theorem necessary (init : Initial 21) (r : Rival n q a v) : Necessary n q := by
  have lo : 21 ≤ n := le_of_not_gt fun h => init _ r.many h r
  have hi := (restrictions13 r).2.1
  obtain ⟨f3,f,b1,b2,b4,b23,b43⟩ := checks ⟨n,hi⟩ lo
  change five (third n) ≤ n at f3
  change (n < 100 → five (bound n) ≤ n) at f
  have ev (l : n < 100) : 2 ∣ q := by
    by_contra ht
    apply (odd_sum r (Nat.odd_iff.mpr (by omega)) (bound n) ?_).not_ge (f l)
    intro d w hd _ cp
    exact single init r hd _ (fun _ hi => inside hi) (same cp)
  have main : 2 ∣ q ∨ 3 ∣ q := by
    by_contra! h
    apply (odd_sum r (Nat.odd_iff.mpr (by omega)) (third n) ?_).not_ge f3
    intro d w hd h3 cp
    exact split3 init r hd h3 (Nat.prime_three.coprime_iff_not_dvd.mpr h.2) _
      (fun _ hi => inside hi) (same cp)
  refine ⟨main,ev,?_,?_,?_,?_,?_⟩
  · intro hn
    by_contra ht
    exact (uniform3 init r (by decide : 0<1) (by decide)
      (Nat.prime_three.coprime_iff_not_dvd.mpr ht) (fun _ _ => Nat.mod_one _)).not_ge (b1 hn)
  · intro hn
    by_contra ht
    exact (uniform init r (by decide : 0<2)
      (fun _ h => (divisibility r (ev (by omega)) h).1 ht)).not_ge (b2 hn)
  · intro hn
    by_contra ht
    exact (uniform init r (by decide : 0<4)
      (fun _ h => (divisibility r (ev (by omega)) h).2 ht)).not_ge (b4 hn)
  · intro hn
    by_contra! ht
    exact (uniform3 init r (by decide : 0<2) (by decide)
      (Nat.prime_three.coprime_iff_not_dvd.mpr ht.2)
      (fun _ h => (divisibility r (ev (by omega)) h).1 ht.1)).not_ge (b23 hn)
  · intro hn
    by_contra! ht
    have even := main.resolve_right ht.2
    exact (uniform3 init r (by decide : 0<4) (by decide)
      (Nat.prime_three.coprime_iff_not_dvd.mpr ht.2)
      (fun _ h => (divisibility r even h).2 ht.1)).not_ge (b43 hn)

theorem Necessary.mono {m : ℕ} (h : Necessary n q) (le : n ≤ m) (dv : q ∣ d) :
    Necessary m d := by
  obtain ⟨p,a,b,c,e,f,g⟩ := h
  exact ⟨p.imp (fun t => dvd_trans t dv) (fun t => dvd_trans t dv),
    fun l => dvd_trans (a (by omega)) dv,fun l => dvd_trans (b (by omega)) dv,
    fun l => dvd_trans (c (by omega)) dv,fun l => dvd_trans (e (by omega)) dv,
    fun l => (f (by omega)).imp (fun t => dvd_trans t dv) (fun t => dvd_trans t dv),
    fun l => (g (by omega)).imp (fun t => dvd_trans t dv) (fun t => dvd_trans t dv)⟩

end Rudin.Span.Blocks
