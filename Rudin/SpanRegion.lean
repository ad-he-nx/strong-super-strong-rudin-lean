/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanStep

@[expose] public section


/-!
For a progression with arbitrary common square factors the appropriate
parameter is q/gcd(a,q). For squarefree gcd we also give a bound for q
itself, with no change of the parameter. All results are unconditional.
-/
namespace Rudin.Span
open RudinABC
set_option exponentiation.threshold 1000
variable {n d N : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem obstruction (r : Rival n q a v) :
    q.natAbs < 10^954 ∧ (n < 28 → q.natAbs ≤ 10^660) := by
  obtain ⟨k,s,b,u,le,lo,hi,dv,es,t⟩ := descend_step r
  have h := Nat.le_of_dvd (show 0 < s by have := step_floor t; omega) dv
  have hs := short_step t es lo hi
  exact ⟨h.trans_lt hs.1,fun hn => h.trans (hs.2.1 (le.trans_lt hn))⟩

theorem clear_cut (h : 10^954 ≤ d ∨ (n < 28 ∧ 10^660 < d)) : Clear n d := by
  intro Q A w hd r
  have h₀ := obstruction r
  rw [hd] at h₀
  rcases h with h | ⟨l,h⟩
  · exact h₀.1.not_ge h
  · exact (h₀.2 l).not_gt h

theorem huge_bound (hN : 6 ≤ N) (hq : 0 < q)
    (hu : 10^954 ≤ effectiveStep q a) : QZ N q a ≤ QZ N 24 1 :=
  local_bound hN hq (clear_cut (Or.inl hu))

theorem huge_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hu : 10^954 ≤ effectiveStep q a) : QZ N q a < QZ N 24 1 := by
  apply lt_of_le_of_ne (huge_bound (by omega) hq hu)
  intro he
  obtain ⟨b,hb,rfl,rfl⟩ :=
    (local_scales hN hj hq (clear_cut (Or.inl hu))).mp he
  rw [effectiveStep,Int.gcd_def,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,show (24:ℤ).natAbs = 24 by decide,
    Nat.gcd_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by positivity)] at hu
  exact (by decide : ¬ (10:ℕ)^954 ≤ 24) hu

theorem width_small (hn : 4 ≤ n) (hu : n < 219) : pos n < 100*n := by
  have hh : ∀ i : Fin 219, 4 ≤ i.val → pos i.val < 100*i.val := by decide +kernel
  exact hh ⟨n,hu⟩ hn

theorem normalized_cut (hn : 4 ≤ n) (hu : n < 219)
    (hq : 0 < q) (hs : Squarefree (Int.gcd a q)) (big : 10^956 ≤ q.natAbs)
    (hN : N ≤ pos n+1) (hc : n < QZ N q a) : 10^954 ≤ effectiveStep q a := by
  obtain ⟨s,w,hl,c⟩ := extract hc
  obtain ⟨b,g,Q,A,u,hb,hg,hQ,he,_,cu,hq',ha',hw⟩ := c.compress_step hq
  have hb' : b*b ∣ Int.gcd a q := by
    have hs' : Int.gcd (q*(s:ℤ)+a) q = Int.gcd a q := by
      rw [add_comm,Int.gcd_add_mul_left_left]
    rw [←hs',ha',hq',Int.gcd_def,
      Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,
      Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rw [←sq,mul_pow]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h1 := Nat.isUnit_iff.mp (hs b hb')
  subst b
  have hle (i : ℕ) (hi : i ≤ n) : i ≤ u i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := cu.rise i (i+1) (by omega) hi
      omega
  have mg : g < 100 := by
    by_contra! h
    have := Nat.mul_le_mul h (hle n le_rfl)
    have := hw n le_rfl
    have := width_small hn hu
    omega
  rw [effectiveStep_shift] at he
  rw [he]
  by_contra! h
  have lt := Nat.mul_lt_mul_of_lt_of_le h mg.le (by decide)
  rw [show (10:ℕ)^954 * 100 = 10^956 by norm_num] at lt
  rw [hq',Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast,one_pow,mul_one] at big
  exact lt.not_ge big

theorem raw_rigidity (hn : 4 ≤ n) (hq : 0 < q) (hs : Squarefree (Int.gcd a q))
    (big : 10^956 ≤ q.natAbs) (hN : N ≤ pos n+1) (hc : n < QZ N q a) : False := by
  by_cases large : 219 ≤ n
  · have he := (rigidity (excludes large) hn hN hq hc).2
    have e := ((unscale hs).mp he).1
    rw [e] at big
    exact (by decide : ¬ (10:ℕ)^956 ≤ (24:ℤ).natAbs) big
  have cut := normalized_cut hn (by omega) hq hs big hN hc
  have he := (local_rigidity (clear_cut (Or.inl cut)) hn hN hq hc).2
  have e := ((unscale hs).mp he).1
  rw [e] at big
  exact (by decide : ¬ (10:ℕ)^956 ≤ (24:ℤ).natAbs) big

theorem raw_bound (hN : 6 ≤ N) (hq : 0 < q) (hs : Squarefree (Int.gcd a q))
    (big : 10^956 ≤ q.natAbs) : QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  exact le_of_not_gt (raw_rigidity hk hq hs big (Nat.le_succ_of_le hl))

theorem raw_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hs : Squarefree (Int.gcd a q)) (big : 10^956 ≤ q.natAbs) :
    QZ N q a < QZ N 24 1 := by
  obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
  have hi : 4 ≤ i := pos_strict.le_iff_le.mp (by rw [show pos 4=7 by decide]; omega)
  rw [reference_count]
  exact Nat.lt_succ_of_le (le_of_not_gt (raw_rigidity hi hq hs big le_rfl))

end Rudin.Span
