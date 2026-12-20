/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Refined

@[expose] public section


/-! Any four consecutive gaps give a usable five-hit configuration.
Allowing the unrestricted-index estimate improves both finite cutoffs. -/
namespace Rudin
open Distances Real

theorem Distances.HeightInput.close (h : HeightInput) {s : Shape} {q A : ℕ}
    (hv : Valid s q A) (hq : s.span^2 < q) (hA : q*s.span < A) :
    log (q:ℝ) < 272.575 * log (s.span:ℝ) + 224.14 := by
  obtain ⟨j,hb⟩ := s.balanced hv.positive hv.primitive
  obtain ⟨M,H,hi⟩ := h s _ _ hv hq _ hb
  rw [extra,ite_eq_left hA] at hi
  have hp := s.pos
  have hp' := hv.step
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ s.span from hp) : (1:ℝ) ≤ s.span)
  have hg := geometry hv le_rfl hb M H
  have hr : log (q:ℝ) + log (s.span:ℝ) < 2*(s.data j q A M H).X := by
    have hu : q*s.span < s.value q A j := by unfold Shape.value; omega
    have hh := log_lt_log (by positivity : 0 < (q:ℝ)*s.span)
      (by exact_mod_cast hu : (q:ℝ)*s.span < s.value q A j)
    rw [log_mul (by positivity) (by positivity)] at hh
    simp only [Shape.data]
    linarith only [hh]
  have hg' : Geometric (log (q:ℝ) + log (s.span:ℝ)) (log (s.span:ℝ))
      (s.data j q A M H) := { hg with root := hr }
  linarith only [refined_height hl le_rfl hg' hi]

theorem Distances.HeightInput.general (h : HeightInput) {s : Shape} {q A : ℕ}
    (hv : Valid s q A) :
    log (q:ℝ) < 282.331 * log (s.span:ℝ) + 236.28 := by
  have hp := s.pos
  have hq := hv.step
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ s.span from hp) : (1:ℝ) ≤ s.span)
  rcases le_or_gt q (s.span^2) with he|he
  · have hh := log_le_log (by positivity : 0 < (q:ℝ)) (by exact_mod_cast he : (q:ℝ) ≤ (s.span:ℝ)^2)
    rw [log_pow] at hh
    push_cast at hh
    linarith only [hh,hl]
  have hh := h.bound hv he
  unfold extra at hh
  split at hh <;> linarith only [hh,hl,log_two_lt_d9]

/-- Divide the first 4 floor(n/4) gaps into disjoint sets of four.
One block has span no greater than the integer average. -/
theorem Chain.shortest {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (h : Chain n q a v)
    (hn : 4 ≤ n) : ∃ i, i+4 ≤ n ∧ v (i+4) ≤ v i + v n/(n/4) := by
  let L := v n/(n/4)
  by_contra! hbad
  have grow (j : ℕ) (hj : 4*j ≤ n) : j*(L+1) ≤ v (4*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hbad (4*j) (by omega)
      have := ih (by omega)
      rw [Nat.succ_mul,show 4*(j+1) = 4*j+4 by omega]
      unfold L at *
      omega
  have hx := (grow (n/4) (by omega)).trans (h.le (by omega) le_rfl)
  have hh := Nat.div_lt_iff_lt_mul (show 0 < n/4 by omega) |>.mp (show v n/(n/4) < L+1 by omega)
  rw [mul_comm] at hx
  omega

set_option maxHeartbeats 1300000 in
theorem average_table : ∀ n : Fin 313, 4 ≤ n.val →
    pos n.val / (n.val/4) ≤ 473 ∧
    (n.val < 152 → pos n.val / (n.val/4) ≤ 233) ∧
    (n.val < 12 → pos n.val / (n.val/4) ≤ 25) := by
  decide +kernel

theorem Rival.finite_heights {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (r : Rival n q a v)
    (h : HeightInput) (hn : n < 313) :
    log (q.natAbs:ℝ) < 1975.44 ∧ (n < 152 → log (q.natAbs:ℝ) < 1776) ∧
      (n < 12 → log (q.natAbs:ℝ) < 1146) := by
  obtain ⟨i,hi,hv⟩ := r.shortest r.many
  obtain ⟨s,A,hs,he,_⟩ := window r.toChain (by have := r.step; omega) r.positive r.primitive hi
  have hh := h.general hs
  have hu : s.span ≤ pos n / (n/4) :=
    (show s.span ≤ v n / (n/4) by omega).trans (Nat.div_le_div_right r.short)
  obtain ⟨h₁,h₂,h₃⟩ := average_table ⟨n,hn⟩ r.many
  have lower := s.pos
  have logcap (d : ℕ) (hd : pos n / (n/4) ≤ d) := log_le_log
    (by positivity : 0 < (s.span:ℝ)) (by exact_mod_cast hu.trans hd : (s.span:ℝ) ≤ d)
  refine ⟨?_,?_,?_⟩
  · have hc := Signs.log_cap (n:=473) (a:=311) (b:=35) (x:=6.16)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [hh,(logcap 473 h₁).trans hc]
  · intro hm
    have hc := Signs.log_cap (n:=233) (a:=118) (b:=15) (x:=5.453)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [hh,(logcap 233 (h₂ hm)).trans hc]
  · intro hm
    have hc := Signs.log_cap (n:=25) (a:=144) (b:=31) (x:=3.22)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [hh,(logcap 25 (h₃ hm)).trans hc]

end Rudin
