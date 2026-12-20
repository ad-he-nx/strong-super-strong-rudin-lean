module

public import Pivot.BlockPrefix
public import Pivot.BlockDeterminant
public import Pivot.WindowApplication

@[expose] public section

/-! Replace the averaged height and default profile by a direct height and
an extended profile. All hypotheses below are explicit. -/
set_option autoImplicit false
noncomputable section
open Real RudinsConjecture RudinPivotTransfer

namespace RudinWindow

lemma M5.step {K q : ℕ} (lo : 220 ≤ K) (pos : 0 < q) (dv : 8 ∣ q)
    (bound : 0.96*(K:ℝ)*log (K:ℝ) < log ((q/4 : ℕ):ℝ)) : 4*10^23 ≤ q := by
  have large : (220:ℝ) ≤ K := by exact_mod_cast lo
  have e := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ K by linarith only [large])
  have t : log 10 ≤ 3 := by beal_num
  have top : log ((10:ℝ)^23) < log ((q/4 : ℕ):ℝ) := by
    rw [log_pow, Nat.cast_ofNat]
    have u := mul_le_mul large (two_le.trans e) (by norm_num) (by positivity)
    linarith only [bound,u,t]
  have small : 0 < q/4 := by omega
  have low : 10^23 ≤ q/4 := by
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp top.le
  omega

theorem Row.block {K N q a : ℕ} (r : Row K N q a) (few : K ≤ 1999) (ne : q ≠ 24)
    (early : Early 16000) (profile : Extended)
    (m4 : M4) (m5 : M5) (det : PS5AfterM5) : False := by
  have len := length r.strict
  have hq := r.good.1
  have ha := r.good.2.1
  have cop := r.good.2.2.1
  have width := r.width
  have up (z : ℝ) := RudinPivot.Block.upper (z:=z) r.hN r.good r.even r.score r.strict
  by_cases top : 402 ≤ K
  · have high : (402:ℝ) ≤ K := by exact_mod_cast top
    obtain ⟨S,size,ps,ineq⟩ := det.apply m5 N q a K r.hN hq ha cop ne r.eight r.score.symm
      (by omega) few len r.endpoints.1 r.endpoints.2
    exact (up _ (sub_nonneg.mpr high) (by linarith)).not_ge
      ((long_floor top few size ps).trans ineq)
  have hi : K ≤ 401 := by omega
  have u : log (q:ℝ) < 4780 := by
    have v := up 0 le_rfl (by rw [add_zero]; exact_mod_cast (show K ≤ 402 by omega))
    simpa only [mul_zero,add_zero] using v
  have cap : q ≤ 2^7500 := (RudinPivot.Block.bits hq u).le.trans
    (Nat.pow_le_pow_right (by decide) (by decide))
  by_cases small : K ≤ 21
  · refine early.restrict (show 7500 ≤ 16000 by decide) K q a r.many small r.step cap ha cop
      (Or.inr r.eight) r.n r.mono ?_ (fun i => (r.bound i).trans_le len) r.hit
    intro i zero
    exact (congrArg r.n (show i = r.lo from Fin.ext zero)).trans r.first
  have lo : 22 ≤ K := by omega
  have wide (i : Fin K) : 8*r.n i < 3*K^2 := by
    have := r.bound i
    omega
  have hits := odd_hits cop r.even r.hit
  have big : 4*10^23 ≤ q := by
    by_cases mid : K ≤ 219
    · exact step_of_support hq r.eight (m4 K q a lo mid hq ha cop ne r.eight r.n r.mono wide hits)
    have l : 220 ≤ K := by omega
    exact M5.step l hq r.eight (m5 K q a l few hq ha cop ne r.eight r.n r.mono wide hits)
  exact profile.exclude big cap r.eight r.n lo hi len r.mono r.bound r.hit r.good

end RudinWindow

namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_blocks
    (base : Base) (early : Early 16000) (profile : Extended)
    (support : M4) (size : M5) (det : PS5AfterM5)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    obtain ⟨five,few,_,_,ne,_⟩ := strict_box_of_data (fun d => RudinPivot.estimate d) hN good strict
    have len := length strict
    by_cases tiny : Q N q a ≤ 12
    · have short := len.trans (twelve tiny)
      obtain ⟨n,mono,hits,inside,_⟩ := short_five (q:=q) (a:=a) hN rfl strict
      have cap := RudinPivot.base_power n q a good.1 good.2.1 good.2.2.1 mono hits (by omega)
      exact strict.not_ge (base N q a hN short good ne cap five tiny len)
    obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
    let r : Row (Q N q a) N q a :=
      ⟨hN,ih,good,rfl,strict,by omega,n,mono,fun i => (marks i).1,fun i => (marks i).2⟩
    exact r.block few ne early profile support size det

end RudinsConjecture
