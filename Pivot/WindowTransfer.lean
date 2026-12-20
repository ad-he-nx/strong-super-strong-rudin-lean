module

public import Pivot.WindowParity
public import Pivot.WindowPrefix

@[expose] public section

/-!
Outer transfer with explicit inputs. The minimal-length argument is the
strong induction below. The branch on the five-hit box includes N = 6
without requiring that any particular endpoint be a hit.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinPivotTransfer

namespace RudinWindow

theorem bits {q : ℕ} (hq : 0 < q) (logq : Real.log (q:ℝ) < 2195) : q < 2^3200 := by
  have gap : Real.log (q:ℝ) < Real.log ((2:ℝ)^3200) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [logq,Real.log_two_gt_d9]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp gap

theorem Early.restrict {B C : ℕ} (h : Early B) (le : C ≤ B) : Early C := by
  intro K q a lo hi two bound
  exact h K q a lo hi two (bound.trans (Nat.pow_le_pow_right (by decide) le))

/-- Strict span and the actual default-window range. -/
def LowerShort : Prop :=
  ∀ N q a : ℕ, 0 < N → 0 < q → 0 < a → q.Coprime a → q ≠ 24 → 8 ∣ q →
    22 ≤ Q N q a → Q N q a ≤ 219 → 8*(N-1) < 3*(Q N q a)^2 → 4*10^23 ≤ q

theorem Lower.short (h : Lower) : LowerShort := by
  intro N q a pos hq ha cop ne eight lo _ span
  exact h N q a pos hq ha cop ne eight lo span.le

theorem Row.impossible {K N q a : ℕ} (r : Row K N q a)
    (early : Early 3200) (profile : Default) (lower : LowerShort) (sharp : PS4) (late : Late)
    (few : K ≤ 1999) (ne : q ≠ 24) : False := by
  have len := length r.strict
  have hq := r.good.1
  have ha := r.good.2.1
  have cop := r.good.2.2.1
  have width := r.width
  have wide (i : Fin K) : 8*r.n i < 3*K^2 := by
    have := r.bound i
    omega
  by_cases top : 220 ≤ K
  · exact late N q a r.hN r.good ne r.eight (by rw [r.score]; exact top)
      (by rw [r.score]; exact few) (by rw [r.score]; exact len)
      r.endpoints.1 r.endpoints.2 (by rw [r.score]; exact r.strict)
  have bound := (bits hq (sharp K q a r.many (by omega) hq ha cop r.n r.mono wide
    (odd_hits cop r.even r.hit))).le
  by_cases small : K ≤ 21
  · refine early K q a r.many small r.step bound ha cop (Or.inr r.eight) r.n r.mono ?_
      (fun i => (r.bound i).trans_le len) r.hit
    intro i zero
    exact (congrArg r.n (show i = r.lo from Fin.ext zero)).trans r.first
  have lo : 22 ≤ K := by omega
  have big := lower N q a (lt_of_lt_of_le (by decide) r.hN) hq ha cop ne r.eight
    (by rw [r.score]; exact lo) (by rw [r.score]; omega) (by rw [r.score]; omega)
  obtain ⟨b,pos,copb,s,inc,start,limits,hits⟩ :=
    rank_prefix r.n lo (by omega) len r.mono r.bound r.hit r.good
  exact profile q b big bound pos copb (Or.inr r.eight) s inc start limits hits

end RudinWindow

namespace RudinsConjecture
open RudinWindow

theorem rudins_conjecture_strong_of_data_short (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (lower : LowerShort) (sharp : PS4) (late : Late) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    obtain ⟨five,few,_,_,ne,_⟩ := strict_box_of_data height hN good strict
    have len := length strict
    by_cases tiny : Q N q a ≤ 12
    · have short := len.trans (twelve tiny)
      obtain ⟨n,mono,hits,inside,_⟩ := short_five (q:=q) (a:=a) hN rfl strict
      have cap := power n q a good.1 good.2.1 good.2.2.1 mono hits (by omega)
      exact strict.not_ge (base N q a hN short good ne cap five tiny len)
    obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
    let r : Row (Q N q a) N q a :=
      ⟨hN,ih,good,rfl,strict,by omega,n,mono,fun i => (marks i).1,fun i => (marks i).2⟩
    exact r.impossible early profile lower sharp late few ne

theorem rudins_conjecture_strong_of_data_windows (height : RudinPivot.DataEstimate)
    (power : BasePower) (base : Base) (early : Early 3200) (profile : Default)
    (lower : Lower) (sharp : PS4) (late : Late) (N : ℕ) (hN : 6 ≤ N) :
    Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_data_short height power base early profile lower.short sharp late N hN

end RudinsConjecture
