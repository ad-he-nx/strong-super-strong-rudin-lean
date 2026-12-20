/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Spectral

@[expose] public section


namespace Rudin.Test
open Real Distances

def exponent (n : ℕ) :=
  if n = 4 then 336 else if n = 5 then 403 else if n = 6 then 430
  else if n < 12 then 493 else if n < 152 then 766 else 853

def tightTest := box 4 313 (fun n => 10^exponent n)

theorem logwidth {n t : ℕ} (hm : 4 ≤ n) (hn : n < 313) (ht : 0 < t)
    (hu : t ≤ pos n / (n/4)) : 282.331 * log (t:ℝ) + 224.14 < exponent n * 2.30258 := by
  obtain ⟨h₁,h₂,h₃⟩ := average_table ⟨n,hn⟩ hm
  have up (d : ℕ) (hd : pos n / (n/4) ≤ d) := log_le_log
    (by positivity : 0 < (t:ℝ)) (by exact_mod_cast hu.trans hd : (t:ℝ) ≤ d)
  unfold exponent
  split_ifs with h4 h5 h6 hs hm <;> push_cast
  · have hc := Signs.log_cap (n:=7) (a:=73) (b:=26) (x:=1.9462)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 7 (by rw [h4]; decide)).trans hc]
  · have hc := Signs.log_cap (n:=12) (a:=527) (b:=147) (x:=2.485)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 12 (by rw [h5]; decide)).trans hc]
  · have hc := Signs.log_cap (n:=15) (a:=168) (b:=43) (x:=2.7084)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 15 (by rw [h6]; decide)).trans hc]
  · have hc := Signs.log_cap (n:=25) (a:=144) (b:=31) (x:=3.22)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 25 (h₃ hs)).trans hc]
  · have hc := Signs.log_cap (n:=233) (a:=118) (b:=15) (x:=5.453)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 233 (h₂ hm)).trans hc]
  · have hc := Signs.log_cap (n:=473) (a:=311) (b:=35) (x:=6.16)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    linarith only [(up 473 h₁).trans hc]

theorem tight_limit {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (h : SpectralInput) (r : Rival n q a v) :
    n < 313 ∧ q.natAbs < 10^exponent n := by
  have hn : n < 313 := lt_of_not_ge fun hl => h.large hl r
  obtain ⟨i,hi,hv⟩ := r.shortest r.many
  obtain ⟨s,A,hs,he,_⟩ := window r.toChain (by have := r.step; omega) r.positive r.primitive hi
  have hu : s.span ≤ pos n / (n/4) :=
    (show s.span ≤ v n / (n/4) by omega).trans (Nat.div_le_div_right r.short)
  exact ⟨hn,log_decimal hs.step ((h.general hs).trans (logwidth r.many hn s.pos hu))⟩

theorem tight_iff (h : SpectralInput) : tightTest = true ↔ Strong ∧ SuperStrong := by
  rw [←span_iff]
  constructor
  · intro ht n _ q a v r
    obtain ⟨m,_,hs,r'⟩ := r.shortest_prefix
    obtain ⟨hm,hq⟩ := tight_limit h r'
    have hl := four_min (by have := r.step; omega : 0 < q.natAbs) r.four_columns
    apply box_iff.mp ht m q.natAbs r'.many hm hl hq hs a v
    rwa [Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ q)]
  · intro he
    apply box_iff.mpr
    exact fun n _ hn _ _ _ _ _ _ r => he n hn r

end Rudin.Test
