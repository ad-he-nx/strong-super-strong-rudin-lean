/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Endpoint
public import Rudin.Adaptive

@[expose] public section


namespace Rudin
open Test Signs Real Distances
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Rival.bounded_log (r : Rival n q a v) (hc : Profile.Comparison) :
    n < 300 ∧ log (q.natAbs:ℝ) < 1898 ∧
    (n < 152 → log (q.natAbs:ℝ) < 1718) ∧ (n < 12 → log (q.natAbs:ℝ) < 1146) := by
  have hn := lt_of_not_ge (fun h => exclude_300 hc.spectral.height n h r)
  refine ⟨hn,?_⟩
  rcases lt_or_ge n 12 with h₁|h₁
  · have hh := (r.finite_heights hc.spectral.height (by omega)).2.2 h₁
    exact ⟨by linarith,fun _ => by linarith,fun _ => hh⟩
  obtain ⟨hl,hu,hu'⟩ := width_table ⟨n,hn⟩ h₁
  have hp : (0:ℝ) < widthAt n := by exact_mod_cast (show 0 < widthAt n from hl)
  have he := adaptive_height hc.spectral r h₁ hn
  refine ⟨?_,?_,by omega⟩
  · have hx := Signs.log_cap (n:=461) (a:=62) (b:=7) (x:=6.14)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    have ht := log_le_log hp (by exact_mod_cast hu : (widthAt n:ℝ) ≤ (461:ℕ))
    have hy := ht.trans hx
    linarith only [hy,he]
  · intro hm
    have hx := Signs.log_cap (n:=239) (a:=166) (b:=21) (x:=5.48)
      (by decide) (by decide) (by decide +kernel) (by norm_num)
    have ht := log_le_log hp (by exact_mod_cast hu' hm : (widthAt n:ℝ) ≤ (239:ℕ))
    have hy := ht.trans hx
    linarith only [hy,he]

theorem Rival.endpoint_cap (r : Rival n q a v) (hc : Profile.Comparison) {j : ℕ}
    (hj : j ≤ v n) : log ((q:ℝ)*j+a) < 1932 := by
  obtain ⟨hn,h₁,h₂,h₃⟩ := r.bounded_log hc
  have hpos := r.many
  have hv : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hu := r.short.trans (pos_strict.monotone (show n ≤ 300 by omega))
  rw [show pos 300 = 33825 by decide] at hu
  have hx := Signs.log_cap (n:=33825) (a:=647) (b:=43) (x:=10.43)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  have ht := (log_le_log (by positivity : 0 < (v n:ℝ)) (by exact_mod_cast hu :
    (v n:ℝ) ≤ (33825:ℕ))).trans hx
  have hp : (4:ℝ) ≤ n := by exact_mod_cast hpos
  have hd : (0:ℝ) < n := by linarith
  apply lt_of_le_of_lt (r.log_value hj)
  rcases lt_or_ge n 12 with h₄|h₄
  · have hh := h₃ h₄
    have he : log (q.natAbs:ℝ)/n < 287 := (div_lt_iff₀ hd).mpr (by linarith)
    linarith only [ht,he,hh]
  rcases lt_or_ge n 152 with h₅|h₅
  · have hh := h₂ h₅
    have hl : (12:ℝ) ≤ n := by exact_mod_cast h₄
    have he : log (q.natAbs:ℝ)/n < 144 := (div_lt_iff₀ hd).mpr (by linarith)
    linarith only [ht,he,hh]
  have hl : (152:ℝ) ≤ n := by exact_mod_cast h₅
  have he : log (q.natAbs:ℝ)/n < 12.5 := (div_lt_iff₀ hd).mpr (by linarith)
  linarith only [ht,he,h₁]

end Rudin
