/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanClasses
public import Rudin.SpanFloor

@[expose] public section


/-! Explicit ranges implied by the endpoint-inclusive calculation. -/
namespace Rudin.Span
open RudinABC Layers Blocks
variable {n N M : ℕ} {a q : ℤ}

def Within (N : ℕ) (d : ℕ) : Prop :=
  (¬ Big (8*d)) ∨
  ¬ Necessary (QZ N 24 1) d

theorem Initial.constraints (init : Initial 21) {v : ℕ → ℕ} (r : Rival n q a v) :
    21 ≤ n ∧ n < 219 ∧ Necessary n q.natAbs ∧ 17 ≤ (oddSupport q.natAbs).card ∧
    ∀ d : ℕ, d ∣ q.natAbs → (∃ i : ℕ, d = 2^i) → d * oddFloor ≤ q.natAbs := by
  have H := restrictions13 r
  have lo : 21 ≤ n := le_of_not_gt (fun h => init _ r.many h r)
  have he : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have he' : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (by have := r.positive; omega)
  have nr : Rival n q.natAbs a.natAbs v := by rwa [he,he']
  exact ⟨lo,H.2.1,Blocks.necessary init nr,exact_threshold (H.2.2.2.2 lo)⟩

theorem Initial.local_clear (init : Initial 21) (hq : 0 < q) (h : Within N q.natAbs)
    (lt : n ≤ QZ N 24 1) : Clear n (effectiveStep q a) := by
  rcases h with low | bad
  · exact init.light hq low
  intro Q A w hd r
  exact bad ((init.constraints r).2.2.1.mono lt (by rw [hd];exact divides_effective q a))

theorem Initial.comparison (init : Initial 21) (hN : 6 ≤ N) (hq : 0 < q)
    (h : Within N q.natAbs) :
    QZ N q a ≤ QZ N 24 1 ∧
    (8 ≤ N → Jump N → (QZ N q a = QZ N 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)) :=
  ⟨local_bound hN hq (init.local_clear hq h le_rfl),
    fun l j => local_scales l j hq (init.local_clear hq h (Nat.sub_le _ _))⟩

theorem Initial.at_jump (init : Initial 21) (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (h : Within (N-1) q.natAbs) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  apply local_scales hN hj hq (init.local_clear hq h _)
  have f := count_next (N-1) 24 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at f
  omega

theorem within_light {d : ℕ} (h : (oddSupport d).card < 17 ∨ d < oddFloor) : Within N d := by
  apply Or.inl
  intro big
  obtain ⟨lo,cap⟩ := exact_threshold big
  have hn := cap 1 (one_dvd _) ⟨0,rfl⟩
  omega

theorem within_six {d : ℕ} (cp : d.Coprime 6) : Within N d := by
  apply Or.inr
  intro t
  rcases t.1 with h|h
  · have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [cp.gcd_eq_one] at this
    omega
  · have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
    rw [cp.gcd_eq_one] at this
    omega

theorem within_class {d : ℕ}
    (cut : N ≤ pos M) (miss : ¬ Necessary M d) : Within N d := by
  apply Or.inr
  intro t
  have le : QZ N 24 1 ≤ M := le_of_not_gt (fun x => cut.not_gt ((more_iff M N).mp x))
  exact miss (t.mono le dvd_rfl)

theorem within_range {d : ℕ} (h :
      (N ≤ 442 ∧ ¬ 24 ∣ d) ∨ (N ≤ 610 ∧ ¬ 8 ∣ d) ∨
      (N ≤ 2420 ∧ ¬ 4 ∣ d) ∨ (N ≤ 3725 ∧ ¬ 2 ∣ d) ∨
      (N ≤ 2795 ∧ ¬ 8 ∣ d ∧ ¬ 3 ∣ d) ∨
      (N ≤ 11572 ∧ ¬ 4 ∣ d ∧ ¬ 3 ∣ d)) : Within N d := by
  rcases h with ⟨hn,miss⟩|⟨hn,miss⟩|⟨hn,miss⟩|⟨hn,miss⟩|⟨hn,m,e⟩|⟨hn,m,e⟩
  · apply within_class (M:=34) (by rwa [show pos 34=442 by decide])
    intro t
    have := t.2.2.1 (by decide)
    have := t.2.2.2.1 (by decide)
    omega
  · exact within_class (M:=40) (by rwa [show pos 40=610 by decide])
      (fun t => miss (t.2.2.2.1 (by decide)))
  · exact within_class (M:=80) (by rwa [show pos 80=2420 by decide])
      (fun t => miss (t.2.2.2.2.1 (by decide)))
  · exact within_class (M:=99) (by rwa [show pos 99=3725 by decide])
      (fun t => miss (t.2.1 (by decide)))
  · exact within_class (M:=86) (by rwa [show pos 86=2795 by decide])
      (fun t => (t.2.2.2.2.2.1 (by decide)).elim m e)
  · exact within_class (M:=175) (by rwa [show pos 175=11572 by decide])
      (fun t => (t.2.2.2.2.2.2 (by decide)).elim m e)

end Rudin.Span
