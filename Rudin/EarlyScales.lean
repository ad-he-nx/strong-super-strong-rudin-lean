/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FinishEight

@[expose] public section


namespace Rudin
open Elliptic RudinABC

def ShortExclusion (n : ℕ) : Prop :=
  ∀ ⦃q a v⦄, Rival n q a v → Capped n q a v → False

theorem ShortExclusion.bounded {n : ℕ} (ht : ShortExclusion n) (hn : 4 ≤ n) (hu : n ≤ 300)
    {q a : ℤ} (hq : 0 < q) (hl : q ≤ 10^660) :
    QZ (pos n + 1) q a = QZ (pos n + 1) 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    rw [reference_count] at he
    exact (rigidity_bounded (n:=n) (fun _ _ _ hd r => ht r (r.short_cap hu (hd.trans hl)))
      hn le_rfl hq (by omega : n < QZ (pos n+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem ShortExclusion.excluded {n : ℕ} (ht : ShortExclusion n) (hc : Profile.Comparison) :
    Excluded n :=
  fun _ _ _ r => ht r (r.capped hc)

theorem ShortExclusion.maximum {n : ℕ} (ht : ShortExclusion n) (hn : 4 ≤ n)
    (hu : n ≤ 300) {q a : ℤ} (hq : 0 < q) (hl : q ≤ 10^660) :
    QZ (pos n+1) q a ≤ QZ (pos n+1) 24 1 := by
  by_contra! h
  have hh := h
  rw [reference_count] at hh
  obtain ⟨b,hb,rfl,rfl⟩ := (rigidity_bounded (n:=n)
    (fun _ _ _ hd r => ht r (r.short_cap hu (hd.trans hl))) hn le_rfl hq (by omega :
      n < QZ (pos n+1) q a)).2
  exact h.ne (scaled_count _ _ hb).symm

theorem ShortExclusion.scales {n : ℕ} (ht : ShortExclusion n) (hc : Profile.Comparison)
    (hn : 4 ≤ n) {q a : ℤ} (hq : 0 < q) :
    QZ (pos n + 1) q a = QZ (pos n + 1) 24 1 ↔
      ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    rw [reference_count] at he
    exact (rigidity (ht.excluded hc) hn le_rfl hq (by omega : n < QZ (pos n+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem unscale {q a : ℤ} (hs : Squarefree (Int.gcd a q)) :
    (∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2) ↔ q = 24 ∧ a = 1 := by
  constructor
  · rintro ⟨b,hb,rfl,rfl⟩
    have hd : b*b ∣ Int.gcd ((b:ℤ)^2) (24*(b:ℤ)^2) := by
      rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_two]
      exact Nat.dvd_gcd dvd_rfl (dvd_mul_left _ _)
    have h1 := Nat.isUnit_iff.mp (hs b hd)
    simp [h1]
  · rintro ⟨rfl,rfl⟩
    exact ⟨1,by decide,by norm_num,by norm_num⟩

end Rudin
