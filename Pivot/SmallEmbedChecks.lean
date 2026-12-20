module

public import Pivot.SmallEmbedPack

@[expose] public section

/-!
Optional adapters for separately checked arithmetic data. Tags may be
table membership proofs. The scale test intentionally starts at one.
The primitive test can carry any additional certificate data.
-/
set_option autoImplicit false
namespace RudinSmall

def MaskWitnesses (G : ℕ) (tag : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ B C D : ℕ, 0 < B → B < C → C < D → D ≤ 50 →
    (row G B C).testBit (50-D) = true →
    ∃ b c d h : ℕ, 0 < b ∧ b < c ∧ c < d ∧ 0 < h ∧ tag b c d h ∧ D = h*d ∧
      ((B = h*b ∧ C = h*c) ∨ (D-C = h*b ∧ D-B = h*c))

theorem quartets_of_witnesses {G : ℕ} {tag : ℕ → ℕ → ℕ → ℕ → Prop}
    (valid : ∀ b c d h : ℕ, 0 < b → b < c → c < d → 0 < h → h*d ≤ 50 →
      tag b c d h → Excluded b c d h)
    (complete : MaskWitnesses G tag) : Quartets G := by
  apply quartets_of_complete
  intro B C D B0 BC CD cap bit
  obtain ⟨b,c,d,h,b0,bc,cd,h0,found,diam,orient⟩ := complete B C D B0 BC CD cap bit
  have hd : h*d ≤ 50 := by rw [← diam]; exact cap
  exact ⟨b,c,d,h,b0,bc,cd,h0,valid b c d h b0 bc cd h0 hd found,diam,orient⟩

def testScales (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => test (k+1) && testScales test k

theorem testScales_apply {test : ℕ → Bool} {k : ℕ} (ok : testScales test k = true) :
    ∀ h : ℕ, 0 < h → h ≤ k → test h = true := by
  induction k with
  | zero =>
    intro h lo hi
    omega
  | succ k ih =>
    rw [testScales,Bool.and_eq_true] at ok
    intro h lo hi
    by_cases e : h = k+1
    · rw [e]
      exact ok.1
    exact ih ok.2 h lo (by omega)

theorem core_of_scale_checks {b c d : ℕ} (b0 : 0 < b) (bc : b < c) (cd : c < d)
    (test : ℕ → Bool)
    (valid : ∀ h : ℕ, 0 < h → h*d ≤ 50 → test h = true → Excluded b c d h)
    (checked : testScales test (50/d) = true) : CoreClear b c d := by
  refine ⟨b0,bc,cd,?_⟩
  intro h h0 hd
  have hi := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hd
  exact valid h h0 hd (testScales_apply checked h h0 hi)

theorem table_of_checks {α : Type} (data : List α) (shape : α → ℕ × ℕ × ℕ)
    (check : α → Bool)
    (valid : ∀ p : α, check p = true →
      CoreClear (shape p).1 (shape p).2.1 (shape p).2.2)
    (ok : data.all check = true) : TableClear (data.map shape) := by
  rw [List.all_eq_true] at ok
  apply table_of_cores
  intro b c d m
  obtain ⟨p,hp,e⟩ := List.mem_map.mp m
  have pass := valid p (ok p hp)
  rw [e] at pass
  exact pass

end RudinSmall
