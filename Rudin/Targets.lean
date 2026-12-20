/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Primitive

@[expose] public section


/-! The exact maxima and jump assertions. The sufficiency and necessity of
excluding primitive short chains do not rely on any height estimates. -/
namespace Rudin
open RudinABC

def Counts (N : ℕ) : Set ℕ := {m | ∃ q a : ℤ, 0 < q ∧ QZ N q a = m}
noncomputable def Qmax (N : ℕ) := sSup (Counts N)

theorem attained (N : ℕ) : Qmax N ∈ Counts N := by
  apply Nat.sSup_mem
  · exact ⟨_,24,1,by norm_num,rfl⟩
  · refine ⟨N, ?_⟩
    rintro _ ⟨q,a,_,rfl⟩
    exact QZ_le_length _ _ _

theorem le_Qmax (N : ℕ) {q : ℤ} (a : ℤ) (hq : 0 < q) : QZ N q a ≤ Qmax N := by
  apply le_csSup (s := Counts N)
  · refine ⟨N, ?_⟩
    rintro _ ⟨q',a',_,rfl⟩
    exact QZ_le_length _ _ _
  · exact ⟨q,a,hq,rfl⟩

def Strong : Prop := ∀ N : ℕ, 6 ≤ N → Qmax N = QZ N 24 1

def SuperStrong : Prop :=
  ∀ (N : ℕ) (q a : ℤ), 8 ≤ N → Jump N → 0 < q → Squarefree (Int.gcd a q) →
    (QZ N q a = Qmax N ↔ q = 24 ∧ a = 1)

/-- Full classification at jumps, before quotienting by common squares. -/
def AllScales : Prop :=
  ∀ (N : ℕ) (q a : ℤ), 8 ≤ N → Jump N → 0 < q →
    (QZ N q a = Qmax N ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2)

def SpanLaw : Prop := ∀ n : ℕ, 4 ≤ n → Excluded n

theorem scaled_count (N b : ℕ) (hb : 0 < b) :
    QZ N (24*(b:ℤ)^2) ((b:ℤ)^2) = QZ N 24 1 := by
  unfold QZ
  congr 1
  ext i
  rw [mem_squareIndices,mem_squareIndices,
    show 24*(b:ℤ)^2*(i:ℤ)+(b:ℤ)^2=(b:ℤ)^2*(1:ℕ)*(24*(i:ℤ)+1) by push_cast; ring,
    isSquare_sq_mul_squarefree_iff hb (by simp : Squarefree (1:ℕ))]
  simp only [Nat.cast_one,one_mul,pow_two,IsSquare]

/-- At each individual length only one subscript needs to be excluded. -/
theorem sharp_at {N : ℕ} (hN : 6 ≤ N) (h : Excluded (QZ N 24 1)) :
    Qmax N = QZ N 24 1 := by
  obtain ⟨q,a,hq,he⟩ := attained N
  apply le_antisymm _ (le_Qmax N 1 (by norm_num : (0:ℤ) < 24))
  by_contra! hbad
  let k := QZ N 24 1
  have hk : 4 ≤ k := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos k := le_of_not_gt fun hlt => (lt_irrefl k) ((more_iff k N).mpr hlt)
  have hcount : k < QZ N q a := he.symm ▸ hbad
  have := (rigidity (n := k) h hk (Nat.le_succ_of_le hl) hq hcount).1
  omega

theorem strong_of_span (E : SpanLaw) : Strong := by
  intro N hN
  apply sharp_at hN
  exact E _ ((more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega))

theorem allScales_of_span (E : SpanLaw) : AllScales := by
  intro N q a hN hj hq
  rw [strong_of_span E N (by omega)]
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := by
      by_contra! hu
      have hh := pos_strict.monotone (show i ≤ 3 by omega)
      rw [show pos 3 = 5 by decide] at hh
      omega
    rw [reference_count] at h
    exact (rigidity (E i hi) hi le_rfl hq (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem super_of_span (E : SpanLaw) : SuperStrong := by
  intro N q a hN hj hq hs
  rw [allScales_of_span E N q a hN hj hq]
  constructor
  · rintro ⟨b,hb,rfl,rfl⟩
    have hd : b*b ∣ Int.gcd ((b:ℤ)^2) (24*(b:ℤ)^2) := by
      rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_two]
      exact Nat.dvd_gcd dvd_rfl (dvd_mul_left _ _)
    have h1 := Nat.isUnit_iff.mp (hs b hd)
    simp [h1]
  · rintro ⟨rfl,rfl⟩
    exact ⟨1,by decide,by norm_num,by norm_num⟩

theorem Rival.many_hits {n : ℕ} {q a : ℤ} {v : ℕ → ℕ} (r : Rival n q a v) :
    n < QZ (pos n + 1) q a := by
  have h : (Finset.range (n+1)).card ≤ (squareIndices (pos n + 1) q a).card := by
    apply Finset.card_le_card_of_injOn v
    · intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (mem_squareIndices _ _ _ _).mpr
        ⟨Nat.lt_succ_of_le ((r.le hi' le_rfl).trans r.short),r.hit _ hi'⟩
    · intro i hi j hj he
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with hl|hl|hl
      · exact ((r.rise i j hl hj').ne he).elim
      · exact hl
      · exact ((r.rise j i hl hi').ne he.symm).elim
  rw [Finset.card_range] at h
  exact h

theorem span_iff : SpanLaw ↔ Strong ∧ SuperStrong := by
  refine ⟨fun E => ⟨strong_of_span E,super_of_span E⟩, ?_⟩
  rintro ⟨hA,hB⟩ n hn q a v r
  have hm := pos_strict.monotone hn
  rw [show pos 4 = 7 by decide] at hm
  have hq : 0 < q := by have := r.step; omega
  have he : QZ (pos n + 1) q a = Qmax (pos n + 1) := by
    apply le_antisymm (le_Qmax _ _ hq)
    rw [hA _ (by omega),reference_count]
    exact r.many_hits
  have hs : Squarefree (Int.gcd a q) := by
    rw [Int.isCoprime_iff_gcd_eq_one.mp r.primitive]; simp
  exact r.other (((hB _ _ _ (by omega) ((jump_iff _).mpr ⟨n,rfl⟩) hq hs).mp he).1)

/-- The positive-integer formulation in UP0621, including attainment. -/
theorem positive_maximum (h : Strong) (N : ℕ) (hN : 6 < N) :
    IsGreatest {m : ℕ | ∃ q a : ℤ, 0 < q ∧ 0 < a ∧ QZ N q a = m} (QZ N 24 1) := by
  refine ⟨⟨24,1,by decide,by decide,rfl⟩, ?_⟩
  rintro _ ⟨q,a,hq,_,rfl⟩
  exact (le_Qmax N a hq).trans_eq (h N hN.le)

end Rudin
