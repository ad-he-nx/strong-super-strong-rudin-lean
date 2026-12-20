module

public import Pivot.Packets

@[expose] public section

/-! The eight-divisible result implies a comparison for every even step. -/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinWindow RudinPivotTransfer

namespace RudinFold

theorem twice {N q a : ℕ} (good : IsNontrivial q a)
    (even : 2 ∣ q) (short : ¬ 8 ∣ q) (pos : 0 < Q N q a) :
    ∃ b, IsNontrivial (2*q) b ∧ Q N q a ≤ Q N (2*q) b := by
  obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
  let z : Fin (Q N q a) := ⟨0,pos⟩
  let c := n z % 2
  let b := q*c+a
  have same (i : Fin (Q N q a)) : n i % 2 = c :=
    same_parity good.2.2.1 even short (marks i).2 (marks z).2
  have cp : q.Coprime b := (Nat.coprime_mul_left_add_right q a c).mpr good.2.2.1
  have valid : IsNontrivial (2*q) b := by
    have hq := good.1
    refine ⟨by omega,good.2.1.trans (Nat.le_add_left _ _),
      Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.of_dvd_left even cp,cp⟩,?_⟩
    intro e
    have one : 2*q=1 := congrArg Prod.fst e
    omega
  refine ⟨b,valid,?_⟩
  let I : Finset (Fin (Q N q a)) := Finset.univ
  have bound (i) (_ : i ∈ I) : n i/2 < N := (Nat.div_le_self _ _).trans_lt (marks i).1
  have hit (i) (_ : i ∈ I) : IsSquare ((2*q)*(n i/2)+b) := by
    unfold b
    rw [reindex (same i)]
    exact (marks i).2
  have inj (i) (_ : i ∈ I) (j) (_ : j ∈ I) (e : n i/2 = n j/2) : i = j := by
    apply mono.injective
    have si := same i
    have sj := same j
    omega
  have h := count_image I _ bound hit inj
  unfold I at h
  rwa [Finset.card_univ,Fintype.card_fin] at h

theorem even_bounds {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (even : 2 ∣ q) (strict : Q N 24 1 < Q N q a) :
    Q N q a ≤ 401 ∧ q < 2^6900 := by
  by_cases eight : 8 ∣ q
  · exact eight_bounds hN good eight strict
  obtain ⟨b,hb,le⟩ := twice good even eight (Nat.zero_le _ |>.trans_lt strict)
  have strong := strict.trans_le le
  have up : Q N (2*q) b ≤ 401 ∧ 2*q < 2^6900 := by
    by_cases more : 8 ∣ 2*q
    · exact eight_bounds hN hb more strong
    obtain ⟨c,hc,le'⟩ :=
      twice hb (dvd_mul_right _ _) more (Nat.zero_le _ |>.trans_lt strong)
    have top : 8 ∣ 2*(2*q) := by omega
    have u := eight_bounds hN hc top (strong.trans_le le')
    exact ⟨le'.trans u.1,(show 2*q ≤ 2*(2*q) by omega).trans_lt u.2⟩
  exact ⟨le.trans up.1,(show q ≤ 2*q by omega).trans_lt up.2⟩

end RudinFold
