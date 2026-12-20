module

public import Pivot.DetSlots
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Count distinct polynomial and odd prime labels in a full matrix. -/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open RudinMiddle Real
variable {K R a : ℕ}

theorem Tag.at_two (t : Tag K R) (h : t.priority = 2) :
    t = Tag.root t.expNum := by
  cases t <;> simp [Tag.expNum,Tag.priority] at h ⊢

theorem Tag.at_one (t : Tag K R) (h : t.priority = 1) :
    t = Tag.constant ∨ ∃ p, t = Tag.prime p := by
  cases t <;> simp [Tag.priority] at h ⊢

theorem Tag.key_inj {t u : Tag K R} (ht : t.priority = 1) (hu : u.priority = 1)
    (e : t.key = u.key) : t = u := by
  rcases t.at_one ht with rfl | ⟨p,rfl⟩ <;> rcases u.at_one hu with rfl | ⟨q,rfl⟩
  · rfl
  · exact ((Nat.prime_of_mem_primeFactors q.property).ne_one e.symm).elim
  · exact ((Nat.prime_of_mem_primeFactors p.property).ne_one e).elim
  · exact congrArg Tag.prime (Subtype.ext e)

namespace Pack
variable {r : Marks K R a} (s : Pack r)

theorem root_inj :
    Set.InjOn (fun i => (s.f i).expNum) (s.slots 2 : Set (Fin K)) := by
  intro i hi j hj e
  apply s.injective
  exact ((s.f i).at_two (s.slot_spec.mp hi)).trans
    ((congrArg Tag.root e).trans ((s.f j).at_two (s.slot_spec.mp hj)).symm)

theorem roots_le : (s.slots 2).card ≤ 9 := by
  rw [← Finset.card_image_of_injOn s.root_inj]
  simpa only [Fintype.card_fin] using
    ((s.slots 2).image (fun i => (s.f i).expNum)).card_le_univ

theorem powers_le : (∑ i ∈ s.slots 2, (s.f i).expNum.val) ≤ 36 := by
  calc
    _ = ∑ j ∈ (s.slots 2).image (fun i => (s.f i).expNum), j.val :=
      (Finset.sum_image s.root_inj).symm
    _ ≤ ∑ j : Fin 9, j.val := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 36 := by norm_num [Fin.sum_univ_succ]

def keys : Finset ℕ := (s.slots 1).image (fun i => (s.f i).key)

theorem keys_card : s.keys.card = (s.slots 1).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj e
  exact s.injective (Tag.key_inj (s.slot_spec.mp hi) (s.slot_spec.mp hj) e)

theorem cover : K ≤ (s.slots 0).card+(s.slots 1).card+(s.slots 2).card := by
  have h : (Finset.univ : Finset (Fin K)) ⊆ s.slots 0 ∪ s.slots 1 ∪ s.slots 2 := by
    intro i _
    simp only [Finset.mem_union,s.slot_spec]
    cases s.f i <;> simp [Tag.priority]
  have b := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,Fintype.card_fin] at b
  exact b.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

def oddKeys : Finset ℕ := (s.keys.erase 1).erase 2

theorem odd_spec {p : ℕ} (hp : p ∈ s.oddKeys) :
    p.Prime ∧ 3 ≤ p ∧ ∃ (k : Fin K) (h : p ∈ R.primeFactors), s.f k = .prime ⟨p,h⟩ := by
  obtain ⟨h2,g⟩ := Finset.mem_erase.mp hp
  obtain ⟨h1,h⟩ := Finset.mem_erase.mp g
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp h
  rcases (s.f k).at_one (s.slot_spec.mp hk) with f | ⟨q,f⟩
  · rw [f] at e
    exact (h1 e.symm).elim
  rcases q with ⟨q,hq⟩
  rw [f] at e
  change q = p at e
  subst p
  have prime := Nat.prime_of_mem_primeFactors hq
  exact ⟨prime,by have := prime.two_le; omega,k,hq,f⟩

theorem choose (m5 : 0.96*(K:ℝ)*log K < log R) :
    ∃ S ⊆ s.oddKeys, S.card+15=K := by
  have a : s.keys.card-1 ≤ (s.keys.erase 1).card := Finset.pred_card_le_card_erase
  have b : (s.keys.erase 1).card-1 ≤ s.oddKeys.card := Finset.pred_card_le_card_erase
  have h : K-15 ≤ s.oddKeys.card := by
    have := s.keys_card
    have := s.cover
    have := s.roots_le
    have := s.few m5
    omega
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq h
  exact ⟨S,sub,by have := r.many; omega⟩

end Pack
end RudinDet
