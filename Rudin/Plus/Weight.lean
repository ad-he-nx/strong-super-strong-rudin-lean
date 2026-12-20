module

public import Rudin.Plus.Support

@[expose] public section

/-!
For a K-hit primitive rival with 8 dividing the step, the adjusted
step has at least K-4 distinct prime divisors. Use the tail inequality
of Evan Sinclair Smith (Pivot.MiddleCenter), its tangent estimate
(Pivot.MiddleEdge) and the primorial argument of Pivot.MiddlePrimorial.
The two endpoints here depend on the actual support size.
-/
namespace RudinSmall.Plus.Support
open RudinShort RudinCompanion RudinMiddle RudinWindow Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem subset_weight {R s : ℕ} (many : 18 ≤ s) (V : Finset ℕ)
    (sub : V ⊆ R.primeFactors) (size : V.card=s) :
    ∃ U ⊆ V, U.card + 4 = s ∧ Real.log (product s : ℝ) ≤ ∑ p ∈ U, weight R p := by
  induction s,many using Nat.le_induction generalizing V with
  | base =>
    have small : (V.filter (· < 11)).card ≤ 4 :=
      (card_le_card (slab_subset (B:=11) sub (fun i _ => Nat.zero_le i))).trans (by decide)
    have enough : 14 ≤ (V.filter (fun i => ¬ i<11)).card := by
      have := V.card_filter_add_card_filter_not (· < 11)
      omega
    obtain ⟨U,hu,sz⟩ := Finset.exists_subset_card_eq enough
    have hu' : U ⊆ V := hu.trans (filter_subset _ _)
    have val := replacement (A:=11) (B:=62) (by decide) (hu'.trans sub)
      (fun p h => le_of_not_gt (mem_filter.mp (hu h)).2)
    rw [show (slab 11 62).card = 14 by decide +kernel,sz,sub_self,zero_mul,zero_add,
      show (∏ p ∈ slab 11 62,p) = product 18 by decide +kernel] at val
    exact ⟨U,hu',by omega,val⟩
  | succ s many ih =>
    have ne : V.Nonempty := card_pos.mp (by omega)
    let p := V.max' ne
    have mp : p ∈ V := V.max'_mem ne
    have lb : 3*(s+1) ≤ p+5 := by
      rw [←size]
      exact largest V sub (fun _ x => V.le_max' _ x)
    have lb' : 67 ≤ p := by
      by_contra! h
      have small : V ⊆ slab 0 67 := by
        intro j hj
        have := V.le_max' j hj
        change j ≤ p at this
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors (sub hj),
            Nat.zero_le _⟩
      have : V.card ≤ 18 := (card_le_card small).trans (by decide)
      omega
    obtain ⟨U,hu,sz,le⟩ := ih (V.erase p) ((erase_subset p V).trans sub)
      (by rw [card_erase_of_mem mp,size];omega)
    have fresh : p ∉ U := fun h => (notMem_erase p V) (hu h)
    have pos : 0 < product s := by
      clear * - many
      induction s with
      | zero => decide
      | succ n ih =>
        rw [product]
        apply Nat.mul_pos
        · by_cases h : 18 ≤ n
          · exact ih h
          · have hn : n=17 := by omega
            rw [hn];decide
        split <;> omega
    refine ⟨insert p U,insert_subset mp (hu.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem fresh];omega
    have fee : Real.log ((max 67 (3*(s+1)-5):ℕ):ℝ) ≤ weight R p := by
      unfold weight
      exact Real.log_le_log (by exact_mod_cast (show 0 < max 67 (3*(s+1)-5) by omega))
        (by exact_mod_cast (show max 67 (3*(s+1)-5) ≤ p by omega).trans (pp_lower (sub mp)))
    have feePos : 0 < max 67 (3*(s+1)-5) := by omega
    rw [sum_insert fresh,product,if_neg (by omega),Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]
    exact add_le_add fee le

theorem ends {l k s w : ℝ} (a : 22 ≤ l) (b : l ≤ k) (c : k ≤ 219)
    (d : 4 ≤ s)
    (hl : (s-4)*(l-5)*(logWindow l)^2 < (l-1-s)*w^2)
    (hr : (s-4)*(219-5)*(logWindow 219)^2 < (219-1-s)*w^2) :
    (s-4)*(k-5)*(logWindow k)^2 < (k-1-s)*w^2 := by
  have p := sub_nonneg.mpr d
  by_contra! rev
  rcases le_total ((s-4)*slope k) (w^2) with h|h
  · have t := below_curve a (a.trans b)
    linarith only [rev,hl,mul_le_mul_of_nonneg_left t p,
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]
  · have t := below_curve (by norm_num : (22:ℝ) ≤ 219) (a.trans b)
    linarith only [rev,hr,mul_le_mul_of_nonneg_left t p,
      mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr h)]

end
end RudinSmall.Plus.Support
