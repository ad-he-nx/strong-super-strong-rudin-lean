/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Deficit
public import Rudin.Heights

@[expose] public section


namespace Rudin.Distances.Local
open Finset Real
noncomputable section

theorem deficit_mean (r : Choice → Edges) (g : Choice → Fin 3 → ℝ) :
    mean (fun e => deficit (r e) (g e)) =
      rate * avg (fun e => normalized (r e)) - avg g := by
  have he (e) : deficit (r e) (g e) = (1/3) *
      ((rate * normalized (r e) 0 - g e 0) + (rate * normalized (r e) 1 - g e 1) +
        (rate * normalized (r e) 2 - g e 2)) := by unfold deficit; ring
  simp only [he,mean_mul,mean_add,mean_sub,avg]
  ring

theorem Fiber.deficit_bound {F : Type*} [Field F] [CharZero F] {s : Shape} {q A p : ℕ}
    {i : Fin 3} (v : Fiber s i q A p F) (hp : 5 ≤ p) (g : Choice → Fin 3 → ℝ)
    (hg : ∀ e, Gain (ord p (s.U i)) (v.edge e) (g e)) :
    rate*v.place.mass - avg g ≤ theta/2 * ord p (s.U i) +
      (rate/6+11*theta/36)*ord p (s.V i) := by
  change rate*avg (fun e => normalized (v.edge e)) - avg g ≤ _
  rw [←deficit_mean]
  by_cases hu : 2 ≤ ord p (s.U i)
  · have hh := mean_mono (fun e => (hg e).coarse (v.peak e) hu)
    rw [mean_const] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg
      (by rw [rate,theta_value]; norm_num) (ord_nonneg _ _)))
  · have h₁ : ord p (s.U i) ≤ 1 := by
      unfold ord at *
      exact_mod_cast (show (s.U i).factorization p ≤ 1 by
        by_contra! h
        exact hu (by exact_mod_cast (show 2 ≤ (s.U i).factorization p from h)))
    obtain ⟨b,hb,hb'⟩ := v.count_extra hp h₁
    have hh := mean_mono (fun e => (hg e).fine (v.peak e) (ord_gap _ _) (hb' e).1 (hb' e).2)
    rw [mean_add,mean_const,mean_mul,hb,loss_first] at hh
    linarith only [hh]

variable {s : Shape} {q A : ℕ} (h : Valid s q A) (i : Fin 3)

abbrev Gains := ℕ → Choice → Fin 3 → ℝ

def GoodGains (g : Gains) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, 5 ≤ p → p ∈ good s i q A → ∀ e,
    Gain (ord p (s.U i)) ((localSlopes (hp:=⟨hp⟩) p i h).edge e) (g p e)

def totalGain (s : Shape) (i : Fin 3) (q A : ℕ) (g : Gains) :=
  ∑ p ∈ good s i q A, avg (g p) * log p

theorem sum_good {g : Gains} (hg : GoodGains h i g) :
    rate * (data h i).M - totalGain s i q A g ≤
      theta/2*(data h i).Ug + (rate/6+11*theta/36)*(data h i).Vg := by
  simp only [data,Shape.data,bigMass,totalGain]
  rw [←U_sum h i,←V_sum h i,mul_sum,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_good hp
  rw [at_prime _ _ hp₁,←mul_assoc,←sub_mul,←mul_assoc,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hp₁.one_le))
  exact (localSlopes (hp:=⟨hp₁⟩) p i h).deficit_bound hp₂ (g p) (hg p hp₁ hp₂ hp)

end
end Rudin.Distances.Local
