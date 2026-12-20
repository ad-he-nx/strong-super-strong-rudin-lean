/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Axes

@[expose] public section


/-! Average over the full sign cube. The involution flipping just one
coordinate is used separately at each place. -/
namespace Rudin.Distances
noncomputable section

abbrev Choice := Fin 4 → Bool
def flip (j : Fin 4) (e : Choice) : Choice := fun k => if k = j then !(e k) else e k

def signed (z : Fin 4 → ℂ) (e : Choice) (j : Fin 4) := if e j then -z j else z j

def mean (f : Choice → ℝ) := (∑ e, f e)/16

def avg (f : Choice → Fin 3 → ℝ) :=
  (mean (fun e => f e 0) + mean (fun e => f e 1) + mean (fun e => f e 2))/3

theorem flip_involutive (j : Fin 4) : Function.Involutive (flip j) := by
  intro e
  funext k
  by_cases hk : k = j <;> simp [flip,hk]

theorem flip_same (z : Fin 4 → ℂ) (e : Choice) (j : Fin 4) :
    signed z (flip j e) j = -signed z e j := by
  cases h : e j <;> simp [signed,flip,h]

theorem flip_other (z : Fin 4 → ℂ) (e : Choice) {j k : Fin 4} (h : j ≠ k) :
    signed z (flip j e) k = signed z e k := by simp [signed,flip,h.symm]

@[simp] theorem signed_sq (z : Fin 4 → ℂ) (e : Choice) (j : Fin 4) :
    signed z e j ^ 2 = z j ^ 2 := by unfold signed; split <;> ring

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  simp [mean]

theorem mean_add (f g : Choice → ℝ) :
    mean (fun e => f e+g e) = mean f+mean g := by
  rw [mean,mean,mean,Finset.sum_add_distrib,add_div]

theorem mean_sub (f g : Choice → ℝ) :
    mean (fun e => f e-g e) = mean f-mean g := by
  rw [mean,mean,mean,Finset.sum_sub_distrib,sub_div]

theorem mean_mul (c : ℝ) (f : Choice → ℝ) :
    mean (fun e => c*f e) = c*mean f := by
  rw [mean,mean,←Finset.mul_sum,mul_div_assoc]

theorem mean_mono {f g : Choice → ℝ} (h : ∀ e, f e ≤ g e) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun e _ => h e)) (by norm_num)

theorem mean_congr {f g : Choice → ℝ} (h : ∀ e, f e = g e) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_flip (j : Fin 4) (f : Choice → ℝ) :
    mean (fun e => f (flip j e)) = mean f := by
  unfold mean
  exact congrArg (fun x : ℝ => x/16) (Equiv.sum_comp (Function.Involutive.toPerm _ (flip_involutive j)) f)

theorem mean_half {j : Fin 4} {f : Choice → ℝ} {a : ℝ}
    (h : ∀ e, f e+f (flip j e) = a) : mean f = a/2 := by
  have he := mean_congr h
  rw [mean_add,mean_flip,mean_const] at he
  linarith

theorem avg_mono {f g : Choice → Fin 3 → ℝ} (h : ∀ e t, f e t ≤ g e t) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add
    (mean_mono (fun e => h e 0)) (mean_mono (fun e => h e 1)))
    (mean_mono (fun e => h e 2))) (by norm_num)

theorem avg_sub (f g : Choice → Fin 3 → ℝ) :
    avg (fun e t => f e t-g e t) = avg f-avg g := by
  simp only [avg,mean_sub]
  ring

theorem avg_const (a : ℝ) : avg (fun _ _ => a) = a := by
  simp only [avg,mean_const]
  ring

theorem avg_eq (f : Choice → Fin 3 → ℝ) :
    avg f = mean (fun e => (f e 0 + f e 1 + f e 2))/3 := by
  simp only [avg,mean_add]

end
end Rudin.Distances
