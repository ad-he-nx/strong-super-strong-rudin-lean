/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeSums
public import Rudin.Flags

@[expose] public section


/-! Explicit sign-averaged quantities built out of slopes over the
complex numbers and the algebraic closures of the p-adic fields.
The two inequalities in (3) are proved for these quantities. -/
namespace Rudin.Distances.Local
open Finset Real
noncomputable section

def largest (z : Fin 4 → ℂ) : Fin 3 :=
  (exists_max_image (univ : Finset (Fin 3)) (fun t => ‖term z t‖) univ_nonempty).choose

theorem le_largest (z : Fin 4 → ℂ) (t : Fin 3) : ‖term z t‖ ≤ ‖term z (largest z)‖ :=
  (exists_max_image (univ : Finset (Fin 3)) (fun t => ‖term z t‖) univ_nonempty).choose_spec.2
    t (mem_univ t)

variable {s : Shape} {q A p : ℕ} (h : Valid s q A) (i : Fin 3)

def archPart (s : Shape) (i : Fin 3) (q A : ℕ) :=
  let z := axisRoots s i q A
  avg (fun e t => Arch.ratio (signed z e) (largest (signed z e)) t)

def localMass (p : ℕ) :=
  if hp : p.Prime then (localSlopes (hp:=⟨hp⟩) p i h).place.mass else 0

def bigMass := ∑ p ∈ good s i q A, localMass h i p * log p
def wildMass := localMass h i 2 * log 2 + localMass h i 3 * log 3

def height := bigMass h i + wildMass h i + archPart s i q A
def data := s.data i q A (bigMass h i) (height h i)

theorem at_prime (hp : p.Prime) :
    localMass h i p = (localSlopes (hp:=⟨hp⟩) p i h).place.mass := by simp [localMass,hp]

theorem outside (hp : p.Prime) (hp' : 5 ≤ p) (hnot : p ∉ good s i q A) :
    localMass h i p = 0 := by
  have hn : p ∉ (base s i q A).primeFactors :=
    fun hh => hnot (mem_filter.mpr ⟨hh,hp'⟩)
  have he {n : ℕ} (hd : n ∣ base s i q A) : ord p n = 0 :=
    ord_zero fun hh => hn (Nat.primeFactors_mono hd (base_pos h i).ne' hh)
  have h₁ : center s i q A p = 0 := he (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h₂ : ord p (s.V i) = 0 := he (dvd_mul_left _ _)
  rw [at_prime _ _ hp]
  let v := localSlopes (hp:=⟨hp⟩) p i h
  exact le_antisymm (v.upper.trans (by rw [h₁,h₂]; norm_num)) v.place.mass_nonneg

theorem big_lower :
    (log (s.value q A i:ℝ) - small (s.value q A i) - (log (s.U i:ℝ)-small (s.U i)))/4 ≤
    bigMass h i := by
  rw [←center_sum h i,←U_sum h i,←sum_sub_distrib,bigMass,div_le_iff₀ (by norm_num : (0:ℝ)<4),
    sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_good hp
  rw [at_prime _ _ hp₁,←sub_mul,mul_right_comm _ (log (p:ℝ)) 4]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hp₁.one_le))
  have hh := (localSlopes (hp:=⟨hp₁⟩) p i h).lower hp₂
  linarith only [hh]

theorem wild_upper :
    wildMass h i ≤ small (s.value q A i) + small (s.V i)/6 := by
  have hw (p : ℕ) (hp : p.Prime) :
      localMass h i p * log p ≤
      (center s i q A p + ord p (s.V i)/6) * log p := by
    rw [at_prime _ _ hp]
    exact mul_le_mul_of_nonneg_right (localSlopes (hp:=⟨hp⟩) p i h).upper
      (log_nonneg (by exact_mod_cast hp.one_le))
  have hh := add_le_add (hw 2 Nat.prime_two) (hw 3 Nat.prime_three)
  simp only [center,ord,Nat.cast_ofNat] at hh
  unfold wildMass small
  linarith only [hh]

theorem mass : ((data h i).X-(data h i).K)/2 - (data h i).Ug/4 ≤ (data h i).M := by
  simp only [data,Shape.data]
  linarith only [big_lower h i]

theorem arch : (data h i).height - (data h i).M ≤
    3/2*log 2 + log (s.span:ℝ) + Arch.penalty s q A + 2*(data h i).K - (data h i).Vg/6 := by
  have he : archPart s i q A ≤ Arch.limit s q A - log (s.V i:ℝ)/6 :=
    Arch.ratio_mean h (axis_slopes s i q A)
      (fun e _ => largest (signed (axisRoots s i q A) e))
  unfold Arch.limit Arch.D at he
  simp only [data,Shape.data,height]
  linarith only [he,wild_upper h i]

end
end Rudin.Distances.Local
