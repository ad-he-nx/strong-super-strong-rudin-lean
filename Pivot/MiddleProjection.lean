module

public import Pivot.MiddleTriple
public import Pivot.MiddleOdd

@[expose] public section

/-! M3 with positive orientations or a simultaneous reversal.
The quantity X is the squared interval length divided by 4R. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinCompanion

theorem oriented_distance (u v : Bool) {x y : ℝ} (pos : 0<x) (lt : x<y) :
    |val u*x-val v*y| = if u=v then y-x else y+x := by
  cases u <;> cases v <;> norm_num [val]
  · rw [abs_of_nonneg (by linarith only [lt])]
    ring
  · rw [abs_of_nonpos (by linarith only [pos,lt])]
    ring
  · rw [abs_of_nonneg (by linarith only [pos,lt])]
    ring
  · rw [abs_of_nonpos (by linarith only [lt])]
    ring

theorem projection_scalar {t W P X : ℝ} (lt : 1<t)
    (h : W+(t^2-1)*P ≤ t*W+t*(t-1)*(Real.log X-(4/3)*Real.log 2)) :
    3*(t+1)*P + t*Real.log 16 ≤ 3*W+3*t*Real.log X := by
  have l : Real.log (16:ℝ) = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow,Nat.cast_ofNat]
  rw [l]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [h]

def Project (R j t : ℕ) (X : ℝ) : Prop :=
  ∃ P : ℝ, (∀ V : Finset ℕ, V ⊆ R.primeFactors → V.card = j → (∑ p ∈ V, weight R p) ≤ P) ∧
    (j:ℝ)*Real.log (R:ℝ) ≤ (R.primeFactors.card:ℝ)*P ∧
    3*((t:ℝ)+1)*P + (t:ℝ)*Real.log 16 ≤ 3*Real.log (R:ℝ)+3*t*Real.log X

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

def point (e : Fin K → Bool) (i : Fin K) : ℝ := val (e i)*(r.x i:ℝ)

theorem point_lt (e : Fin K → Bool) {i j : Fin K} (lt : i<j) :
    0 < |r.point e i-r.point e j| ∧
      Real.log (4*(R:ℝ))+(Chart.turn r.chart e).gram i j ≤
        2*Real.log |r.point e i-r.point e j| := by
  have x : (0:ℝ)<r.x i := by exact_mod_cast r.positive _
  have y : (r.x i:ℝ)<r.x j := by exact_mod_cast r.sorted lt
  unfold point
  rw [oriented_distance _ _ x y,turn_gram]
  by_cases h : e i=e j
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨sub_pos.mpr y,r.log_plus lt⟩
  · rw [ite_eq_right h,ite_eq_right h]
    exact ⟨add_pos (x.trans y) x,r.log_minus i j⟩

theorem point_ne (e : Fin K → Bool) (i j : Fin K) (ne : i≠j) :
    0 < |r.point e i-r.point e j| ∧
      Real.log (4*(R:ℝ))+(Chart.turn r.chart e).gram i j ≤
        2*Real.log |r.point e i-r.point e j| := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact r.point_lt e lt
  · rw [abs_sub_comm,(Chart.turn r.chart e).symmetric]
    exact r.point_lt e gt

theorem project_cost {U : Finset ℕ} {e : Fin K → Bool} {D : ℝ}
    {I : Finset (Fin K)} {t : ℕ} (sub : U ⊆ R.primeFactors)
    (odd : Odd t) (many : 3 ≤ t) (size : t ≤ I.card)
    (fixed : Chart.Fixed (Chart.turn r.chart e) U I)
    (pos : 0 < D) (bound : ∀ i j, |r.point e i-r.point e j|≤D) :
    3*((t:ℝ)+1)*(∑ p ∈ U, weight R p) + (t:ℝ)*Real.log 16 ≤
    3*Real.log (R:ℝ)+3*t*Real.log (D^2/(4*R)) := by
  obtain ⟨J,inside,rfl⟩ := Finset.exists_subset_card_eq size
  let d := Chart.turn r.chart e
  have p := r.pos
  have low := fixed_odd d odd sub (Chart.Fixed.subset _ fixed inside)
  have up := triple_upper d J many (r.point e) pos (by positivity : 0<4*(R:ℝ))
    (fun i j ne => (r.point_ne e i j ne).1) bound (fun i j ne => (r.point_ne e i j ne).2)
  have h : 1 < J.card := by omega
  rw [←r.total]
  exact projection_scalar (by exact_mod_cast h) (low.trans up)

theorem positive_project {j t : ℕ} (space : j≤R.primeFactors.card)
    (odd : Odd t) (many : 3≤t) (room : 2^j*(t-1)<K) : Project R j t r.L := by
  obtain ⟨U,sub,c,maximal,avg⟩ := heaviest R.primeFactors (weight R) space
  rw [all_weights r.pos] at avg
  refine ⟨_,maximal,avg,?_⟩
  obtain ⟨I,size,fixed⟩ := Chart.group r.chart (by omega) U
  rw [c] at size
  have num : t≤I.card := le_of_not_gt fun lt => room.not_ge
    (size.trans (Nat.mul_le_mul_left _ (show I.card ≤ t-1 by omega)))
  let e : Fin K → Bool := fun _ => true
  have ok : Chart.Fixed (Chart.turn r.chart e) U I := by
    intro p hp
    obtain ⟨b,hb⟩ := fixed p hp
    exact ⟨b,fun i hi => by simp [Chart.turn,e,hb i hi]⟩
  apply r.project_cost sub odd many num ok r.len_pos
  intro i k
  have f := r.wide i
  have g := r.wide k
  simp only [point,e,val,ite_true,one_mul,len]
  exact abs_le.mpr ⟨by linarith only [f.1,g.2],by linarith only [f.2,g.1]⟩

theorem paired_project {j t : ℕ} (pos : 0<j) (space : j≤R.primeFactors.card)
    (odd : Odd t) (many : 3≤t) (room : 2^(j-1)*(t-1)<K) : Project R j t r.H := by
  obtain ⟨U,sub,c,maximal,avg⟩ := heaviest R.primeFactors (weight R) space
  rw [all_weights r.pos] at avg
  refine ⟨_,maximal,avg,?_⟩
  obtain ⟨e,I,size,fixed⟩ := Chart.paired r.chart (by omega) U (by omega)
  rw [c] at size
  have num : t≤I.card := le_of_not_gt fun lt => room.not_ge
    (size.trans (Nat.mul_le_mul_left _ (show I.card ≤ t-1 by omega)))
  apply r.project_cost sub odd many num fixed r.spread_pos
  intro i k
  have bound (l : Fin K) : |r.point e l| ≤ r.right := by
    have h : (0:ℝ)≤r.x l := by positivity
    cases g : e l <;> simpa [point,g,val,abs_of_nonneg h] using (r.wide l).2
  exact (abs_sub _ _).trans (by unfold spread; linarith only [bound i,bound k])

end Marks
end RudinMiddle
