module

public import Pivot.SmallGCD
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The factor 2^200 from the integer descent tables. A lower bound for the
unreduced maximum follows by expanding the square and absorbing its
cross term into the denominator.
-/
set_option autoImplicit false
namespace RudinEC

variable {a b U V J : ℤ}

def raw (U V a b : ℤ) :=
  max ((a*a-U*V*b*b)^2) (4*a*b*(a+U*b)*(a+V*b))

lemma raw_nonneg (U V a b : ℤ) : 0 ≤ raw U V a b := (sq_nonneg _).trans (le_max_left ..)

lemma small_power (u : 0 < U) (v : U < V) (l : V < 4096) :
    1 ≤ U*V ∧ U*V ≤ 2^24 := by
  have h : 0 < U * V := mul_pos u (u.trans v)
  refine ⟨by omega,?_⟩
  calc
    _ ≤ (4096:ℤ) * 4096 := by have := u.trans v; gcongr <;> omega
    _ = _ := by decide

lemma raw_upper (u : 0 < U) (v : U < V) (l : V < 4096)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : raw U V a b ≤ 2^50 * (max a b)^4 := by
  have pos := u.trans v
  let M := max a b
  have am : a ≤ M := le_max_left ..
  have bm : b ≤ M := le_max_right ..
  have mn : 0 ≤ M := ha.trans am
  obtain ⟨uv,uv'⟩ := small_power u v l
  have a₂ : a*a ≤ M*M := by gcongr
  have b₂ : U*V*b*b ≤ 2^24*M*M := by gcongr
  have c₁ : a+U*b ≤ 2^13*M := by
    have : U*b ≤ 4096*M := by gcongr; omega
    linarith only [this,am,mn]
  have c₂ : a+V*b ≤ 2^13*M := by
    have : V*b ≤ 4096*M := by gcongr
    linarith only [this,am,mn]
  refine max_le ?_ ?_
  · have eq : (a*a-U*V*b*b)^2 = |a*a-U*V*b*b|^2 := (sq_abs _).symm
    rw [eq]
    have g : |a*a-U*V*b*b| ≤ 2^25*M*M := by
      have b₀ : 0 ≤ U*V*b*b := by positivity
      rw [abs_le]
      constructor <;> linarith only [a₂,b₂,b₀,mul_self_nonneg a,mul_self_nonneg M]
    calc
      _ ≤ (2^25*M*M)^2 := by gcongr
      _ = 2^50*M^4 := by ring
  · calc
      _ ≤ 4*M*M*(2^13*M)*(2^13*M) := by gcongr
      _ = 2^28*M^4 := by ring
      _ ≤ 2^50*M^4 := mul_le_mul_of_nonneg_right (by decide) (by positivity)

lemma raw_lower (u : 0 < U) (v : U < V) (l : V < 4096)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (max a b)^4 ≤ 2^26 * raw U V a b := by
  obtain ⟨uv,uv'⟩ := small_power u v l
  have pos := u.trans v
  have st : b ≤ b*V := by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ V by omega) hb
  have l₁ : a ≤ a+U*b := le_add_of_nonneg_right (by positivity)
  have l₂ : b ≤ a+V*b := by rw [mul_comm V]; omega
  have m : a^2*b^2 ≤ raw U V a b := calc
    _ = 1*a*b*a*b := by ring
    _ ≤ 4*a*b*(a+U*b)*(a+V*b) := by gcongr; decide
    _ ≤ _ := le_max_right ..
  have c : 2*(U*V)*(a^2*b^2) ≤ 2^25 * raw U V a b := by
    have g : 2*(U*V) ≤ 2^25 := by linarith only [uv']
    exact mul_le_mul g m (by positivity) (by positivity)
  have e : (a*a-U*V*b*b)^2 ≤ raw U V a b := le_max_left ..
  have s : (1:ℤ)^2*b^4 ≤ (U*V)^2*b^4 := by gcongr
  have t := raw_nonneg U V a b
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    linarith only [e,c,sq_nonneg (U*V*b*b),t]
  rw [max_eq_right h]
  linarith only [e,c,s,sq_nonneg (a*a),t]

lemma factor_upper (u : 0 < U) (v : U < V) (l : V < 4096)
    (h : IsCoprime a b) {g : ℤ} (hd : g ∣ (a*a-U*V*b*b)^2)
    (hn : g ∣ 4*a*b*(a+U*b)*(a+V*b)) : g ≤ 2^146 := by
  have w := sub_pos.mpr v
  have t := u.trans v
  calc
    g ≤ 4*(U*V*(V-U))^4 := Int.le_of_dvd (by positivity) (duplicate_cancel h U V g hd hn)
    _ ≤ 4*((4096:ℤ)*4096*4096)^4 := by gcongr <;> omega
    _ = 2^146 := by decide

theorem generic_dup_bound (u : 0 < U) (v : U < V) (l : V < 4096)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : IsCoprime a b) {g : ℤ} (one : 1 ≤ g)
    (hd : g ∣ (a*a-U*V*b*b)^2) (hn : g ∣ 4*a*b*(a+U*b)*(a+V*b))
    (pos : 0 ≤ J) (eq : raw U V a b = g*J) :
    (max a b)^4 ≤ 2^200 * J ∧ J ≤ 2^200 * (max a b)^4 := by
  have x := raw_lower u v l ha hb
  have y := raw_upper u v l ha hb
  rw [eq,← mul_assoc] at x
  rw [eq] at y
  constructor
  · exact x.trans (mul_le_mul_of_nonneg_right
      (by linarith only [factor_upper u v l h hd hn]) pos)
  calc
    J ≤ g*J := by simpa using mul_le_mul_of_nonneg_right one pos
    _ ≤ _ := y.trans (mul_le_mul_of_nonneg_right (by decide) (by positivity))

end RudinEC
