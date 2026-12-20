/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Elementary two-descent for the two symmetric quartets needed through
length eight. The only local sieve in this file is modulo sixteen. -/
namespace Rudin.Descent

theorem cancel_sq {a b : ℕ} (ha : 0 < a) (h : IsSquare (a^2*b)) : IsSquare b := by
  obtain ⟨r, hr⟩ := h.exists_sq _
  obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show a^2 ∣ r^2 from ⟨b,hr.symm⟩)
  rw [mul_pow] at hr
  exact ⟨t, by simpa [sq] using Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a^2) hr⟩

private theorem sf_div {x y d a : ℕ} (ha : 0 < a) (hd : Squarefree d)
    (hx : a^2*d = x) (h : IsSquare (x*y)) : d ∣ y := by
  rw [← hx,mul_assoc] at h
  exact hd.dvd_of_isSquare_mul (cancel_sq ha h)

theorem twice_sq {x y d : ℕ} (hd : Squarefree d) (h : IsSquare (d*y)) (hx : x = d) :
    ∃ t, y = x*t^2 := by
  subst x
  obtain ⟨z,hz⟩ := hd.dvd_of_isSquare_mul h
  subst y
  rw [← mul_assoc, ← sq] at h
  obtain ⟨t,ht⟩ := (cancel_sq (Nat.pos_of_ne_zero hd.ne_zero) h).exists_sq _
  exact ⟨t,by rw [ht]⟩

/-- A positive point in lowest terms has a square denominator. The two
remaining squarefree parts divide k and k²−1 respectively. -/
theorem squareclasses {M N k : ℕ} (hm : 0 < M) (hn : 0 < N) (hk : 1 ≤ k)
    (hc : M.Coprime N) (h : IsSquare (M*N*(M+N)*(M+k^2*N))) :
    ∃ d e r s u t : ℕ, d ∣ k ∧ e ∣ k^2-1 ∧ Squarefree e ∧
      M = d*r^2 ∧ N = s^2 ∧ M+N = e*u^2 ∧ M+k^2*N = d*e*t^2 := by
  let T := M+k^2*N
  have hn₁ : N.Coprime (M+N) := Nat.coprime_add_self_right.mpr hc.symm
  have hn₂ : N.Coprime T := (Nat.coprime_add_mul_right_right _ _ _).mpr hc.symm
  have hm₁ : M.Coprime (M+N) := by
    rw [add_comm]; exact Nat.coprime_add_self_right.mpr hc
  obtain ⟨c,s,_,hs,hc',hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have cn : c ∣ N := ⟨s^2, by rw [← hc', mul_comm]⟩
  have he : c = 1 := by
    apply (Nat.Coprime.of_dvd_left cn ((hc.symm.mul_right hn₁).mul_right hn₂)).eq_one_of_dvd
    apply sf_div hs hf hc'
    convert h using 1
    unfold T
    ring
  rw [he,mul_one] at hc'
  obtain ⟨d,r,_,hr,hd,fd⟩ := Nat.sq_mul_squarefree_of_pos hm
  obtain ⟨e,u,_,hu,he,fe⟩ := Nat.sq_mul_squarefree_of_pos (Nat.add_pos_left hm N)
  have dm : d ∣ M := ⟨r^2, by rw [← hd, mul_comm]⟩
  have en : e ∣ M+N := ⟨u^2, by rw [← he, mul_comm]⟩
  have dT : d ∣ T := by
    apply (Nat.Coprime.of_dvd_left dm (hc.mul_right hm₁)).dvd_of_dvd_mul_left
    apply sf_div hr fd hd
    convert h using 1
    unfold T
    ring
  have eT : e ∣ T := by
    apply (Nat.Coprime.of_dvd_left en (hm₁.symm.mul_right hn₁.symm)).dvd_of_dvd_mul_left
    apply sf_div hu fe he
    convert h using 1
    unfold T
    ring
  have dk : d ∣ k := (fd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ((Nat.Coprime.of_dvd_left dm hc).dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right dm).mpr dT))
  have ek : e ∣ k^2-1 := by
    apply (Nat.Coprime.of_dvd_left en hn₁.symm).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_right en).mpr
    rw [show M+N + (k^2-1)*N = T by
      unfold T
      rw [Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right N (by nlinarith : 1 ≤ k^2)
      omega]
    exact eT
  have fde := (Nat.squarefree_mul (Nat.Coprime.of_dvd dm en hm₁)).mpr ⟨fd,fe⟩
  have hs' : IsSquare (d*e*T) := by
    apply cancel_sq (by positivity : 0 < r*s*u)
    convert h using 1
    change _ = M*N*(M+N)*T
    nth_rw 1 [← he]
    rw [← hd,← hc']
    ring
  obtain ⟨t,ht⟩ := twice_sq fde hs' rfl
  exact ⟨d,e,r,s,u,t,dk,ek,fe,by rw [← hd, mul_comm],hc'.symm,by rw [← he, mul_comm],ht⟩

private theorem of_eq_mod {a b : ℕ} (h : a = b) : a ≡ b [MOD 16] := by rw [h]

private def possible (k d e : ℕ) : Prop :=
  ∃ r s : Fin 16, (¬ 2 ∣ r.val ∨ ¬ 2 ∣ s.val) ∧
    (∃ u : Fin 16, (d*r.val^2 + s.val^2)%16 = (e*u.val^2)%16) ∧
    (∃ t : Fin 16, (d*r.val^2 + k^2*s.val^2)%16 = (d*e*t.val^2)%16)

private instance (k d e : ℕ) : Decidable (possible k d e) := by
  unfold possible
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem table : ∀ k d : Fin 6, ∀ e : Fin 25, (k.val = 3 ∨ k.val = 5) →
    d.val ∣ k.val → e.val ∣ k.val^2-1 → ¬ 4 ∣ e.val → possible k.val d.val e.val →
    (d.val = 1 ∧ e.val = 1) ∨ (d.val = k.val ∧ (e.val = 1 ∧ k.val = 3 ∨ e.val = 6 ∧ k.val = 5)) := by
  decide +kernel

theorem classes {M N k : ℕ} (hm : 0 < M) (hn : 0 < N) (hk : k = 3 ∨ k = 5)
    (hc : M.Coprime N) (h : IsSquare (M*N*(M+N)*(M+k^2*N))) :
    ∃ r s u t : ℕ, N = s^2 ∧
      ((M = r^2 ∧ M+N = u^2 ∧ M+k^2*N = t^2) ∨
      ∃ e z : ℕ, e*(k+1) = z^2 ∧ M = k*r^2 ∧ M+N = e*u^2 ∧ M+k^2*N = k*e*t^2) := by
  obtain ⟨d,e,r,s,u,t,hdk,hek,hfe,hr,hs,hu,ht⟩ := squareclasses hm hn (by omega) hc h
  have hd := Nat.le_of_dvd (by omega : 0 < k) hdk
  have he := Nat.le_of_dvd (by rcases hk with rfl|rfl <;> decide : 0 < k^2-1) hek
  have h4 : ¬ 4 ∣ e := fun h4 => (by decide : ¬ IsUnit (2:ℕ)) (hfe 2 h4)
  have he' : e < 25 := by rcases hk with rfl|rfl <;> norm_num at he <;> omega
  have hp : possible k d e := by
    let f (x : ℕ) : Fin 16 := ⟨x%16, Nat.mod_lt _ (by decide)⟩
    refine ⟨f r, f s, ?_, ⟨f u,?_⟩, ⟨f t,?_⟩⟩
    · change ¬ 2 ∣ r%16 ∨ ¬ 2 ∣ s%16
      by_contra! h
      have h₁ : 2 ∣ M := hr ▸ (dvd_mul_of_dvd_right (dvd_pow (by omega : 2 ∣ r) (by decide : 2 ≠ 0)) d)
      have h₂ : 2 ∣ N := hs ▸ (dvd_pow (by omega : 2 ∣ s) (by decide : 2 ≠ 0))
      exact absurd ((Nat.Coprime.of_dvd h₁ h₂ hc).eq_one_of_dvd (dvd_refl _)) (by decide)
    · rw [hr,hs] at hu
      exact ((((Nat.mod_modEq _ _).pow 2).mul_left d).add ((Nat.mod_modEq _ _).pow 2)).trans
        ((of_eq_mod hu).trans (((Nat.mod_modEq _ _).pow 2).mul_left e).symm)
    · rw [hr,hs] at ht
      exact ((((Nat.mod_modEq _ _).pow 2).mul_left d).add
        (((Nat.mod_modEq _ _).pow 2).mul_left (k^2))).trans
        ((of_eq_mod ht).trans (((Nat.mod_modEq _ _).pow 2).mul_left (d*e)).symm)
  refine ⟨r,s,u,t,hs,?_⟩
  have hh : (d = 1 ∧ e = 1) ∨ (d = k ∧ (e = 1 ∧ k = 3 ∨ e = 6 ∧ k = 5)) :=
    table ⟨k,by omega⟩ ⟨d,by omega⟩ ⟨e,he'⟩ hk hdk hek h4 hp
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,hk'⟩
  · left; simp only [one_mul] at hr hu ht; exact ⟨hr,hu,ht⟩
  · right
    rcases hk' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,2,rfl,hr,hu,ht⟩
    · exact ⟨6,6,rfl,hr,hu,ht⟩

end Rudin.Descent
