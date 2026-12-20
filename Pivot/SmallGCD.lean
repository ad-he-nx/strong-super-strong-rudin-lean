module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Factorwise control of canceled common factors in duplication. -/

set_option autoImplicit false
namespace RudinEC

def DivBound (a b M : ℤ) : Prop := ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ M

variable {a b c M N U V : ℤ}

lemma DivBound.mul (h : DivBound a b M) (g : DivBound a c N) :
    DivBound a (b*c) (M*N) := by
  intro t ta td
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul td
  exact mul_dvd_mul (h x ((dvd_mul_right x y).trans ta) hx)
                    (g y ((dvd_mul_left y x).trans ta) hy)

lemma DivBound.sq (h : DivBound a b M) : DivBound (a^2) b (M^2) := by
  intro t ta td
  rw [pow_two] at ta ⊢
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ta
  exact mul_dvd_mul (h x hx ((dvd_mul_right x y).trans td))
                    (h y hy ((dvd_mul_left y x).trans td))

lemma base_cancel (h : IsCoprime a b) (U V k : ℤ) :
    DivBound (a*a-U*V*b*b) (a+k*b) (k*k-U*V) := by
  intro t f g
  have prim : IsCoprime (a+k*b) b := by
    obtain ⟨m,n,e⟩ := h
    exact ⟨m,n-m*k,by rw [show m*(a+k*b)+(n-m*k)*b=m*a+n*b by ring,e]⟩
  have ht := prim.of_isCoprime_of_dvd_left g
  apply (ht.mul_right ht).dvd_of_dvd_mul_right
  rw [show (k*k-U*V)*(b*b) = a*a-U*V*b*b-(a+k*b)*(a-k*b) by ring]
  exact dvd_sub f (dvd_mul_of_dvd_left g _)

lemma denom_cancel (h : IsCoprime a b) (U V : ℤ) :
    DivBound (a*a-U*V*b*b) b 1 := by
  intro t f g
  have e := dvd_add f (dvd_mul_of_dvd_right g (U*V*b))
  rw [sub_add_cancel] at e
  exact ((h.mul_left h).isUnit_of_dvd' e g).dvd

theorem duplicate_cancel (h : IsCoprime a b) (U V : ℤ) :
    DivBound ((a*a-U*V*b*b)^2) (4*a*b*(a+U*b)*(a+V*b)) (4*(U*V*(V-U))^4) := by
  have f : DivBound ((a*a-U*V*b*b)^2) 4 4 := fun _ _ d => d
  have g := (base_cancel h U V 0).sq
  rw [zero_mul,add_zero] at g
  have k := (((f.mul g).mul (denom_cancel h U V).sq).mul
    (base_cancel h U V U).sq).mul (base_cancel h U V V).sq
  convert k using 1
  ring

end RudinEC
