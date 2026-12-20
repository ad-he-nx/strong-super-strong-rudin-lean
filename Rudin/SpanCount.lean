/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanCases
public import Rudin.SpanTurn
public import Rudin.Plus.Count

@[expose] public section


/-! Bound the support as a function of the number of hits. The
quarter-step normalization and the last maximum of the deficit
give a smaller sufficient arithmetic test. -/
namespace Rudin.Span
open RudinABC Layers
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n q a b : ℕ} {v : ℕ → ℕ}

theorem prime_count (r : Rival n q a v) (lo : 21 ≤ n) (dv : 8 ∣ q) :
    n+1 ≤ q.primeFactors.card+4 := by
  let z (i : Fin (n+1)) := v i.val
  have sm : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have th (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  have hi := (restrictions13 r).2.1
  obtain ⟨R,eq,⟨p⟩⟩ := RudinMiddle.build (by omega : 22 ≤ n+1)
    (show 0<q by have := r.step;omega) (show 0<a by have := r.positive;omega)
    (coprime r) (by have := r.other;omega) dv z sm th (roots r dv)
  have h := RudinSmall.Plus.Support.bound p (by omega)
  have div : R ∣ q := by rw [eq]; exact dvd_mul_left _ _
  have sub := Nat.primeFactors_mono div (show q≠0 by have := r.step;omega)
  have := Finset.card_le_card sub
  omega

theorem Flat.count (f : Flat n q b) (lo : 21 ≤ n) : n+1 ≤ q.primeFactors.card+4 := by
  obtain ⟨a,u,r⟩ := row_rival f.lo f.floor f.positive f.primitive (by rw [f.equal];omega)
  exact prime_count r lo (dvd_trans (by decide : 8 ∣ 24) f.step)

theorem Initial.count_iff (init : Initial 21) :
    (¬ ∃ j s b, 21 ≤ j ∧ 8*oddFloor ≤ s ∧ j+1 ≤ s.primeFactors.card+4 ∧ Flat j s b) ↔
      Strong ∧ SuperStrong ∧ AllScales := by
  rw [←no_flat_iff]
  constructor
  · rintro h ⟨j,s,b,f⟩
    have e := init.flat f
    exact h ⟨j,s,b,e.1,e.2.2.1,f.count e.1,f⟩
  · rintro h ⟨j,s,b,_,_,_,f⟩
    exact h ⟨j,s,b,f⟩

theorem strict_anchor (r : Rival n q a v) (lo : 21 ≤ n) :
    ∃ j, j+20 ≤ n ∧ ∀ i, 0 < i → i ≤ 20 → v (j+i)-v j < 90*i := by
  let f (i : ℕ) := (v i:ℤ) - 90*i
  obtain ⟨j,hj,mx,lt⟩ := Turn.extreme f n
  have hi := (restrictions13 r).2.1
  have size : j+20 ≤ n := by
    have e := mx 0 (Nat.zero_le _)
    simp only [f,r.start,Nat.cast_zero,mul_zero,sub_zero] at e
    have w : v j < 90*(n-19) :=
      ((r.le hj le_rfl).trans r.short).trans_lt (stride ⟨n,by omega⟩ lo)
    omega
  refine ⟨j,size,?_⟩
  intro i h hi
  have t := lt (j+i) (by omega) (by omega)
  unfold f at t
  omega

def Narrow : Prop :=
  ∀ n s a : ℕ, 21 ≤ n → n < 219 → 24 ∣ s → 8*oddFloor ≤ s →
    n+1 ≤ s.primeFactors.card+4 → s ≤ upper n → 0 < a → 8*a < s^2 → s.Coprime a →
    ∀ z : Fin 21 → ℕ, StrictMono z → z 0 = 0 →
    (∀ i, 0 < i.val → z i < 90*i.val) → (∀ i, z i ≤ pos n) →
    (∀ i, IsSquare (s*z i+a)) → False

theorem Initial.narrow (init : Initial 21) (test : Narrow) :
    Strong ∧ SuperStrong ∧ AllScales := by
  apply no_flat_iff.mp
  rintro ⟨n,q,b,f⟩
  have eq := init.flat f
  have lo := eq.1
  have hi := eq.2.1
  have floor := eq.2.2.1
  obtain ⟨a,u,r⟩ := row_rival f.lo f.floor f.positive f.primitive (by rw [f.equal];omega)
  obtain ⟨c,w,cp,cs,t,_⟩ := quarter r (dvd_trans (by decide : 8 ∣ 24) f.step)
  have nr : Rival n q (↑(c^2):ℤ) w := by push_cast;exact t
  obtain ⟨l,hl,tight⟩ := strict_anchor nr lo
  have ih (i : Fin 21) : w l ≤ w (l+i.val) := nr.le (by omega) (by omega)
  have size : 16*w l < q := by
    have h := (nr.le (by omega : l ≤ n) le_rfl).trans nr.short
    have h' := pos_strict.monotone (show n ≤ 218 by omega)
    rw [show pos 218=17876 by decide] at h'
    unfold oddFloor at floor
    omega
  have hstart : 8*(q*w l+c^2) < q^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_left size (show 0 < q by omega)
    have h₂ := Nat.pow_lt_pow_left cs (by decide : 2 ≠ 0)
    nlinarith only [h₁,h₂]
  let z (i : Fin 21) := w (l+i.val)-w l
  apply test n q (q*w l+c^2) lo hi f.step floor (f.count lo) f.cap (by positivity) hstart
    ((Nat.coprime_mul_left_add_right _ _ _).mpr (coprime nr)) z
  · intro i k lt
    have h₃ := nr.rise (l+i.val) (l+k.val) (by have := Fin.lt_def.mp lt;omega) (by omega)
    have h₄ := ih i
    unfold z
    omega
  · exact Nat.sub_self _
  · intro i ip
    exact tight _ ip (by omega)
  · intro i
    exact (Nat.sub_le _ _).trans ((nr.le (by omega : l+i.val ≤ n) le_rfl).trans nr.short)
  · intro i
    unfold z
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel (ih i)]
    exact natural_hit nr (by omega)

end Rudin.Span
