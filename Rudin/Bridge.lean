/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.QuartetBan

@[expose] public section


/-! How certified quartets are used in a dense block. The radius
condition is imposed only at the chosen anchor. -/
namespace Rudin.Elliptic

def Aligned (p : Pattern) (d : ℤ) (x y z : ℕ) : Prop :=
  ((x:ℤ) = p.a*d ∧ (y:ℤ) = p.b*d ∧ (z:ℤ) = p.c*d) ∨
  ((y:ℤ)-z = p.a*d ∧ (x:ℤ)-z = p.b*d ∧ -(z:ℤ) = p.c*d)

def Banned (b : Band) (high : Prop) (x y z : ℕ) : Prop :=
  ∃ (p : Pattern) (d : ℤ) (pl : Plan),
    d ≠ 0 ∧ Aligned p d x y z ∧ GroupTests p ∧ (pl.high = true → high) ∧ p.ban pl b d = true

variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {b : Band} {l m i j k t : ℕ}

theorem allowed_block (hc : Profile.Comparison) (r : Rival n q a v)
    (hm : m ≤ n) (hd : b.Dense v l m) {w x y z : ℕ}
    (hw : InBlock v l m w) (hx : InBlock v l m x) (hy : InBlock v l m y) (hz : InBlock v l m z)
    (h₁ : w < x) (h₂ : x < y) (h₃ : y < z) :
    ¬ Banned b (152 ≤ n) (x-w) (y-w) (z-w) := by
  rintro ⟨p,d,pl,hd',hal,hg,hh,hban⟩
  obtain ⟨i,hi,hi',he⟩ := hw
  obtain ⟨j,hj,hj',hf⟩ := hx
  obtain ⟨k,hk,hk',hg'⟩ := hy
  obtain ⟨t,ht,ht',hu⟩ := hz
  have hvi := r.le hi (hi'.trans hm)
  have hvj := r.le hj (hj'.trans hm)
  have hvk := r.le hk (hk'.trans hm)
  have hvt := r.le ht (ht'.trans hm)
  rcases hal with ⟨ha,hb,hc'⟩|⟨ha,hb,hc'⟩
  · have o : Occurs n v p i d :=
      ⟨hi'.trans hm,hd',⟨j,hj'.trans hm,by omega⟩,⟨k,hk'.trans hm,by omega⟩,
        ⟨t,ht'.trans hm,by omega⟩⟩
    exact Bool.false_ne_true ((o.no_ban r hc hg (near_of_dense hm hd hi hi') pl hh).symm.trans hban)
  · have o : Occurs n v p t d :=
      ⟨ht'.trans hm,hd',⟨k,hk'.trans hm,by omega⟩,⟨j,hj'.trans hm,by omega⟩,
        ⟨i,hi'.trans hm,by omega⟩⟩
    exact Bool.false_ne_true ((o.no_ban r hc hg (near_of_dense hm hd ht ht') pl hh).symm.trans hban)

/-- Each deleted quadruple must be accompanied by a valid witness.
Rules may keep as many unresolved cases as needed. -/
def TableOK (b : Band) (high : Prop) (rules : Rules) : Prop :=
  ∀ x y z : ℕ, 0 < x → x < y → y < z → rules.four x y z = false → Banned b high x y z

theorem quartet_legal (hc : Profile.Comparison) (r : Rival n q a v) (hm : m ≤ n)
    (hd : b.Dense v l m) {rules : Rules} (h : TableOK b (152 ≤ n) rules) :
    ∀ w x y z, InBlock v l m w → InBlock v l m x → InBlock v l m y → InBlock v l m z →
      w < x → x < y → y < z → rules.four (x-w) (y-w) (z-w) = true := by
  intro w x y z hw hx hy hz h₁ h₂ h₃
  apply Bool.eq_true_of_not_eq_false
  intro he
  exact allowed_block hc r hm hd hw hx hy hz h₁ h₂ h₃
    (h _ _ _ (by omega) (by omega) (by omega) he)

end Rudin.Elliptic
