module

public import Pivot.SmallWideCheck
public import Pivot.WindowMinimal

@[expose] public section

/-! Both signed translations of the whole least-failure list. As in
Pivot.SmallEmbed, reflection reverses the Fin indices before subtraction.
The endpoint positions only have to fit inside the original row. -/
set_option autoImplicit false
namespace RudinSmall
open RudinWindow

theorem wide_row {K N q a u y hd : ℕ} (r : Row K N q a) (few : K ≤ 21)
    (endIn : y < N) (delta : u+hd = y) :
    WideDense hd K (fun i => (r.n i:ℤ)-u) ∧
    WideDense hd K (fun i => (y:ℤ)-r.n i.rev) := by
  have len := RudinWindow.length r.strict
  constructor
  · refine ⟨r.many, few, ?_, ⟨-(u:ℤ), by omega, by omega, ?_⟩⟩
    · intro i j lt
      have inc := r.mono lt
      change (r.n i:ℤ)-u < (r.n j:ℤ)-u
      omega
    · intro i
      have bound := r.bound i
      change -(u:ℤ) ≤ (r.n i:ℤ)-u ∧ (r.n i:ℤ)-u < -(u:ℤ)+(t K:ℤ)
      omega
  · refine ⟨r.many, few, ?_, ⟨(y:ℤ)-(t K:ℤ)+1, by omega, by omega, ?_⟩⟩
    · intro i j lt
      have inc := r.mono (Fin.rev_lt_rev.mpr lt)
      change (y:ℤ)-r.n i.rev < (y:ℤ)-r.n j.rev
      omega
    · intro i
      have bound := r.bound i.rev
      change (y:ℤ)-(t K:ℤ)+1 ≤ (y:ℤ)-r.n i.rev ∧
        (y:ℤ)-r.n i.rev < (y:ℤ)-(t K:ℤ)+1+(t K:ℤ)
      omega

theorem wide_row_excludes {K N q a u y hd M : ℕ} (r : Row K N q a) (few : K ≤ 21)
    (endIn : y < N) (delta : u+hd = y)
    (bits : (∀ i : Fin K, M.testBit (((r.n i:ℤ)-u+154).toNat) = true) ∨
      (∀ i : Fin K, M.testBit (((y:ℤ)-r.n i.rev+154).toNat) = true))
    (checked : wideCheck hd M = true) : False := by
  obtain ⟨front,back⟩ := wide_row r few endIn delta
  rcases bits with h | h
  · exact wideCheck_excludes front h checked
  · exact wideCheck_excludes back h checked

end RudinSmall
