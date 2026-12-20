module

public import Pivot.SmallEmbed
public import Pivot.SmallTransfer

@[expose] public section

/-!
A forbidden bit must have a witness at the very offsets queried. The
primitive shape and dilation are arithmetic inputs. Reflection at
diameter D exchanges B,C with D-C,D-B, respectively.
-/
set_option autoImplicit false
namespace RudinSmall

def Cleared (B C D : ℕ) : Prop :=
  ∃ b c d h : ℕ, 0 < b ∧ b < c ∧ c < d ∧ 0 < h ∧ Excluded b c d h ∧ D = h*d ∧
    ((B = h*b ∧ C = h*c) ∨ (D-C = h*b ∧ D-B = h*c))

/-- Completeness only for bit queries that occur in allowed. -/
def MaskComplete (G : ℕ) : Prop :=
  ∀ B C D : ℕ, 0 < B → B < C → C < D → D ≤ 50 →
    (row G B C).testBit (50-D) = true → Cleared B C D

theorem quartets_of_complete {G : ℕ} (complete : MaskComplete G) : Quartets G := by
  intro K q a many few qp top ap _ n mono _ bound hit
  intro u v x y hu hv hx hy uv vx xy cap
  cases bit : (row G (v-u) (x-u)).testBit (50-(y-u)) with
  | false => rfl
  | true =>
    obtain ⟨b,c,d,h,b0,bc,cd,h0,out,dd,orient⟩ :=
      complete (v-u) (x-u) (y-u) (by omega) (by omega) (by omega) (by omega) bit
    exfalso
    rcases orient with ⟨db,dc⟩ | ⟨db,dc⟩
    · exact (direct_embed many few qp top ap n mono bound hit hu hv hx hy
        uv vx xy b0 bc cd h0 db dc dd).contra out
    · have db' : y-x = h*b := by omega
      have dc' : y-v = h*c := by omega
      exact (reflected_embed many few qp top ap n mono bound hit hu hv hx hy
        uv vx xy b0 bc cd h0 db' dc' dd).contra out

end RudinSmall
