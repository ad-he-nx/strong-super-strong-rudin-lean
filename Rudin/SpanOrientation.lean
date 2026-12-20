/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanTurn
public import Rudin.SpanEmbed
public import Rudin.Plus.Corner

@[expose] public section


/-!
Project each quartet of the eleven marks back to the full list.
The signed arithmetic certificate is valid in either orientation.
The final two branches include the extra case of a tie with twenty hits.
-/
namespace Rudin.Span.Turn
open RudinSmall.Plus
variable {n G : ℕ} {a q : ℤ} {v : ℕ → ℕ} {s : Fin 11 → ℕ}

set_option maxHeartbeats 800000 in
theorem compatible (r : Rival n q a v) (lo : 13 ≤ n) (hi : n ≤ 20)
    (cert : Dual.PackedOK G) (p : Packet n v s) :
    RudinSmall.Dual.allowed G (fun x => x ∈ Set.range s) := by
  intro u w x y hu hw hx hy uw wx xy cap
  cases bit : (RudinSmall.Dual.row G (w-u) (x-u)).testBit (109-(y-u)) with
  | false => rfl
  | true =>
    unfold RudinSmall.Dual.row at bit
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at bit
    have bad : WideTurnForbidden (w-u) (x-u) (y-u) :=
      cert (w-u) (x-u) (y-u) (by omega) (by omega) (by omega) (by omega) bit.2
    exfalso
    obtain ⟨iu,rfl⟩ := hu
    obtain ⟨iw,rfl⟩ := hw
    obtain ⟨ix,rfl⟩ := hx
    obtain ⟨iy,rfl⟩ := hy
    rcases p.side with ⟨t,h⟩ | ⟨t,h⟩
    · obtain ⟨i,il,ei⟩ := h iu
      obtain ⟨j,jl,ej⟩ := h iw
      obtain ⟨k,kl,ek⟩ := h ix
      obtain ⟨l,ll,el⟩ := h iy
      apply quartet r lo hi i j k l il jl kl ll (by omega) (by omega) (by omega) (by omega)
      rwa [ej,ei,ek,el,Nat.add_sub_add_left,Nat.add_sub_add_left,Nat.add_sub_add_left]
    · obtain ⟨l,ll,el⟩ := h iu
      obtain ⟨k,kl,ek⟩ := h iw
      obtain ⟨j,jl,ej⟩ := h ix
      obtain ⟨i,il,ei⟩ := h iy
      apply quartet r lo hi i j k l il jl kl ll (by omega) (by omega) (by omega) (by omega)
      have rev := bad.flip (by omega) (by omega)
      rwa [show v j - v i = s iy - s iu - (s ix - s iu) by omega,
        show v k - v i = s iy - s iu - (s iw - s iu) by omega,
        show v l - v i = s iy - s iu by omega]

theorem eliminate (cert : Dual.PackedOK G) (normal : RudinSmall.Dual.starts G = true)
    (extra : Corner.finished G = true) (r : Rival n q a v) (lo : 13 ≤ n) (hi : n ≤ 20) :
    False := by
  obtain ⟨s,p⟩ := choose r lo hi
  have ok := compatible r lo hi cert p
  rcases p.profile with ⟨t,j⟩ | ⟨t,l,h⟩
  · exact RudinSmall.Dual.complete ok p.mono p.zero t j normal
  · exact Corner.complete ok p.mono p.zero t l h extra

theorem initial (cert : Dual.PackedOK G) (normal : RudinSmall.Dual.starts G = true)
    (extra : Corner.finished G = true) : Initial 21 := by
  intro j hj hu Q A w r
  exact eliminate cert normal extra r (restrictions13 r).1 (by omega)

end Rudin.Span.Turn
