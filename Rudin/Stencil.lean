/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FiveColumns
public import Rudin.FirstPair

@[expose] public section


/-! Bit masks of allowed positions at a fixed step. We retain all
squares at each modulus, including zero and nonunits. -/
namespace Rudin.Stencil

structure Mask where
  p : ℕ
  inv : ℕ
  residues : ℕ
  bits : ℕ

def Mask.valid (q : ℕ) (s : Mask) :=
  decide (1 < s.p) && (q*s.inv%s.p == 1) &&
  (List.range s.p).all (fun i => s.residues.testBit (i*i%s.p)) &&
  (List.range (377+s.p)).all fun i =>
    !(s.residues.testBit (q*i%s.p)) || s.bits.testBit i

def keep (c : ℕ) : List Mask → ℕ
  | [] => 2^377-1
  | s::t => (s.bits >>> (c*s.inv%s.p)) &&& keep c t

def thin : ℕ → ℕ → Bool
  | 0, m => m == 0
  | k+1, m => thin k (m % 2^m.log2)

def test (q b : ℕ) (ms : List Mask) :=
  if 0 < b ∧ b < q ∧ Nat.gcd (b*b) q = 1 then
    let m := keep (b*b) ms
    thin 16 m && thin 12 (m % 2^93)
  else true

def checkGap (q d : ℕ) (ms : List Mask) :=
  let n := q*d
  (List.range' 1 n.sqrt).all fun u =>
    if n%u = 0 ∧ (n/u-u)%2 = 0 then test q ((n/u-u)/2) ms else true

def run (q : ℕ) (ms : List Mask) :=
  ms.all (Mask.valid q) && (List.range' 1 30).all fun d => checkGap q d ms

end Rudin.Stencil
