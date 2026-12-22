import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.Stored

namespace Crypto.Secp256k1.Verify
open Sign (Stored store_limbs)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (limbAt)

inductive Literal where | square | x | y | z
  deriving DecidableEq

def Literal.src : Literal → Nat
  | .square => 72
  | .x => 0
  | .y => 32
  | .z => 40

def Literal.dst : Literal → Nat
  | .square => 800
  | .x => 96
  | .y => 128
  | .z => 160

def Literal.delta (j : Literal) := BitVec.ofNat 64 j.src
def Literal.slot (j : Literal) := BitVec.ofNat 64 j.dst

def oneWord : Nat → BitVec 64
  | 0 => 1
  | _ => 0

def putOne (m : Arm64.Memory) (sp : BitVec 64) :=
  writeWords m (sp + 768#64) oneWord 4

theorem put_one (m : Arm64.Memory) (sp : BitVec 64) :
    Stored m (putOne m sp) (sp + 768#64) 1 := by
  let one : Crypto.P256.ModAdd.Words := ⟨1,0,0,0⟩
  have eq : putOne m sp = writeWords m (sp + 768#64) (limbAt one) 4 := rfl
  exact store_limbs (p := sp + 768#64) (w := one) eq


end Crypto.Secp256k1.Verify
