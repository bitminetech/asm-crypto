import Proofs.Secp256k1Sign.SeedBytes
import Proofs.Secp256k1Sign.Stored

namespace Crypto.Secp256k1.Sign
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
  | .square => 968
  | .x => 520
  | .y => 552
  | .z => 584

def Literal.delta (j : Literal) := BitVec.ofNat 64 j.src
def Literal.slot (j : Literal) := BitVec.ofNat 64 j.dst

def oneWord : Nat → BitVec 64
  | 0 => 1
  | _ => 0

def putOne (m : Arm64.Memory) (sp : BitVec 64) :=
  writeWords m (sp + 936#64) oneWord 4

theorem put_one (m : Arm64.Memory) (sp : BitVec 64) :
    Stored m (putOne m sp) (sp + 936#64) 1 := by
  let one : Crypto.P256.ModAdd.Words := ⟨1,0,0,0⟩
  have eq : putOne m sp = writeWords m (sp + 936#64) (limbAt one) 4 := rfl
  exact store_limbs (p := sp + 936#64) (w := one) eq

theorem Relocated.limbs {m n p q} (h : Relocated m n p q) :
    readLimbs n q = readLimbs m p := by
  have each (i : Fin 4) : n.read64 (q + BitVec.ofNat 64 (8*i.val)) =
      m.read64 (p + BitVec.ofNat 64 (8*i.val)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 8 := ⟨j / 8, by omega⟩
    have byte := h.byte ⟨8*i.val+k.val,by omega⟩
    simp only [BitVec.ofNat_add,← BitVec.add_assoc] at byte
    rw [← Crypto.HMACSHA256.ARM64.read64_byte, ← Crypto.HMACSHA256.ARM64.read64_byte] at byte
    have bit := congrArg (fun b : BitVec 8 => b.getLsbD (j%8)) byte
    have addr : 8 * k.val + j%8 = j := by dsimp [k];omega
    simpa [BitVec.getLsbD_extractLsb',Nat.mod_lt j (by decide : 0 < 8),addr] using bit
  have a := each 0
  have b := each 1
  have c := each 2
  have d := each 3
  simp [readLimbs] at a b c d ⊢
  exact ⟨a,b,c,d⟩

end Crypto.Secp256k1.Sign
