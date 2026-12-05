import Proofs.BlsFp12Mul.CallSites
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)

def baseReg : Operand → Reg
  | .left _ => 18
  | .right _ => 19
  | .scratch _ => 2

def address (dst src : Reg) (offset : Nat) : Op :=
  if offset = 0 then move dst src
  else
    .core (scalar (.addi dst src (BitVec.ofNat 64 offset))
      (if src = 2 ∧ 8 ≤ dst.toNat ∧ dst.toNat ≤ 15 then 2 else 4))

def enter : List Op :=
  .core (scalar (.addi 2 2 (-1264#64)) 4) ::
    frameSlots.map (fun slot => .core (scalar (.store .double slot.register 2
      (BitVec.ofNat 64 (1152 + 8 * slot.index))) 4))

def capture : List Op := enter ++ [move 9 10, move 18 11, move 19 12]

def arguments (site : Site) : List Op :=
  (match site.output with
   | .scratch i => address 10 2 (288 * i.val)
   | .low => address 10 9 0) ::
    ([11, 12].zip site.operation.inputs).map (fun (r, operand) => address r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.operation.callee.rvDelta - offset)))))

def copyArgs : List Op := [address 29 2 576, address 30 9 288, .core (scalar (.addi 7 0 36) 4)]

def leave : List Op :=
  frameSlots.map (fun slot => .core (scalar (.load .double slot.register 2
    (BitVec.ofNat 64 (1152 + 8 * slot.index))) 4)) ++
    [.core (scalar (.addi 2 2 1264) 4), .core (scalar .ret 2)]

def code : List Op :=
  capture ++ ((plan.zip riscvCallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    copyArgs ++ copyLoop ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12Mul.RISCV64
