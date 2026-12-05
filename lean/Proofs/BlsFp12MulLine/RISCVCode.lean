import Proofs.BlsFp12MulLine.CallSites
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)

def baseReg : Operand → Reg
  | .line _ => 18
  | .writable (.accumulator _) => 9
  | .writable (.scratch _) => 2

def address (dst src : Reg) (offset : Nat) : Op :=
  if offset = 0 then move dst src
  else
    .core (scalar (.addi dst src (BitVec.ofNat 64 offset))
      (if src = 2 ∧ 8 ≤ dst.toNat ∧ dst.toNat ≤ 15 ∧ offset ≤ 1020 then 2 else 4))

def enter : List Op :=
  .core (scalar (.addi 2 2 (-1456#64)) 4) ::
    frameSlots.map (fun slot => .core (scalar (.store .double slot.register 2
      (BitVec.ofNat 64 (1344 + 8 * slot.index))) 4))

def capture : List Op := enter ++ [move 9 10, move 18 11]

def arguments (site : Site) : List Op :=
  ([10, 11, 12].zip site.arguments).map (fun (r, operand) => address r (baseReg operand) operand.offset)

def call (site : Site) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.callee.rvDelta - offset)))))

def leave : List Op :=
  frameSlots.map (fun slot => .core (scalar (.load .double slot.register 2
    (BitVec.ofNat 64 (1344 + 8 * slot.index))) 4)) ++
    [.core (scalar (.addi 2 2 1456) 4), .core (scalar .ret 2)]

def code : List Op :=
  capture ++ ((plan.zip riscvCallOffsets).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    leave

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp12MulLine.RISCV64
