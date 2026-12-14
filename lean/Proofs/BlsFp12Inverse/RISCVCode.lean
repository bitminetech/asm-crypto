import Proofs.BlsFp12Inverse.Memory
import Proofs.BlsFp6Inverse.RISCVCode

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp6Mul.RISCV64 (move address)
open Crypto.BlsFp6Inverse.RISCV64 (savedSlots)

def enter : List Op :=
  .core (scalar (.addi 2 2 (-688#64)) 4) ::
    (savedSlots.map (fun slot =>
      .core (scalar (.store .double slot.register 2 (BitVec.ofNat 64 (576 + 8 * slot.index))) 4))) ++
    [move 9 11, move 18 10]

def leave : List Op :=
  .core (scalar (.addi 10 0 0) 4) ::
    (savedSlots.map (fun slot =>
      .core (scalar (.load .double slot.register 2 (BitVec.ofNat 64 (576 + 8 * slot.index))) 4))) ++
    [.core (scalar (.addi 2 2 688) 4), .core (scalar .ret 2)]

def baseRegister : Group → Reg
  | .input => 18
  | .result => 9
  | .scratch => 2

def arguments (site : Site) : List Op :=
  (List.zip [10, 11, 12] site.arguments).map fun (reg, operand) =>
    address reg (baseRegister operand.group) operand.offset

def call (site : Site) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.operation.riscvDelta - offset)))))

def stages : List (Site × Nat) := (planFor true).zip riscvCallOffsets

def code : List Op :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

-- The assembler emits one unreachable alignment instruction after the return.
set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some (code ++ [.core (scalar (.addi 0 0 0) 4)]) := by
  decide +kernel

end Crypto.BlsFp12Inverse.RISCV64
