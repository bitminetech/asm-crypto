import Proofs.BlsIsoMapG2.CallSites
import Proofs.BlsFp6Mul.RISCVCode

namespace Crypto.BlsIsoMapG2.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp6Mul.RISCV64 (move address)

def savedSlots := frameSlots.filter (fun slot => slot.register != 8#5)

def enter : List Op :=
  .core (scalar (.addi 2 2 (-592#64)) 4) ::
    (savedSlots.map (fun slot =>
      let offset := 480 + 8 * slot.index
      .core (scalar (.store .double slot.register 2 (BitVec.ofNat 64 offset))
        (if offset ≤ 504 then 2 else 4)))) ++ [move 9 11, move 18 10, .core (scalar (.auipc 19 0x7000) 4),
        .core (scalar (.addi 19 19 0x1de) 4)]

def leave : List Op :=
  .core (scalar (.addi 10 0 0) 4) ::
    (savedSlots.map (fun slot =>
      let offset := 480 + 8 * slot.index
      .core (scalar (.load .double slot.register 2 (BitVec.ofNat 64 offset))
        (if offset ≤ 504 then 2 else 4)))) ++
    [.core (scalar (.addi 2 2 592) 4), .core (scalar .ret 2)]

def baseRegister : SlotGroup → Reg
  | .input false => 18
  | .input true => 19
  | .work => 2
  | .result => 9

def arguments (site : Site) : List Op :=
  (List.zip [10, 11, 12] site.arguments).map fun (reg, operand) =>
    address reg (baseRegister operand.group) operand.offset

def call (site : Site) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.operation.riscvDelta - offset)))))

def stages : List (Site × Nat) := plan.zip riscvCallOffsets

def code : List Op :=
  enter ++ (stages.map fun (site, offset) => arguments site ++ [call site offset]).flatten ++ leave

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsIsoMapG2.RISCV64
