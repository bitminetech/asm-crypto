import Models.BlsKeyValidateImage
import Proofs.BlsG1Decode.NativeLayout
import Proofs.X25519Invert.RISCV64Program
import Proofs.BlsKeyValidatePoint.RISCVWrapper
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsKeyValidateDecode
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.BlsKeyValidate.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blskeyvalidateDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blskeyvalidateDecodeStartsComplete]
  exact List.mem_range.mpr fits

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.RISCV64 (Addr)

def pointBase (base : Addr) : Addr := base + BitVec.ofInt 64 (-176)

open Crypto.BlsFp6Mul.RISCV64 (move)

def zero : Op :=
  .core (.core (.core (.scalar ⟨.addi 10 0 0, 2⟩)))

def capture : List Op := (callerEnter 144).map Op.core ++ [move 18 11, move 11 2]

def pointCall : Op := BlsG1InSubgroup.RISCV64.linkedCall (-176) 32

def publish : List Op :=
  [move 5 10, .setIfZero 5 5, .core (.core (.core (.scalar ⟨.store .double 5 18 0, 4⟩))),
   zero]

def finish : List Op := publish ++ (callerLeave 144).map Op.core

theorem fragments :
    checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 32 [pointCall] = true ∧
    checkFragment riscvInstructions 36 finish = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

#print axioms wrapper_sail_image
#print axioms fragments

end Crypto.BlsKeyValidate.RISCV64
