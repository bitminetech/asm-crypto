import Proofs.SHA512Block.RISCV64FrameImages
import Proofs.SHA512Block.RISCV64SeedFinalizeFrame

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512SeedImage.RISCV64 (entry)

def seedWrapperSave := entry.take 14
def seedWrapperInitImage := (entry.drop 14).take 4
def seedWrapperUpdateImage := (entry.drop 18).take 3
def seedWrapperFinalImage := (entry.drop 21).take 3
def seedWrapperStatusImage := (entry.drop 24).take 1
def seedWrapperReturn := entry.drop 25

def seedWrapperInit : List Op :=
  [scalar (.add 8 0 10) 2, scalar (.add 9 0 11) 2, scalar (.add 10 0 2) 2,
    .core (.core (.jal 1#5 62#64))]

def seedWrapperUpdate : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 8) 2, .core (.core (.jal 1#5 134#64))]

def seedWrapperFinal : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 9) 2, .core (.core (.jal 1#5 334#64))]

theorem seedWrapperCalls_decoded :
    seedWrapperInitImage.mapM decodeChunk = some seedWrapperInit ∧
    seedWrapperUpdateImage.mapM decodeChunk = some seedWrapperUpdate ∧
    seedWrapperFinalImage.mapM decodeChunk = some seedWrapperFinal ∧
    seedWrapperStatusImage.mapM decodeChunk = some seedFinalizeStatus := by decide +kernel

structure SeedWrapperCallView (s out : CPU) (delta link : BitVec 64) : Prop where
  pc : out.pc = s.pc + delta
  ra : out.reg 1#5 = s.pc + link
  ctx : out.reg 10#5 = s.reg 2#5
  sp : out.reg 2#5 = s.reg 2#5
  mem : out.mem = s.mem

theorem seedWrapperInit_effect (s : CPU) :
    let out := execute seedWrapperInit s
    SeedWrapperCallView s out 68#64 10#64 ∧ out.reg 8#5 = s.reg 10#5 ∧ out.reg 9#5 = s.reg 11#5 := by
  change SeedWrapperCallView s _ _ _ ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [seedWrapperInit, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem seedWrapperUpdate_effect (s : CPU) :
    let out := execute seedWrapperUpdate s
    SeedWrapperCallView s out 138#64 8#64 ∧ out.reg 11#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 := by
  change SeedWrapperCallView s _ _ _ ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [seedWrapperUpdate, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem seedWrapperFinal_effect (s : CPU) :
    let out := execute seedWrapperFinal s
    SeedWrapperCallView s out 338#64 8#64 ∧ out.reg 11#5 = s.reg 9#5 ∧ out.reg 8#5 = s.reg 8#5 := by
  change SeedWrapperCallView s _ _ _ ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [seedWrapperFinal, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

end Crypto.SHA512Block.RISCV64
