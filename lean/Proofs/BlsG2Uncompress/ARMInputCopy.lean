import Proofs.BlsG2Uncompress.ARMParserSetup
import Proofs.BlsG1Uncompress.ARMOutput
import Proofs.ARM64.ImportedMemory

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.BlsG1Uncompress.ARM64 (copy_pairs_observations)
abbrev Address := BitVec 64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def copyInputArgs : List Instr := [addImm .x11 .x19 0, addImm .x12 .sp 288]
def copyInput : List Instr := copyInputArgs ++ (List.replicate 6 copyPair).flatten

def maskInput := slice 0x16c 0x178

def maskedAddress (s : State) : Address := s.sp + 288

theorem input_copy_shape : slice 0x134 0x16c = copyInput := by decide +kernel

theorem mask_shape : maskInput =
    [.ldr .W32 .B8 false .x9 (.Offset .sp 288),
     .logicalImm .W32 .AND .x9 .x9 0x0000001f0000001f,
     .str .B8 .x9 (.Offset .sp 288)] := by decide +kernel

private theorem input_args (s : State) :
    CopyArguments s (runDecoded copyInputArgs s) (s.readReg64 .x19) (maskedAddress s) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyInputArgs, maskedAddress, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_input (s : State) (ready : CopyReady s (s.readReg64 .x19) (maskedAddress s) 6) :
    CopyDone s (runDecoded (slice 0x134 0x16c) s) (s.readReg64 .x19) (maskedAddress s) 6 56 := by
  rw [input_copy_shape, copyInput, run_append]
  exact copy_effect (input_args s) ready

def copyEncodingEvents (pc sp input : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 6 (pc + 8#64) sp input (sp + 288#64)

theorem input_copy_events (s : State) (ready : CopyReady s (s.readReg64 .x19) (maskedAddress s) 6) :
    decodedEvents (slice 0x134 0x16c) s = copyEncodingEvents s.pc s.sp (s.readReg64 .x19) := by
  have codeShape : slice 0x134 0x16c = copyInputArgs ++ pairCode 6 := input_copy_shape
  rw [codeShape, decodedEvents_append, copy_pairs_observations (input_args s) ready]
  simp [copyEncodingEvents, copyInputArgs, decodedEvents, instructionObservation, dataAccesses, maskedAddress,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

def maskEncodingEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, sp + 288#64, 1⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, sp + 288#64, 1⟩]⟩]

structure Masked (s out : State) : Prop where
  memory : out.mem = s.mem.write8 (maskedAddress s) (s.mem.read8 (maskedAddress s) &&& 0x1f)
  pc : out.pc = s.pc + 12#64
  stack : out.sp = s.sp
  input : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  header : out.readReg64 .x21 = s.readReg64 .x21
  live : out.status = s.status
  observations : decodedEvents maskInput s = maskEncodingEvents s.pc s.sp

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1400000 in
theorem mask_effect (s : State) (align : s.spAligned = true)
    (read : s.mem.canRead (maskedAddress s) 1 = true) (write : s.mem.canWrite (maskedAddress s) 1 = true) :
    Masked s (runDecoded maskInput s) := by
  simp (config := {decide := true}) [maskedAddress] at read write
  simp only [State.spAligned] at align
  rw [mask_shape]
  constructor <;>
    simp (config := {decide := true}) [maskedAddress, mask_shape, runDecoded, decodedEvents, instructionObservation,
      dataAccesses, maskEncodingEvents, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.advancePC,
      State.spAligned,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.zeroExtend, BitVec.add_assoc, align, read, write]

#print axioms input_copy_shape
#print axioms mask_shape
#print axioms copy_input
#print axioms input_copy_events
#print axioms mask_effect

end Crypto.BlsG2Uncompress.ARM64
