import Proofs.Poly1305.ARM64Blocks
import Proofs.Poly1305.Composition
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode)
open Crypto.ChaCha20.ARM64 (execute)

private def mov (dst src : Arm64.Reg) := Arm64.Instr.logicalShift .W64 .ORR dst .xzr src .LSL 0
private def compare (lhs rhs : Arm64.Reg) := Arm64.Instr.addSubShift .W64 .SUBS .xzr lhs rhs .LSL 0
private def subtract (dst : Arm64.Reg) (imm : BitVec 12) := Arm64.Instr.addSubImm .W64 .SUBS dst dst imm false

def aeadFrame : List Arm64.Instr := saveCode 96#64 ++ [subImm .sp .sp 160]
def aeadArguments : List Arm64.Instr := [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x23 .x4]

def sealCapacity : List Arm64.Instr :=
  [setReg .x0 1, readWord .x24 .x21 16, readWord .x9 .x23 0, subtract .x9 40, .bCond .CC 208#64]
def sealCount : List Arm64.Instr := [compare .x9 .x24, .bCond .CC 200#64]

def openTagLength : List Arm64.Instr := [setReg .x0 6, readWord .x24 .x21 16, subtract .x24 16, .bCond .CC 240#64]
def openCapacity : List Arm64.Instr := [setReg .x0 1, readWord .x9 .x23 0, subtract .x9 24, .bCond .CC 224#64]
def openCount : List Arm64.Instr := [compare .x9 .x24, .bCond .CC 216#64]

private def xor (dst lhs rhs : Arm64.Reg) := Arm64.Instr.logicalShift .W64 .EOR dst lhs rhs .LSL 0

def verifyTag : List Arm64.Instr :=
  [addImm .x9 .sp 144, .ldp .W64 false .x9 .x10 (.Offset .x9 0#64),
   .addSubShift .W64 .ADD .x11 .x25 .x24 .LSL 0,
   readWord .x12 .x11 0, readWord .x13 .x11 8,
   xor .x9 .x9 .x12, xor .x10 .x10 .x13, .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   setReg .x0 6, .cbz .W64 true .x9 48#64]

theorem gates_decoded :
    (encryptInstructions.take 20).mapM Crypto.Keccak256.ARM64.decodeChunk =
      some (aeadFrame ++ aeadArguments ++ sealCapacity ++ sealCount) ∧
    (decryptInstructions.take 23).mapM Crypto.Keccak256.ARM64.decodeChunk =
      some (aeadFrame ++ aeadArguments ++ openTagLength ++ openCapacity ++ openCount) ∧
    ((decryptInstructions.drop 55).take 10).mapM Crypto.Keccak256.ARM64.decodeChunk = some verifyTag := by decide +kernel

@[local simp] private theorem sp_set_pstate (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).sp = s.sp := by cases s; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
theorem arguments_effect (s : Arm64.State) :
    let out := runDecoded aeadArguments s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 ∧ out.readReg64 .x22 = s.readReg64 .x3 ∧ out.readReg64 .x23 = s.readReg64 .x4 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.pc = s.pc + 20#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [aeadArguments, mov, runDecoded, Arm64.execInstWithSvc, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.shiftVal, Arm64.shift64,
    BitVec.add_assoc]

def sealTextCount (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x21 + 16#64)
def outputCapacity (s : Arm64.State) : Word := s.mem.read64 (s.readReg64 .x23)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6700000 in
theorem seal_capacity_effect (s : Arm64.State)
    (count : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true)
    (size : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    let cap := outputCapacity s
    let out := runDecoded sealCapacity s
    out.pc = s.pc + (if cap.toNat < 40 then 224#64 else 20#64) ∧
    out.readReg64 .x0 = 1#64 ∧ out.readReg64 .x9 = cap - 40#64 ∧
    out.readReg64 .x24 = sealTextCount s ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let cap := outputCapacity s
  have c := carry64_sub_ge cap 40#64
  have v := addWithCarry64_sub cap 40#64
  simp only [cap, outputCapacity, Arm64.Reg.x23] at c v
  simp (config := {decide := true}) [sealCapacity, setReg, readWord, subtract, cap, outputCapacity, sealTextCount,
    runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds, Arm64.Memory.readSized, count, size,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x21, Arm64.Reg.x23, Arm64.Reg.x24, c, v, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem open_tag_length_effect (s : Arm64.State) (count : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    let length := sealTextCount s
    let out := runDecoded openTagLength s
    out.pc = s.pc + (if length.toNat < 16 then 252#64 else 16#64) ∧
    out.readReg64 .x0 = 6#64 ∧ out.readReg64 .x24 = length - 16#64 ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let length := sealTextCount s
  have c := carry64_sub_ge length 16#64
  have v := addWithCarry64_sub length 16#64
  simp only [length, sealTextCount, Arm64.Reg.x21] at c v
  simp (config := {decide := true}) [openTagLength, setReg, readWord, subtract, length, sealTextCount,
    runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds, Arm64.Memory.readSized, count,
    Arm64.Reg.x0, Arm64.Reg.x21, Arm64.Reg.x24, c, v, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem open_capacity_effect (s : Arm64.State) (size : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    let cap := outputCapacity s
    let out := runDecoded openCapacity s
    out.pc = s.pc + (if cap.toNat < 24 then 236#64 else 16#64) ∧
    out.readReg64 .x0 = 1#64 ∧ out.readReg64 .x9 = cap - 24#64 ∧ out.readReg64 .x24 = s.readReg64 .x24 ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let cap := outputCapacity s
  have c := carry64_sub_ge cap 24#64
  have v := addWithCarry64_sub cap 24#64
  simp only [cap, outputCapacity, Arm64.Reg.x23] at c v
  simp (config := {decide := true}) [openCapacity, setReg, readWord, subtract, cap, outputCapacity,
    runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds, Arm64.Memory.readSized, size,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x23, Arm64.Reg.x24, c, v, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4300000 in
theorem count_effect (s : Arm64.State) (disp : Word) :
    let out := runDecoded [compare .x9 .x24, .bCond .CC disp] s
    out.pc = s.pc + (if (s.readReg64 .x9).toNat < (s.readReg64 .x24).toNat then 4#64 + disp else 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ ∀ r, out.readReg64 r = s.readReg64 r := by
  have c := carry64_sub_ge (s.readReg64 .x9) (s.readReg64 .x24)
  simp (config := {decide := true}) [compare, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.ConditionHolds, Arm64.shiftVal, Arm64.shift64, c, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verify_tag_effect (s : Arm64.State)
    (scratchLo : s.mem.canRead (s.sp + 144#64) 8 = true)
    (scratchHi : s.mem.canRead (s.sp + 152#64) 8 = true)
    (tagLo : s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24) 8 = true)
    (tagHi : s.mem.canRead (s.readReg64 .x25 + s.readReg64 .x24 + 8#64) 8 = true) :
    let tag := s.readReg64 .x25 + s.readReg64 .x24
    let out := runDecoded verifyTag s
    out.pc = s.pc + (if Crypto.ChaCha20.readBytes s.mem (s.sp + 144#64) 16 =
      Crypto.ChaCha20.readBytes s.mem tag 16 then 40#64 else 84#64) ∧
      out.readReg64 .x0 = 6#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  rw [BitVec.add_assoc] at tagHi
  let body := runDecoded verifyTag.dropLast s
  let tag := s.readReg64 .x25 + s.readReg64 .x24
  have data : body.readReg64 .x9 =
      (s.mem.read64 (s.sp + 144#64) ^^^ s.mem.read64 tag) |||
        (s.mem.read64 (s.sp + 152#64) ^^^ s.mem.read64 (tag + 8#64)) ∧
      body.readReg64 .x0 = 6#64 ∧ body.pc = s.pc + 36#64 ∧ body.mem = s.mem ∧
      body.sp = s.sp ∧ body.status = s.status := by
    simp (config := {decide := true}) [body, tag, verifyTag, addImm, xor, readWord, setReg, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLdp, Arm64.execLdr, Arm64.execMoveWide,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Memory.readSized, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add, Arm64.Reg.x0,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x24,
      Arm64.Reg.x25, scratchLo, scratchHi, tagLo, tagHi, BitVec.add_assoc]
  obtain ⟨test, status, pc, memory, stack, running⟩ := data
  have comparison : body.readReg64 .x9 = 0#64 ↔
      Crypto.ChaCha20.readBytes s.mem (s.sp + 144#64) 16 = Crypto.ChaCha20.readBytes s.mem tag 16 := by
    rw [test]
    simpa [BitVec.add_assoc] using tag_compare_bytes s.mem s.mem (s.sp + 144#64) tag
  have done : runDecoded verifyTag s = execute (.cbz .W64 true .x9 48#64) body := by
    have cut : verifyTag = verifyTag.dropLast ++ [Arm64.Instr.cbz .W64 true .x9 48#64] := by decide +kernel
    conv_lhs => rw [cut, run_append]
    rfl
  dsimp only
  rw [done]
  by_cases zero : body.readReg64 .x9 = 0#64
  · have same := comparison.mp zero
    simp [execute, Arm64.execInstWithSvc, Arm64.State.readReg, zero, same, tag, pc, memory, stack, running,
      status, BitVec.add_assoc]
  · have different := fun eq => zero (comparison.mpr eq)
    simp [execute, Arm64.execInstWithSvc, Arm64.State.readReg, zero, different, tag, pc, memory, stack, running,
      status, BitVec.add_assoc]
    all_goals exact different

end Crypto.Poly1305.ARM64
