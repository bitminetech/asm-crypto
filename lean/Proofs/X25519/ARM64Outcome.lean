import Proofs.X25519.ARM64Reduction
import Proofs.X25519.ARM64Calls
import Proofs.X25519.ZeroResult

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (callerLeave checkStraightLine decodeAt)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Mul.Standard.ARM64 (movz)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)

def computeProbe : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x13 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x14 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x13 .x13 .x14 .LSL 0,
   movz .x0 7]

def skipOutput : Arm64.Instr := .cbz .W64 false .x13 16

def commitOutput : List Arm64.Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x20 0),
   .stp .W64 .x11 .x12 (.Offset .x20 16), movz .x0 0]

set_option maxRecDepth 8192 in
theorem outcome_bytes :
    checkStraightLine image 660 computeProbe = true ∧ decodeAt image 676 = some skipOutput ∧
      checkStraightLine image 680 commitOutput = true ∧
      checkStraightLine image 692 (callerLeave 512) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem computeProbe_effect (s : Arm64.State) :
    let out := runDecoded computeProbe s
    out.readReg64 .x13 = zeroProbe (outputWords s) ∧
      out.readReg64 .x0 = 7 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      outputWords out = outputWords s ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.pc = s.pc + 16 := by
  simp (config := {decide := true}) [computeProbe, outputWords, zeroProbe, runDecoded, movz,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, BitVec.add_assoc]

theorem skipOutput_effect (s : Arm64.State) :
    execute skipOutput s =
      if s.readReg64 .x13 = 0#64 then s.setPC (s.pc + 16) else s.advancePC := by
  simp [execute, skipOutput, Arm64.execInstWithSvc, Arm64.State.readReg]

set_option maxRecDepth 8192 in
theorem commitOutput_effect (s : Arm64.State)
    (writes : ∀ i : Fin 4, s.mem.canWrite
      (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded commitOutput s
    out.mem = storeWords s.mem (s.readReg64 .x20) (outputWords s) ∧
      out.readReg64 .x0 = 0 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12 := by
  have w0 := writes 0
  have w1 := writes 1
  have w2 := writes 2
  have w3 := writes 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at w0 w1 w2 w3
  simp (config := {decide := true}) [commitOutput, outputWords, runDecoded, movz,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x20,
    storeWords, BitVec.add_assoc, w0, w1, w2, w3]

def finishOutput (s : Arm64.State) : Arm64.State :=
  let tested := runDecoded computeProbe s
  let branched := execute skipOutput tested
  if tested.readReg64 .x13 = 0#64 then branched else runDecoded commitOutput branched

attribute [local irreducible] runDecoded

theorem finishOutput_effect (s : Arm64.State)
    (writes : ∀ i : Fin 4, s.mem.canWrite
      (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := finishOutput s
    out.mem = (if zeroProbe (outputWords s) = 0#64 then s.mem else
      storeWords s.mem (s.readReg64 .x20) (outputWords s)) ∧
    out.readReg64 .x0 = (if zeroProbe (outputWords s) = 0#64 then 7 else 0) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32 := by
  let tested := runDecoded computeProbe s
  obtain ⟨probe, result, dst, words, stack, cells, running, finishPC⟩ := computeProbe_effect s
  change tested.readReg64 .x13 = zeroProbe (outputWords s) at probe
  have location : tested.pc = s.pc + 16 := finishPC
  change (finishOutput s).mem = _ ∧ _
  have selected : finishOutput s = if tested.readReg64 .x13 = 0#64 then execute skipOutput tested
      else runDecoded commitOutput (execute skipOutput tested) := rfl
  by_cases empty : zeroProbe (outputWords s) = 0#64
  · have testedZero : tested.readReg64 .x13 = 0#64 := probe.trans empty
    rw [selected, if_pos testedZero, skipOutput_effect, if_pos testedZero, if_pos empty, if_pos empty]
    simp only [mem_set_pc, reg_set_pc, sp_set_pc, status_set_pc, pc_set_pc]

    refine ⟨cells, result, stack, running, ?_⟩
    change tested.pc + 16 = s.pc + 32
    rw [location, BitVec.add_assoc]
    rfl
  · have testedOther : tested.readReg64 .x13 ≠ 0#64 := fun h => empty (probe.symm.trans h)
    rw [selected, if_neg testedOther, skipOutput_effect, if_neg testedOther, if_neg empty, if_neg empty]
    have writable (i : Fin 4) : tested.advancePC.mem.canWrite
        (tested.advancePC.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
      rw [reg_advance]
      change tested.mem.canWrite (tested.readReg64 .x20 + _) 8 = true
      rw [dst, cells]
      exact writes i
    obtain ⟨stored, success, stillStack, stillRunning, next⟩ := commitOutput_effect tested.advancePC writable
    refine ⟨?_, success, stillStack.trans stack, stillRunning.trans running, ?_⟩
    · rw [stored, reg_advance]
      change storeWords tested.mem (tested.readReg64 .x20) (outputWords tested) = _
      rw [cells, dst, words]
    · rw [next, pc_advance, location, BitVec.add_assoc, BitVec.add_assoc]
      rfl

end Crypto.X25519.Ladder.ARM64
