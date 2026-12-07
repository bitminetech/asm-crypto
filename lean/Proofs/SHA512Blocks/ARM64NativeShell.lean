import Proofs.SHA512Blocks.BoundaryTrace
import Proofs.SHA512OneShot.ARM64BlockLoopTrace

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses
  addWithCarry64_sub addWithCarry64_add)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512OneShot.ARM64 (blockGate blockGate_effect)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Reference.SHA512Block (Word)

def nativeGate : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 640#12 false, countLoad, .cbz .W64 false .x2 912#64]

def nativeReturn : List Arm64.Instr :=
  [statusWrite, .addSubImm .W64 .ADD .sp .sp 640#12 false, .ret .lr]

theorem nativeGate_bound : checkStraightLine blockProgram 0 nativeGate = true := by decide +kernel

theorem nativeReturn_bound : checkStraightLine blockProgram 920 nativeReturn = true := by decide +kernel

private def allocated (s : Arm64.State) := {s with sp := s.sp - 640#64, pc := s.pc + 4#64}

private theorem allocate_effect (s : Arm64.State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 640#12 false] s = allocated s := by
  have sub := addWithCarry64_sub s.sp 640#64
  rw [show (~~~640#64) = 18446744073709550975#64 from rfl] at sub
  simp (config := {decide := true}) [allocated, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, sub]

private theorem allocate_count_commute (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded [countLoad] (allocated s) = allocated (runDecoded [countLoad] s) := by
  have read : (allocated s).mem.canRead ((allocated s).readReg64 .x2) 8 = true := readable
  rw [countLoad_effect s readable, countLoad_effect (allocated s) read]
  cases s
  simp (config := {decide := true}) [allocated, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.advancePC, Arm64.RegFile.read, BitVec.add_assoc]

/-- Reuse the proof of the allocation and public branch after establishing
that moving the count load across allocation preserves their final state. -/
theorem nativeGate_serial (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded nativeGate s = runDecoded blockGate (runDecoded [countLoad] s) := by
  let branch : Arm64.Instr := .cbz .W64 false .x2 912#64
  have before :
      runDecoded nativeGate s = runDecoded [branch]
        (runDecoded [countLoad] (runDecoded [.addSubImm .W64 .SUB .sp .sp 640#12 false] s)) := rfl
  have after (u : Arm64.State) :
      runDecoded blockGate u = runDecoded [branch]
        (runDecoded [.addSubImm .W64 .SUB .sp .sp 640#12 false] u) := rfl
  rw [before, after, allocate_effect, allocate_effect, allocate_count_commute s readable]

theorem nativeReturn_effect (s : Arm64.State) :
    runDecoded nativeReturn s =
      {s.writeReg64 .x0 0 with sp := s.sp + 640#64, pc := s.readReg64 .lr} := by
  simp (config := {decide := true}) [nativeReturn, statusWrite, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

private theorem allocation_observed (s : Arm64.State) :
    decodedEvents [.addSubImm .W64 .SUB .sp .sp 640#12 false] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp - 640#64, []⟩] := by
  unfold decodedEvents instructionObservation
  let alloc : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 640#12 false
  change ([⟨s.pc, (runDecoded [alloc] s).pc, s.sp, (runDecoded [alloc] s).sp, []⟩] :
    List InstructionObservation) = _
  rw [allocate_effect]
  rfl

private theorem branch_observed (s : Arm64.State) :
    decodedEvents [.cbz .W64 false .x2 912#64] s =
      [⟨s.pc, s.pc + (if s.readReg64 .x2 = 0 then 912#64 else 4#64), s.sp, s.sp, []⟩] := by
  by_cases empty : s.regs.regs 2#5 = 0#64 <;>
    simp (config := {decide := true}) [decodedEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.State.setPC, Arm64.State.advancePC, empty]

theorem nativeGate_public {s t : Arm64.State}
    (a : s.mem.canRead (s.readReg64 .x2) 8 = true) (b : t.mem.canRead (t.readReg64 .x2) 8 = true)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (address : s.readReg64 .x2 = t.readReg64 .x2)
    (count : s.mem.read64 (s.readReg64 .x2) = t.mem.read64 (t.readReg64 .x2)) :
    decodedEvents nativeGate s = decodedEvents nativeGate t := by
  let alloc : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 640#12 false
  let branch : Arm64.Instr := .cbz .W64 false .x2 912#64
  have split : nativeGate = ([alloc] ++ [countLoad]) ++ [branch] := rfl
  have run_split (u : Arm64.State) : runDecoded ([alloc] ++ [countLoad]) u =
      runDecoded [countLoad] (runDecoded [alloc] u) := rfl
  have accessA : (allocated s).mem.canRead ((allocated s).readReg64 .x2) 8 = true := a
  have accessB : (allocated t).mem.canRead ((allocated t).readReg64 .x2) 8 = true := b
  have read := countLoad_public accessA accessB (congrArg (· + 4#64) pc)
    (congrArg (· - 640#64) stack) address
  have branches : decodedEvents [branch] (runDecoded [countLoad] (allocated s)) =
      decodedEvents [branch] (runDecoded [countLoad] (allocated t)) := by
    rw [branch_observed, branch_observed, countLoad_effect _ accessA, countLoad_effect _ accessB]
    change ([⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 +
        (if s.mem.read64 (s.readReg64 .x2) = 0 then 912#64 else 4#64),
        s.sp - 640#64, s.sp - 640#64, []⟩] : List InstructionObservation) =
      ([⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 +
        (if t.mem.read64 (t.readReg64 .x2) = 0 then 912#64 else 4#64),
        t.sp - 640#64, t.sp - 640#64, []⟩] : List InstructionObservation)
    rw [pc, stack, count]
  rw [split, decodedEvents_append, decodedEvents_append, decodedEvents_append, decodedEvents_append,
    allocation_observed, allocation_observed, run_split, run_split, allocate_effect,
    allocate_effect, read, branches, pc, stack]

private theorem nativeReturn_observed (s : Arm64.State) :
    decodedEvents nativeReturn s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 640#64, []⟩,
       ⟨s.pc + 8#64, s.readReg64 .lr, s.sp + 640#64, s.sp + 640#64, []⟩] := by
  simp (config := {decide := true}) [nativeReturn, statusWrite, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem nativeReturn_public {s t : Arm64.State} (pc : s.pc = t.pc)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents nativeReturn s = decodedEvents nativeReturn t := by
  rw [nativeReturn_observed, nativeReturn_observed, pc, stack, link]

end Crypto.SHA512Blocks.ARM64
