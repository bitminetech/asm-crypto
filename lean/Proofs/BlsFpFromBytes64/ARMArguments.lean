import Proofs.BlsFpFromBytes64.ARMFragments

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ChaCha20.ARM64 (execute)

inductive Stage where
  | low
  | high
  | sum

def Stage.arguments : Stage → List Instr
  | .low => lowArguments
  | .high => highArguments
  | .sum => addArguments

def Stage.offset : Stage → Word
  | .low => 116#64
  | .high => 136#64
  | .sum => 152#64

def Stage.values (i : Stage) (base : Word) (s : State) : Word × Word × Word :=
  match i with
  | .low => (s.sp + 96#64, s.sp, (tableRegion base .radixSquared).base)
  | .high => (s.sp, s.sp + 48#64, (tableRegion base .radixCubed).base)
  | .sum => (s.readReg64 .x19, s.sp + 96#64, s.sp)

structure Prepared (i : Stage) (base : Word) (s t : State) : Prop where
  output : t.readReg64 .x0 = (i.values base s).1
  first : t.readReg64 .x1 = (i.values base s).2.1
  second : t.readReg64 .x2 = (i.values base s).2.2
  dst : t.readReg64 .x19 = s.readReg64 .x19
  src : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * i.arguments.length)

private theorem lowTarget :
    36080#64 = BitVec.ofInt 64 arm64RadixSquaredDelta := by decide +kernel

private theorem highTarget :
    38656#64 = BitVec.ofInt 64 arm64RadixCubedDelta := by decide +kernel

private theorem run_add (s : State) (dst src : Reg) (imm : BitVec 12) :
    execute (addImm dst src imm) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  simp [execute, addImm, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_add]

private theorem run_adr (s : State) (offset : Word) :
    execute (.adr false .x2 offset) s =
      (s.writeReg64 .x2 (s.pc + offset)).advancePC := rfl

private theorem prepared_read (s : State) (r d : BitVec 5) (v : Word) (usable : r ≠ 31#5) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr r) =
      if d = r then v else s.readReg64 (.gpr r) := by
  by_cases same : r = d
  · subst d
    simp only [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, beq_iff_eq, if_true,
      if_neg usable, if_pos rfl]
  · by_cases zero : d = 31#5
    · subst d
      simp only [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, beq_iff_eq, if_true,
        if_neg usable, if_neg (Ne.symm usable), if_pos rfl]
    · simp only [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, beq_iff_eq, if_true,
        if_neg usable, if_neg zero, if_neg same, if_neg (Ne.symm same)]

private theorem prepared_sp (s : State) (d : BitVec 5) (v : Word) :
    ((s.writeReg64 (.gpr d) v).advancePC).sp = s.sp := rfl

private theorem prepared_mem (s : State) (d : BitVec 5) (v : Word) :
    ((s.writeReg64 (.gpr d) v).advancePC).mem = s.mem := rfl

private theorem prepared_live (s : State) (d : BitVec 5) (v : Word) :
    ((s.writeReg64 (.gpr d) v).advancePC).status = s.status := rfl

private theorem prepared_pc (s : State) (d : BitVec 5) (v : Word) :
    ((s.writeReg64 (.gpr d) v).advancePC).pc = s.pc + 4#64 := rfl

private theorem stack_read (s : State) : s.readReg64 .sp = s.sp := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem lowArgs (base : Word) (s : State) (pc : s.pc = base + 116#64) :
    Prepared .low base s (runDecoded lowArguments s) := by
  change Prepared .low base s (execute (addImm .x1 .sp 0)
    (execute (addImm .x0 .sp 96) (execute (addImm .x2 .x2 104)
      (execute (.adr false .x2 (35860#64)) s))))
  simp only [run_add, run_adr]
  constructor <;>
    simp (config := {decide := true}) [Stage.arguments, Stage.values, lowArguments, tableRegion,
      prepared_read, prepared_sp, prepared_mem, prepared_live, prepared_pc, stack_read,
      BitVec.add_assoc, pc, lowTarget]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem highArgs (base : Word) (s : State) (pc : s.pc = base + 136#64) :
    Prepared .high base s (runDecoded highArguments s) := by
  change Prepared .high base s (execute (addImm .x1 .sp 48)
    (execute (addImm .x0 .sp 0)
      (execute (.adr false .x2 (38520#64)) s)))
  simp only [run_add, run_adr]
  constructor <;>
    simp (config := {decide := true}) [Stage.arguments, Stage.values, highArguments, tableRegion,
      prepared_read, prepared_sp, prepared_mem, prepared_live, prepared_pc, stack_read,
      BitVec.add_assoc, pc, highTarget]

set_option maxRecDepth 12000 in
private theorem sumArgs (base : Word) (s : State) :
    Prepared .sum base s (runDecoded addArguments s) := by
  change Prepared .sum base s (execute (addImm .x2 .sp 0)
    (execute (addImm .x1 .sp 96) (execute (addImm .x0 .x19 0) s)))
  simp only [run_add]
  constructor <;>
    simp (config := {decide := true}) [Stage.arguments, Stage.values, addArguments,
      prepared_read, prepared_sp, prepared_mem, prepared_live, prepared_pc, stack_read, BitVec.add_assoc]

theorem prepare_arguments (i : Stage) (base : Word) (s : State)
    (pc : s.pc = base + i.offset) :
    Prepared i base s (runDecoded i.arguments s) := by
  cases i
  · exact lowArgs _ _ pc
  · exact highArgs _ _ pc
  · exact sumArgs _ _

end Crypto.BlsFpFromBytes64.ARM64
