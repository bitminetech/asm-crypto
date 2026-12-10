import Proofs.BlsFp2SignBit.ARMStandardPreparation

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpCanonical.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

attribute [local irreducible] readyFirst

variable {base : Word} (c : Invocation base)

def markCall (s : State) (resume target : Word) : State := (s.writeReg64 .lr resume).setPC target

structure BranchFields (s : State) (resume target : Word) : Prop where
  pc : (markCall s resume target).pc = target
  sp : (markCall s resume target).sp = s.sp
  link : (markCall s resume target).readReg64 .lr = resume
  status : (markCall s resume target).status = s.status
  mem : (markCall s resume target).mem = s.mem
  reg (r : BitVec 5) (distinct : r ≠ 30#5) : (markCall s resume target).readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem mark_call (s : State) (resume target : Word) : BranchFields s resume target := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, fun r different => branch_reg s target resume r different⟩
  simp [markCall, State.setPC, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

def calledFirst : State := markCall (readyFirst c.cpu) (base + 48#64) (signBase base)

private theorem first_branch : BranchFields (readyFirst c.cpu) (base + 48#64) (signBase base) := mark_call _ _ _

private theorem first_site : (readyFirst c.cpu).pc = base + 44#64 := by rw [(first_facts c.cpu).pc, c.pc]

private theorem first_jump : runDecoded [firstCall] (readyFirst c.cpu) = calledFirst c :=
  first_edge _ _ (first_site c)

private theorem first_registers : CallRegisters c false (calledFirst c) := by
  have regs := first_facts c.cpu
  have marked := first_branch c
  refine ⟨marked.pc, marked.sp.trans regs.stack, marked.link, ?_, ?_⟩
  · have same : (calledFirst c).readReg64 .x0 = (readyFirst c.cpu).readReg64 .x0 := marked.reg 0#5 (by decide)
    rw [same, regs.firstInput, coefficient_geometry]
    simp
  · have same : (calledFirst c).readReg64 .x1 = (readyFirst c.cpu).readReg64 .x1 := marked.reg 1#5 (by decide)
    rw [same, regs.firstDest, sign_slot_geometry]
    rfl

theorem first_saved_output : (calledFirst c).readReg64 .x19 = c.cpu.readReg64 .x1 :=
  ((first_branch c).reg 19#5 (by decide)).trans (first_facts c.cpu).destination

theorem first_saved_input : (calledFirst c).readReg64 .x20 = c.cpu.readReg64 .x0 :=
  ((first_branch c).reg 20#5 (by decide)).trans (first_facts c.cpu).baseInput

theorem first_is_live : (calledFirst c).status = .Running :=
  (first_branch c).status.trans ((first_facts c.cpu).live.trans c.live)

theorem first_memory : (calledFirst c).mem = frameMem c.cpu 112#64 :=
  (first_branch c).mem.trans (first_facts c.cpu).memory

theorem first_native : ∃ seen, seen.length = beforeFirst.length + 1 ∧
    seen = decodedEvents beforeFirst c.cpu ++ [instructionObservation firstCall (readyFirst c.cpu)] ∧
    LinkedExecution (imageAt base) c.cpu seen (calledFirst c) ∧ ChildPoint c false (calledFirst c) := by
  obtain ⟨seen, n, trace, entryPath⟩ := first_fragment c.pc c.wrapperLoaded
    (by rw [c.enters, (first_facts c.cpu).live]; exact c.live)
  rw [c.enters] at entryPath
  have call := first_call_path (first_site c) (entryPath.keeps_code c.wrapperLoaded)
    ((first_facts c.cpu).live.trans c.live)
  rw [first_jump c] at call
  have program := entryPath.append call
  refine ⟨_, ?_, ?_, program, component_ready program (first_is_live c) (first_registers c)⟩
  · simp [n]
  · rw [trace]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
