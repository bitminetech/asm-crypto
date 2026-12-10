import Proofs.BlsFp2SignBit.ARMStandardStart

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpCanonical.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {base : Word} {c : Invocation base} {seen : List InstructionObservation} {mid : State}

def calledSecond (base : Word) (s : State) : State :=
  markCall (readySecond s) (base + 60#64) (signBase base)

private theorem address_first_resume {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    mid.pc = base + 48#64 := result.returns.trans g.link

private theorem second_sp {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    mid.sp = c.cpu.sp - 112#64 := result.abi.stack.trans g.stack

private theorem second_branch (base : Word) (s : State) : BranchFields (readySecond s) (base + 60#64) (signBase base) :=
  mark_call _ _ _

private theorem second_ready_sp (s : State) : (readySecond s).sp = s.sp := rfl

private theorem second_input {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    mid.readReg64 .x20 = c.cpu.readReg64 .x0 := by
  have inherited : mid.readReg64 .x20 = (calledFirst c).readReg64 .x20 := congrFun result.abi.nonvolatile 2
  exact inherited.trans (first_saved_input c)

private theorem bind_second_input (s : State) :
    (readySecond s).readReg64 .x0 = s.readReg64 .x20 + 48#64 := by
  simp [readySecond, State.setPC, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem bind_second_result (s : State) :
    (readySecond s).readReg64 .x1 = s.sp + 104#64 := by
  simp [readySecond, State.setPC, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem second_registers {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    CallRegisters c true (calledSecond base mid) := by
  have fields := second_branch base mid
  refine ⟨fields.pc, fields.sp.trans ((second_ready_sp mid).trans (second_sp (mid := mid) result)), fields.link, ?_, ?_⟩
  · have same : (calledSecond base mid).readReg64 .x0 = (readySecond mid).readReg64 .x0 :=
      (second_branch base mid).reg 0#5 (by decide)
    rw [same, bind_second_input, second_input result, coefficient_geometry]
    rfl
  · have same : (calledSecond base mid).readReg64 .x1 = (readySecond mid).readReg64 .x1 :=
      (second_branch base mid).reg 1#5 (by decide)
    rw [same, bind_second_result, second_sp result, sign_slot_geometry]
    rfl

theorem second_saved_output {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    (calledSecond base mid).readReg64 .x19 = c.cpu.readReg64 .x1 := by
  have inherited : mid.readReg64 .x19 = (calledFirst c).readReg64 .x19 := congrFun result.abi.nonvolatile 1
  have unchanged : (readySecond mid).readReg64 .x19 = mid.readReg64 .x19 := by
    simp [readySecond, State.setPC, State.readReg64, State.writeReg64, Arm64.Reg.x19,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact ((second_branch base mid).reg 19#5 (by decide)).trans (unchanged.trans (inherited.trans (first_saved_output c)))

theorem second_saved_input {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid) :
    (calledSecond base mid).readReg64 .x20 = c.cpu.readReg64 .x0 := by
  have unchanged : (readySecond mid).readReg64 .x20 = mid.readReg64 .x20 := by
    simp [readySecond, State.setPC, State.readReg64, State.writeReg64, Arm64.Reg.x20,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact ((second_branch base mid).reg 20#5 (by decide)).trans (unchanged.trans (second_input result))

theorem second_memory (base : Word) (s : State) : (calledSecond base s).mem = s.mem :=
  (second_branch base s).mem.trans (show (readySecond s).mem = s.mem from rfl)

theorem second_native {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid)
    (prior : LinkedExecution (imageAt base) c.cpu seen mid) :
    ∃ middle, middle.length = beforeSecond.length + 1 ∧
      middle = decodedEvents beforeSecond mid ++ [instructionObservation secondCall (readySecond mid)] ∧
      LinkedExecution (imageAt base) mid middle (calledSecond base mid) ∧ ChildPoint c true (calledSecond base mid) := by
  have site := address_first_resume result
  have running : (readySecond mid).status = .Running := result.status
  obtain ⟨placed, n, trace, preparation⟩ := second_fragment site (prior.keeps_code c.wrapperLoaded)
    (by rw [second_entry]; exact running)
  rw [second_entry] at preparation
  have branch : (readySecond mid).pc = base + 56#64 := by
    change mid.pc + 8#64 = base + 56#64
    rw [site, BitVec.add_assoc]
    rfl
  have call := second_call_path branch ((prior.append preparation).keeps_code c.wrapperLoaded) running
  rw [second_edge _ _ branch] at call
  have piece : LinkedExecution (imageAt base) mid _ (calledSecond base mid) := preparation.append call
  refine ⟨_, ?_, ?_, piece, component_ready (prior.append piece) result.status (second_registers result)⟩
  · simp [n]
  · rw [trace]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
