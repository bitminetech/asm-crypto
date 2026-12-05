import Proofs.BlsFp2Sgn0.ARMStart
import Proofs.BlsFp2Sgn0.ARMBody

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFp2SignBit.ARM64 (BranchFields markCall mark_call keeps_readable)
open Crypto.HMACSHA256.ARM64 (decodedEvents read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

variable {base : Word} {c : Invocation base} {seen : List InstructionObservation} {mid : State}

theorem scratch_reads (path : LinkedExecution (imageAt base) c.cpu seen mid)
    (stack : mid.sp = c.cpu.sp - 144#64) : TableReads mid.mem mid.sp := by
  have read (off : Nat) (fit : off + 8 ≤ 48) :
      mid.mem.canRead (mid.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stack, ← scratch_address]
    apply caller_region_read _ _ (regionSlice_valid _ _ _ c.stackValid (by decide : 176 + 48 ≤ 320)) _ _ _ fit
    intro p held
    exact keeps_readable path p 1 (c.readStack p (regionSlice_inside _ _ _ c.stackValid
      (by decide : 176 + 48 ≤ 320) p held))
  have first := read 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  exact ⟨first, read 8 (by decide), read 16 (by decide), read 24 (by decide), read 32 (by decide), read 40 (by decide)⟩

theorem aligned_stack (c : Invocation base) (s : State) (stack : s.sp = c.cpu.sp - 144#64) :
    s.spAligned = true := by
  unfold State.spAligned
  rw [stack]
  exact beq_iff_eq.mpr (Crypto.BlsFpSignBit.ARM64.stack_aligned_sub _ _ (beq_iff_eq.mp c.stackAligned) (by decide))

def calledSecond (base : Word) (s : State) : State :=
  markCall (prepared s) (base + 124#64) (canonicalBase base)

private theorem second_branch (base : Word) (s : State) :
    BranchFields (prepared s) (base + 124#64) (canonicalBase base) := mark_call _ _ _

structure SecondFacts (c : Invocation base) (s : State) : Prop where
  registers : CallRegisters c true (calledSecond base s)
  live : (calledSecond base s).status = .Running
  lowParity : (calledSecond base s).readReg64 .x21 =
    parityBit (Crypto.BlsFpNeg.ARM64.readWords s.mem s.sp)
  lowZero : (calledSecond base s).readReg64 .x22 =
    zeroBit (Crypto.BlsFpNeg.ARM64.readWords s.mem s.sp)
  retainedOutput : (calledSecond base s).readReg64 .x19 = c.cpu.readReg64 .x0

theorem second_native {g : ChildPoint c false (calledFirst c)} (result : ComponentResult g mid)
    (prior : LinkedExecution (imageAt base) c.cpu seen mid) :
    ∃ middle, middle.length = beforeSecond.length + 1 ∧
      middle = decodedEvents beforeSecond mid ++ [instructionObservation secondCall (prepared mid)] ∧
      LinkedExecution (imageAt base) mid middle (calledSecond base mid) ∧
      ChildPoint c true (calledSecond base mid) ∧ SecondFacts c mid := by
  have site : mid.pc = base + 52#64 := result.returns.trans g.link
  have stack := result.abi.stack.trans g.stack
  have ready := prepare_effect mid (aligned_stack c mid stack) (scratch_reads prior stack)
  have executing := ready.status.trans result.live
  have fields := second_branch base mid
  obtain ⟨placed, n, trace, preparation⟩ := second_fragment site (prior.keeps_code c.wrapperLoaded) executing
  have branch : (prepared mid).pc = base + 120#64 := by
    rw [ready.pc, site, BitVec.add_assoc]
    rfl
  have call := second_call_path branch ((prior.append preparation).keeps_code c.wrapperLoaded) executing
  rw [second_edge _ _ branch] at call
  have piece : LinkedExecution (imageAt base) mid _ (calledSecond base mid) := preparation.append call
  have source : mid.readReg64 .x20 = c.cpu.readReg64 .x1 :=
    (congrFun result.abi.nonvolatile 2).trans (first_saved_input c)
  have destination : mid.readReg64 .x19 = c.cpu.readReg64 .x0 :=
    (congrFun result.abi.nonvolatile 1).trans (first_saved_output c)
  have regs : CallRegisters c true (calledSecond base mid) := by
    refine ⟨fields.pc, fields.sp.trans (ready.stack.trans stack), fields.link, ?_, ?_⟩
    · have retained : (calledSecond base mid).readReg64 .x1 = (prepared mid).readReg64 .x1 := fields.reg 1#5 (by decide)
      rw [retained, ready.input, source, coefficient_address]
      rfl
    · have retained : (calledSecond base mid).readReg64 .x0 = (prepared mid).readReg64 .x0 := fields.reg 0#5 (by decide)
      rw [retained, ready.scratch, stack, scratch_address]
  have live := fields.status.trans executing
  refine ⟨_, by simp [n], by rw [trace], piece, component_ready (prior.append piece) live regs, regs, live,
    (fields.reg 21#5 (by decide)).trans ready.lowParity, (fields.reg 22#5 (by decide)).trans ready.lowZero,
    (fields.reg 19#5 (by decide)).trans (ready.output.trans destination)⟩

end Crypto.BlsFp2Sgn0.ARM64
