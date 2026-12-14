import Proofs.BlsFp12CyclotomicPow.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 13440
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.ARM64.Linked (PureOperation)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure BitTest {base : Word} (c : Invocation base) (s out : Arm64.State)
    (bit : Bool) (events : List InstructionObservation) : Prop where
  run : LinkedExecution base s events out
  pc : out.pc = base + if bit then 288#64 else 308#64
  regs : LoopRegisters c out
  counter : out.readReg64 .x22 = s.readReg64 .x22
  memory : out.mem = s.mem
  length : events.length = 2
  trace : events = decodedEvents [testBit, skipMultiply] s

theorem test_exponent_bit {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 280#64)
    (bounded : (s.readReg64 .x22).toNat < 64) :
    ∃ events, BitTest c s (runDecoded [testBit, skipMultiply] s)
      ((exponent c.cpu).getLsbD (s.readReg64 .x22).toNat) events := by
  let shifted := runDecoded [testBit] s
  let out := runDecoded [testBit, skipMultiply] s
  have shiftedPC : shifted.pc = base + 284#64 := by
    rw [show shifted = runDecoded [testBit] s from rfl, shift_effect]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have shiftedLive : shifted.status = .Running := by
    rw [show shifted = runDecoded [testBit] s from rfl, shift_effect]
    exact regs.live
  have branch : out = if (shifted.readReg64 .x9).getLsbD 0 == false then shifted.setPC (shifted.pc + 24#64)
      else shifted.advancePC := rfl
  have facts : out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.readReg64 .x19 = s.readReg64 .x19 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
    rw [branch]
    split
    all_goals rw [show shifted = runDecoded [testBit] s from rfl, shift_effect]
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have outLive : out.status = .Running := facts.2.1.trans regs.live
  have one := wrapper_step (offset := 280) pc (by decide) regs.live (ctx.code .wrapper)
    branch_sites.2.2.2.2.1 (.pure (PureOperation.variableShiftRight64 _ _ _)) shiftedLive
  have two := wrapper_step (offset := 284) shiftedPC (by decide) shiftedLive ((ctx.advance one).code .wrapper)
    branch_sites.2.2.2.2.2.1 (.pure (PureOperation.testBit _ _ _ _ _)) outLive
  have outPc := multiply_guard s bounded
  rw [pc, regs.exp] at outPc
  have nextPC : out.pc = base + if (exponent c.cpu).getLsbD (s.readReg64 .x22).toNat then 288#64 else 308#64 := by
    rw [outPc]
    split <;> simp_all [BitVec.add_assoc]
  have platform : PlatformFrame s out := by
    rw [branch]
    split
    all_goals rw [show shifted = runDecoded [testBit] s from rfl, shift_effect]
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  have loop : LoopRegisters c out := {
    dst := facts.2.2.2.1.trans regs.dst
    src := facts.2.2.2.2.1.trans regs.src
    exp := facts.2.2.2.2.2.1.trans regs.exp
    stack := facts.2.2.1.trans regs.stack
    aligned := by rw [facts.2.2.1]; exact regs.aligned
    stackAligned := by unfold Arm64.State.spAligned; rw [facts.2.2.1]; exact regs.stackAligned
    live := outLive
    saved := regs.saved.trans (SavesFrame.of_memory facts.1)
    platform := regs.platform.trans platform
  }
  exact ⟨_, one.append two, nextPC, loop, facts.2.2.2.2.2.2, facts.1, rfl, rfl⟩

structure LatchResult {base : Word} (c : Invocation base) (s out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  run : LinkedExecution base s events out
  pc : out.pc = base + if s.readReg64 .x22 = 0#64 then 344#64 else 268#64
  regs : LoopRegisters c out
  counter : out.readReg64 .x22 = s.readReg64 .x22 - 1#64
  memory : out.mem = s.mem
  length : events.length = 2
  trace : events = decodedEvents latch s

theorem finish_round {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 336#64)
    (bounded : (s.readReg64 .x22).toNat < 64) :
    ∃ events, LatchResult c s (runDecoded latch s) events := by
  let mid := runDecoded [decrement] s
  let out := runDecoded latch s
  have midPc : mid.pc = base + 340#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have midLive : mid.status = .Running := regs.live
  have final : out = if Arm64.ConditionHolds .GE mid.pstate then mid.setPC (mid.pc + (-72#64))
    else mid.advancePC := rfl
  have h : out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
    rw [final]
    split <;> exact ⟨rfl, rfl, rfl⟩
  have live : out.status = .Running := h.2.1.trans regs.live
  have one := wrapper_step (offset := 336) pc (by decide) regs.live (ctx.code .wrapper)
    (by decide +kernel : Crypto.Poly1305.ARM64.decodeAt program 336 = some decrement)
    (.localStep (by decide)) midLive
  have two := wrapper_step (offset := 340) midPc (by decide) midLive ((ctx.advance one).code .wrapper)
    branch_sites.2.2.2.2.2.2.2.2 (.localStep (by decide)) live
  have changed := latch_control s bounded
  have ready : out.pc = base + if s.readReg64 .x22 = 0#64 then 344#64 else 268#64 := by
    rw [changed.2, pc]
    split <;> simp [BitVec.add_assoc]
  let keep := fun n : Nat => n == 18 || n == 19 || n == 20 || n == 21
  have allowed : latch.all (preservesRegisters keep) = true := by decide +kernel
  have saved := decoded_register_frame keep latch s allowed
  have next : LoopRegisters c out := {
    dst := (saved.regs 19#5 rfl).trans regs.dst
    src := (saved.regs 20#5 rfl).trans regs.src
    exp := (saved.regs 21#5 rfl).trans regs.exp
    stack := h.2.2.trans regs.stack
    aligned := by rw [h.2.2]; exact regs.aligned
    stackAligned := by unfold Arm64.State.spAligned; rw [h.2.2]; exact regs.stackAligned
    live := live
    saved := regs.saved.trans (SavesFrame.of_memory h.1)
    platform := regs.platform.trans (platform_of_frame keep rfl allowed)
  }
  exact ⟨_, one.append two, ready, next, changed.1, h.1, rfl, rfl⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
