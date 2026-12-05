import Proofs.BlsFp12MulLine.X86Invocation
import Proofs.BlsFp12MulLine.Memory
import Proofs.BlsFp2Neg.X86Entry
import Proofs.HMACSHA256.X86Setup
import Proofs.Poly1305.X86BlockTail

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (mov)

structure Pointers (start curr : Cpu) : Prop where
  accumulator : curr.regs.get .rbx = (layout start).accumulator
  line : curr.regs.get .rbp = (layout start).line
  work : curr.regs.get .rsp = (layout start).scratch

def captureState (s : Cpu) := execute capture s

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers s t
  pc : t.rip = s.rip + 23#64
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : Cpu) (running : s.ms = none) : Captured s (captureState s) := by
  rw [captureState, capture, Crypto.Poly1305.X86_64.execute_append,
    caller_enter_execution _ _ _ running]
  let q := Crypto.Poly1305.X86_64.enteredCaller s 1352#64 7
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 1352#64 7
  change q.regs = s.regs.set .rsp (callerStack s 1352#64) at regs
  have runningQ : q.ms = none := live.trans running
  change Captured s (step (mov .rbp .rsi) (step (mov .rbx .rdi) q))
  let moveState (x : Cpu) (d source : GPR) :=
    { x with regs := x.regs.set d (x.regs.get source), rip := x.rip + 3#64 }
  have eval (x : Cpu) (d source : GPR) (l : x.ms = none) :
      step (mov d source) x = moveState x d source :=
    Crypto.HMACSHA256.X86_64.move_reg x d source 3 l
  rw [eval q .rbx .rdi runningQ,
    eval (moveState q .rbx .rdi) .rbp .rsi runningQ]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, memory, runningQ⟩
  · simp (config := {decide := true}) [moveState, layout, regs, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, callerStack, Regs.get_set_same, Regs.get_set_ne,
      BitVec.sub_sub]
  · change q.rip + 3#64 + 3#64 = _
    rw [pc]
    simp only [BitVec.add_assoc, show 10#64 + (7#64 + (3#64 + 3#64)) = 23#64 from rfl]

theorem Pointers.address {s t : Cpu} (p : Pointers s t) (a : Operand) :
    t.regs.get (baseReg a) + BitVec.ofNat 64 a.offset = a.address (layout s) := by
  cases a with
  | line i => simp only [baseReg, Operand.address, Operand.base, p.line]
  | writable d =>
    cases d with
    | accumulator i => simp only [baseReg, Operand.address, Operand.base, Destination.base, p.accumulator]
    | scratch i => simp only [baseReg, Operand.address, Operand.base, Destination.base, p.work]

end Crypto.BlsFp12MulLine.X86_64
