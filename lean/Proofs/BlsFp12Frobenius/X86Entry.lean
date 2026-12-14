import Proofs.BlsFp12Frobenius.X86Wrapper
import Proofs.BlsFp12Frobenius.Memory
import Proofs.BlsFp2Neg.X86Entry
import Proofs.Poly1305.X86BlockTail

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (mov)

def output (s : Cpu) := s.regs.get .rsi
def input (s : Cpu) := s.regs.get .rdi
def scratch (s : Cpu) := s.regs.get .rsp - 152#64
def powers (base : Val) := base + BitVec.ofInt 64 x86PowersDelta
def positions (base : Val) := base + BitVec.ofInt 64 x86PositionsDelta

structure Pointers (base : Val) (initial current : Cpu) (i : Nat) : Prop where
  dst : current.regs.get .rbx = output initial
  src : current.regs.get .rbp = input initial
  factor : current.regs.get .r12 = powers base
  index : current.regs.get .r13 = BitVec.ofNat 64 i
  stack : current.regs.get .rsp = scratch initial

structure Captured (initial current : Cpu) : Prop where
  pointers : Pointers initial.rip initial current 0
  pc : current.rip = initial.rip + 30#64
  mem : current.mem = pushedMemory initial 6
  live : current.ms = none

def captureState (s : Cpu) := execute capture s

set_option maxRecDepth 13000 in
set_option maxHeartbeats 5000000 in
theorem capture_effect (s : Cpu) (running : s.ms = none) : Captured s (captureState s) := by
  rw [captureState, capture, execute_append, caller_enter_execution _ _ _ running]
  let q := Crypto.Poly1305.X86_64.enteredCaller s 104#64 4
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 104#64 4
  change q.regs = s.regs.set .rsp (callerStack s 104#64) at regs
  change q.mem = pushedMemory s 6 at memory
  have liveQ : q.ms = none := live.trans running
  let moveState (x : Cpu) (d src : GPR) := { x with regs := x.regs.set d (x.regs.get src), rip := x.rip + 3#64 }
  have move (x : Cpu) (d src : GPR) (l : x.ms = none) :
      step (mov d src) x = moveState x d src := Crypto.HMACSHA256.X86_64.move_reg x d src 3 l
  have delta : 27#64 + BitVec.ofInt 64 (x86PowersDelta - 27) = BitVec.ofInt 64 x86PowersDelta := by decide +kernel
  change Captured s (step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
    (step ⟨.lea .q .r12 (relative (BitVec.ofInt 64 (x86PowersDelta - 27))), 7⟩
      (step (mov .rbp .rdi) (step (mov .rbx .rsi) q))))
  rw [move q .rbx .rsi liveQ, move (moveState q .rbx .rsi) .rbp .rdi liveQ]
  let moved := moveState (moveState q .rbx .rsi) .rbp .rdi
  have factorPc : moved.rip + 7#64 = s.rip + 27#64 := by
    change q.rip + 3#64 + 3#64 + 7#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have loadedFactor : step ⟨.lea .q .r12 (relative (BitVec.ofInt 64 (x86PowersDelta - 27))), 7⟩ moved =
      { moved with regs := moved.regs.set .r12 (powers s.rip), rip := s.rip + 27#64 } := by
    have movedLive : moved.ms = none := liveQ
    simp [X86.step, Cpu.stopped, movedLive, Cpu.setReg, Cpu.setRip, relative, Ea.addr, Ea.offset,
      powers, factorPc, BitVec.add_assoc, delta]
  change Captured s (step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
    (step ⟨.lea .q .r12 (relative (BitVec.ofInt 64 (x86PowersDelta - 27))), 7⟩ moved))
  rw [loadedFactor]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [X86.step, Cpu.stopped, liveQ, wellFormed2, Operand.isMem, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      moved, moveState, regs, output, input, scratch, callerStack, Regs.get_set_same, Regs.get_set_ne,
      Value.writeView, Crypto.X86_64.trunc32, BitVec.sub_sub, BitVec.add_assoc, memory]

end Crypto.BlsFp12Frobenius.X86_64
