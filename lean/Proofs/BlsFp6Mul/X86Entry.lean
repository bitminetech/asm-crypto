import Proofs.BlsFp6Mul.X86Fragments
import Proofs.BlsFp6Mul.Memory
import Proofs.BlsFp2Neg.X86Entry
import Proofs.HMACSHA256.X86Setup
import Proofs.Poly1305.X86BlockTail

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (mov)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rsp - 824#64,
    ⟨s.regs.get .rsp - 1144#64, 320⟩⟩

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 1144#64, 1144⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure Pointers (start curr : Cpu) : Prop where
  output : curr.regs.get .rbx = (layout start).result
  left : curr.regs.get .rbp = (layout start).left
  right : curr.regs.get .r12 = (layout start).right
  work : curr.regs.get .rsp = (layout start).work

def captureState (s : Cpu) := execute capture s

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers s t
  pc : t.rip = s.rip + 26#64
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : Cpu) (running : s.ms = none) : Captured s (captureState s) := by
  rw [captureState, capture, Crypto.Poly1305.X86_64.execute_append,
    caller_enter_execution _ _ _ running]
  let q := Crypto.Poly1305.X86_64.enteredCaller s 776#64 7
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 776#64 7
  change q.regs = s.regs.set .rsp (callerStack s 776#64) at regs
  have runningQ : q.ms = none := live.trans running
  change Captured s (step (mov .r12 .rdx) (step (mov .rbp .rsi) (step (mov .rbx .rdi) q)))
  let moveState (x : Cpu) (d source : GPR) :=
    { x with regs := x.regs.set d (x.regs.get source), rip := x.rip + 3#64 }
  have eval (x : Cpu) (d source : GPR) (l : x.ms = none) :
      step (mov d source) x = moveState x d source :=
    Crypto.HMACSHA256.X86_64.move_reg x d source 3 l
  rw [eval q .rbx .rdi runningQ,
    eval (moveState q .rbx .rdi) .rbp .rsi runningQ,
    eval (moveState (moveState q .rbx .rdi) .rbp .rsi) .r12 .rdx runningQ]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, memory, runningQ⟩
  · simp (config := {decide := true}) [moveState, layout, regs, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, callerStack, Regs.get_set_same, Regs.get_set_ne,
      BitVec.sub_sub]
  · change q.rip + 3#64 + 3#64 + 3#64 = _
    rw [pc]
    simp only [BitVec.add_assoc, show 10#64 + (7#64 + (3#64 + (3#64 + 3#64))) = 26#64 from rfl]

theorem Pointers.address {s t : Cpu} (p : Pointers s t) (a : Operand) :
    t.regs.get (baseReg a) + BitVec.ofNat 64 a.offset = a.resolve (layout s) := by
  cases a
  · rw [show baseReg (.left _) = .rbp from rfl, p.left]; rfl
  · rw [show baseReg (.right _) = .r12 from rfl, p.right]; rfl
  · rw [show baseReg (.scratch _) = .rsp from rfl, p.work]; rfl

end Crypto.BlsFp6Mul.X86_64
