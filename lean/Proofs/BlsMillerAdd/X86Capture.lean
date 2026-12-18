import Proofs.BlsMillerAdd.X86Sites
import Proofs.BlsFp2Neg.X86Entry

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsMiller (Layout)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution enteredCaller entered_caller_state)
open Crypto.KzgBitReversal.X86_64 (move)

def locations (s : Cpu) : Layout :=
  ⟨true, s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rcx,
    s.regs.get .rsp - 728#64, ⟨s.regs.get .rsp - 2712#64, 1984⟩⟩

def capture : List Instr := callerEnter 680#64 7 ++
  [move .rbp .rdi, move .r12 .rsi, move .r13 .rdx, move .rbx .rcx, move .r14 .rsp]

theorem capture_code (adx : Bool) :
    ((bytes adx).take capture.length).mapM decodeChunk = some capture := by
  cases adx <;> decide +kernel

structure Pointers (l : Layout) (s : Cpu) : Prop where
  point : s.regs.get .rbp = l.t
  affine : s.regs.get .r12 = l.q
  scalar : s.regs.get .r13 = l.p
  line : s.regs.get .rbx = l.line
  work : s.regs.get .r14 = l.work
  sp : s.regs.get .rsp = l.work

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers (locations s) t
  memory : t.mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6
  live : t.ms = s.ms
  pc : t.rip = s.rip + 32#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨running, enteredPc, regs, mem⟩ := entered_caller_state s 680#64 7
  have asPoly (d r : GPR) : move d r = Crypto.Poly1305.X86_64.move d r := rfl
  simp (config := {decide := true}) [asPoly, execute, Crypto.Poly1305.X86_64.move_effect, live,
    running, enteredPc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, mem, live.symm, ?_⟩ <;>
    simp (config := {decide := true}) [locations, Regs.get_set_ne, Regs.get_set_same,
      Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]

#print axioms capture_code
#print axioms capture_effect

end Crypto.BlsMillerAdd.X86_64
