import Proofs.BlsHashToG2.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsHashToG2.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.Poly1305.X86_64 (callerEnter move)

def capture : List Instr := callerEnter 200#64 7 ++
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx]

theorem capture_shape (adx : Bool) : (code adx).take 11 = capture := by cases adx <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  length : t.regs.get .rdx = s.regs.get .rdx
  msg : t.regs.get .rdi = s.regs.get .rdi
  dst : t.regs.get .rsi = s.regs.get .rsi
  savedMsg : t.regs.get .rbx = s.regs.get .rdi
  savedDst : t.regs.get .rbp = s.regs.get .rsi
  work : t.regs.get .r12 = s.regs.get .rdx
  point : t.regs.get .r13 = s.regs.get .rcx
  stack : t.regs.get .rsp = s.regs.get .rsp - 248#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 29#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 200#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, alive, live, atMoves, registers, memory,
      Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsHashToG2.X86_64
