import Proofs.BlsFastAggregateVerifyCached.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.Poly1305.X86_64 (callerEnter move)

def entryCode : List Instr := callerEnter 328#64 7

theorem capture_shape (adx : Bool) : (code adx).take 7 = entryCode := by cases adx <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  key : t.regs.get .rdi = s.regs.get .rdi
  indices : t.regs.get .rsi = s.regs.get .rsi
  cache : t.regs.get .rdx = s.regs.get .rdx
  message : t.regs.get .rcx = s.regs.get .rcx
  signature : t.regs.get .r8 = s.regs.get .r8
  work : t.regs.get .r9 = s.regs.get .r9
  stack : t.regs.get .rsp = s.regs.get .rsp - 376#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 17#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute entryCode s) := by
  rw [entryCode, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 328#64 7
  constructor <;>
    simp (config := {decide := true}) [alive, live, atMoves, registers, memory,
       Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
