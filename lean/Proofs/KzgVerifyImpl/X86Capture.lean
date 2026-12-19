import Proofs.Poly1305.X86MacFragments
import Proofs.KzgVerifyImpl.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.Kzg.VerifyImpl.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.Poly1305.X86_64 (callerEnter move)

def entryCode : List Instr := callerEnter 8#64 4 ++
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, Crypto.Poly1305.X86_64.leaWord .r13 .rbp 384 7]

theorem capture_shape (adx : Bool) : (code adx).take 11 = entryCode := by cases adx <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  inputValid : t.regs.get .rdx = s.regs.get .rdx
  setup : t.regs.get .rdi = s.regs.get .rdi
  area : t.regs.get .rsi = s.regs.get .rsi
  savedSetup : t.regs.get .rbx = s.regs.get .rdi
  savedArea : t.regs.get .rbp = s.regs.get .rsi
  output : t.regs.get .r12 = s.regs.get .rdx
  pairs : t.regs.get .r13 = s.regs.get .rsi + 384#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 30#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute entryCode s) := by
  rw [entryCode, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 8#64 4
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, Crypto.Poly1305.X86_64.lea_word_effect, alive, live, atMoves, registers, memory,
      Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.Kzg.VerifyImpl.X86_64
