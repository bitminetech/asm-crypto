import Proofs.KzgQuotientInDomain.X86Frame
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.Kzg.QuotientInDomain.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def pointers := [move .rbx .r8,move .rbp .rdi,move .r12 .rsi,move .r13 .rdx,move .r14 .rcx,
  leaWord .r15 .r14 131072#64 7,move .rdi .r14]

theorem capture_bytes : setup = callerEnter 72#64 4 ++ pointers := by decide +kernel

structure Initialized (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  dest : t.regs.get .rbx = s.regs.get .r8
  point : t.regs.get .rbp = s.regs.get .rdi
  poly : t.regs.get .r12 = s.regs.get .rsi
  value : t.regs.get .r13 = s.regs.get .rdx
  roots : t.regs.get .r14 = s.regs.get .rcx
  factors : t.regs.get .r15 = s.regs.get .rcx + 131072#64
  first : t.regs.get .rdi = s.regs.get .rcx
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 39#64

theorem initial_effect (s : Cpu) (live : s.ms = none) : Initialized s (execute setup s) := by
  rw [capture_bytes, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 72#64 4
  constructor <;>
    simp (config := {decide := true}) [pointers, execute, move_effect, lea_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.Kzg.QuotientInDomain.X86_64
