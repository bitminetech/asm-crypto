import Proofs.BlsKeyCacheFill.X86Frame
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyCacheFill.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def initial := callerEnter 152#64 7 ++ [move .rbx .rdi, loadWord .rbp .rsi 0 3,
  move .r12 .rcx, loadWord .rax .r12 24 5, move .r13 .rbp]
def sumGate := span 12 2

theorem capture_bytes : capture = initial ++ sumGate := by decide +kernel

structure Initialized (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 200#64
  source : t.regs.get .rbx = s.regs.get .rdi
  first : t.regs.get .rbp = (pushedMemory s 6).readSize .q (s.regs.get .rsi)
  bound : t.regs.get .r13 = (pushedMemory s 6).readSize .q (s.regs.get .rsi)
  dest : t.regs.get .r12 = s.regs.get .rcx
  countPtr : t.regs.get .rdx = s.regs.get .rdx
  capacity : t.regs.get .rax = (pushedMemory s 6).readSize .q (s.regs.get .rcx + 24#64)
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 34#64

theorem initial_effect (s : Cpu) (live : s.ms = none) : Initialized s (execute initial s) := by
  rw [initial, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 152#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, load_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.X86_64
