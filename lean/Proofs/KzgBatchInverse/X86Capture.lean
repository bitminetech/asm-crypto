import Proofs.KzgBatchInverse.X86Frame
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.Kzg.BatchInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def initial := callerEnter 72#64 4 ++ [move .rbx .rdx, move .rbp .rdi, loadWord .r12 .rsi 0 3]
def setup (adx : Bool) := span adx 10 11

theorem capture_bytes (adx : Bool) : init adx = initial ++ setup adx := by cases adx <;> decide +kernel

structure Initialized (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  dest : t.regs.get .rbx = s.regs.get .rdx
  source : t.regs.get .rbp = s.regs.get .rdi
  count : t.regs.get .r12 = (pushedMemory s 6).readSize .q (s.regs.get .rsi)
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 23#64

theorem initial_effect (s : Cpu) (live : s.ms = none) : Initialized s (execute initial s) := by
  rw [initial, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 72#64 4
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, load_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
