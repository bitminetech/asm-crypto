import Proofs.KzgProofImpl.X86Exit
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.Kzg.ProofImpl.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def capture := setupOps.take 17
def header := setupOps.drop 17

theorem setup_split : setup = capture ++ header := by decide +kernel

def pointers := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,
  move .r14 .r8,move .r15 .r9,move .rcx .r15,move .rsi .rbp,move .rdi .r12,
  leaWord .rdx .r13 655360#64 7]

theorem capture_bytes : capture = callerEnter 8#64 4 ++ pointers := by decide +kernel

structure Initialized (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  settings : t.regs.get .rbx = s.regs.get .rdi
  poly : t.regs.get .rbp = s.regs.get .rsi
  z : t.regs.get .r12 = s.regs.get .rdx
  work : t.regs.get .r13 = s.regs.get .rcx
  proof : t.regs.get .r14 = s.regs.get .r8
  y : t.regs.get .r15 = s.regs.get .r9
  first : t.regs.get .rdi = s.regs.get .rdx
  second : t.regs.get .rsi = s.regs.get .rsi
  third : t.regs.get .rdx = s.regs.get .rcx + 655360#64
  fourth : t.regs.get .rcx = s.regs.get .r9
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 48#64

theorem initial_effect (s : Cpu) (live : s.ms = none) : Initialized s (execute capture s) := by
  rw [capture_bytes, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 8#64 4
  constructor <;>
    simp (config := {decide := true}) [pointers, execute, move_effect, lea_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.Kzg.ProofImpl.X86_64
