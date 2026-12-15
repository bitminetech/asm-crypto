import Proofs.BlsEthAggregatePubkeys.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

theorem capture_bytes :
    capture = callerEnter 152#64 7 ++ [move .rbp .rsi, leaWord .rsi .rsp 0 4] := by
  decide +kernel

theorem restore_bytes : restore = Crypto.HMACSHA256.X86_64.returnCode 152#64 7 := by decide +kernel

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 200#64
  input : t.regs.get .rdi = s.regs.get .rdi
  outputSaved : t.regs.get .rbp = s.regs.get .rsi
  scratch : t.regs.get .rsi = t.regs.get .rsp
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 24#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture_bytes, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 152#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, lea_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsEthAggregatePubkeys.X86_64
