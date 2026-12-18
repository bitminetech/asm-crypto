import Proofs.BlsSimpleSwu.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.Poly1305.X86_64 (callerEnter move)

def tableAddress : Instr :=
  ⟨.lea .q .r12 {ripRel := true, disp := BitVec.ofNat 64 (x86TableDelta - 30)}, 7⟩

def capture : List Instr := callerEnter 888#64 7 ++ [move .rbx .rdi, move .rbp .rsi, tableAddress]

theorem capture_shape (adx : Bool) : (code adx).take 10 = capture := by cases adx <;> decide +kernel

private theorem table_effect (s : Cpu) (live : s.ms = none) :
    step tableAddress s =
      { s with
        regs := s.regs.set .r12 (s.rip + BitVec.ofNat 64 (x86TableDelta - 23))
        rip := s.rip + 7#64} := by
  rw [tableAddress, step_lea _ _ _ live]
  · simp (config := {decide := true}) [Ea.offset, Value.writeView_q,
      x86TableDelta, BitVec.add_assoc]
  · rfl

structure Captured (s t : Cpu) : Prop where
  output : t.regs.get .rbx = s.regs.get .rdi
  input : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r12 = s.rip + BitVec.ofNat 64 x86TableDelta
  stack : t.regs.get .rsp = s.regs.get .rsp - 936#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 30#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 888#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, table_effect, x86TableDelta, alive, live, atMoves, registers, memory,
      Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

#print axioms capture_shape
#print axioms capture_effect

end Crypto.BlsSimpleSwu.X86_64
