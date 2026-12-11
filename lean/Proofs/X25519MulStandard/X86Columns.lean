import Proofs.X25519MulStandard.X86Program
import Proofs.X86_64.UnsignedMultiply
import Proofs.X25519Mul.Columns

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.X86_64 (mulOperand step_multiply_memory)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.X86_64 (load_word_effect step_mov step_add_operand step_adc_operand add_carry adc_carry)
open Crypto.X25519.Add (Word)

def readAccumulator (s : Cpu) : Accumulator := ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10⟩

def leftWord (s : Cpu) (i : Nat) : Word :=
  s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (i * 8))

def rightWord (s : Cpu) (j : Nat) : Word :=
  s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (j * 8))

structure ColumnFrame (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  left : t.regs.get .rsi = s.regs.get .rsi
  right : t.regs.get .rcx = s.regs.get .rcx
  target : t.regs.get .rdi = s.regs.get .rdi
  live : t.ms = none

theorem ColumnFrame.trans {s t u : Cpu} (st : ColumnFrame s t) (tu : ColumnFrame t u) :
    ColumnFrame s u :=
  ⟨tu.memory.trans st.memory, tu.stack.trans st.stack, tu.left.trans st.left,
    tu.right.trans st.right, tu.target.trans st.target, tu.live⟩

private theorem addWord_comm (a b : Word) (c : Bool) : addWord a b c = addWord b a c := by
  simp [addWord, Nat.add_comm]

theorem step_column_multiply (s : Cpu) (j : Nat) (live : s.ms = none) :
    step (memoryMultiply j) s =
      let a := s.regs.get .rax
      let b := rightWord s j
      let (p, h) := Crypto.Poly1305.mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip (s.rip + BitVec.ofNat 64 (if j = 0 then 3 else 4)) := by
  unfold memoryMultiply
  rw [show (⟨.muldiv .mul .q (.mem (fromReg .rcx (BitVec.ofNat 64 (j * 8)))),
      if j = 0 then 3 else 4⟩ : Instr) = mulOperand _ _ from rfl, step_multiply_memory _ _ _ live (by rfl)]
  simp [rightWord, Ea.addr, Ea.offset, fromReg, Cpu.getReg, BitVec.add_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem multiply_accumulate_effect (s : Cpu) (i j : Nat) (live : s.ms = none) :
    let t := execute (multiplyAccumulate i j) s
    readAccumulator t = (accumulate (readAccumulator s) (leftWord s i) (rightWord s j)).1 ∧
      ColumnFrame s t := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [multiplyAccumulate, execute, load_word_effect, step_column_multiply,
      Crypto.X25519.MulA24.X86_64.add, adcRegister, adcZero, step_add_operand, step_adc_operand, live,
      add_carry, adc_carry, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Value.writeView,
      Regs.get_set_same, Regs.get_set_ne, Operand.isMem, wellFormed2, Value.trunc_q,
      BitVec.add_assoc, readAccumulator, leftWord, rightWord, accumulate, addWord_comm, BitVec.add_comm]

end Crypto.X25519.Mul.Standard.X86_64
