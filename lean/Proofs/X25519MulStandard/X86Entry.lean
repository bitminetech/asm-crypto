import Proofs.X25519MulStandard.X86ColumnSchedule

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute)

def reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩

def restore : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩

def stackBase (s : Cpu) : Val := s.regs.get .rsp - 72

theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step reserve s = {s with
      regs := s.regs.set .rsp (stackBase s),
      flags := Flags.sub .q (s.regs.get .rsp) 72 s.flags,
      rip := s.rip + 4#64} := by
  rw [reserve, step_sub_reg_imm _ _ _ live]
  simp [stackBase, Value.writeView_q, Value.trunc_q, Flags.subResult, Cpu.getReg]

theorem restore_effect (s : Cpu) (live : s.ms = none) :
    step restore s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 72),
      flags := Flags.add .q (s.regs.get .rsp) 72 s.flags,
      rip := s.rip + 4#64} := by
  rw [restore, Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live (by rfl)]
  simp [Value.writeView_q, Value.trunc_q, Crypto.Poly1305.addWord_add, Cpu.readOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip]

structure EntryFrame (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = stackBase s
  left : t.regs.get .rsi = s.regs.get .rsi
  right : t.regs.get .rcx  = s.regs.get .rdi
  target : t.regs.get .rdi = s.regs.get .rdx
  live : t.ms = none
  zero : (readAccumulator t).value = 0

theorem entry_effect (s : Cpu) (live : s.ms = none) : EntryFrame s (execute entry s) := by
  let a := step reserve s
  let b0 := step (Crypto.X25519.MulA24.X86_64.mov .rcx .rdi) a
  let b := step (Crypto.X25519.MulA24.X86_64.mov .rdi .rdx) b0
  let c := step (zeroRegister .r8) b
  let d := step (zeroRegister .r9) c
  let e := step (zeroRegister .r10) d
  have aLive : a.ms = none := by rw [show a = step reserve s from rfl, reserve_effect s live]; exact live
  have b0Live : b0.ms = none := by rw [show b0 = step _ a from rfl, step_move a .rcx .rdi aLive]; exact aLive
  have before : b.regs = ((s.regs.set .rsp (stackBase s)).set .rcx (s.regs.get .rdi)).set .rdi (s.regs.get .rdx) ∧
      b.mem = s.mem ∧ b.ms = none := by
    rw [show b = step _ b0 from rfl, step_move b0 .rdi .rdx b0Live, show b0 = step _ a from rfl,
      step_move a .rcx .rdi aLive, show a = step reserve s from rfl,
      reserve_effect s live]
    simp (config := {decide := true}) [Regs.get_set_ne, live]
  obtain ⟨r8, m8, l8, _⟩ := step_clear b .r8 before.2.2
  obtain ⟨r9, m9, l9, _⟩ := step_clear c .r9 l8
  obtain ⟨r10, m10, l10, _⟩ := step_clear d .r10 l9
  change c.regs = _ at r8
  change d.regs = _ at r9
  change e.regs = _ at r10
  change EntryFrame s e
  refine ⟨m10.trans (m9.trans (m8.trans before.2.1)), ?_, ?_, ?_, ?_, l10, ?_⟩ <;>
    simp (config := {decide := true}) [readAccumulator, Accumulator.value, r10, r9, r8,
      before.1, Regs.get_set_same, Regs.get_set_ne]

end Crypto.X25519.Mul.Standard.X86_64
