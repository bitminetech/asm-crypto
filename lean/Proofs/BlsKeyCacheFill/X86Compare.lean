import Proofs.BlsKeyCacheFill.X86Status
namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem xor_memory_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .q (.reg dst) (.mem (fromReg base offset)), len⟩ s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get base + offset)
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, Value.writeView_q, BitVec.add_comm]

private theorem or_word_effect (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst ||| s.regs.get src
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

def differenceAt (s : Cpu) (off : Val) :=
  s.mem.readSize .q (s.regs.get .r15 + (off+8#64)) ^^^ s.mem.readSize .q (s.regs.get .r14 + off)

structure Compared (s t : Cpu) (acc pc : Val) : Prop where
  rip : t.rip = pc
  memory : t.mem = s.mem
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  index : t.regs.get .rbp = s.regs.get .rbp
  cache : t.regs.get .r12 = s.regs.get .r12
  stop : t.regs.get .r13 = s.regs.get .r13
  keys : t.regs.get .rbx = s.regs.get .rbx
  key : t.regs.get .r14 = s.regs.get .r14
  entry : t.regs.get .r15 = s.regs.get .r15
  value : t.regs.get .rax = acc
  zero : t.flags.zf = (acc == 0#64)

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem compare_initial (s : Cpu) (live : s.ms = none) :
    Compared s (execute compareStart s) 0#64 (s.rip+2#64) := by
  simp only [compareStart,execute,List.foldl_cons,List.foldl_nil,zero_rax _ live]
  constructor <;> simp (config := {decide := true}) [live,Regs.get_set_same,Regs.get_set_ne,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc]

theorem compare_next (s : Cpu) (live : s.ms = none) (off : Val) (width : Nat) :
    Compared s (execute (compareWord off width) s) (s.regs.get .rax ||| differenceAt s off)
      (s.rip + 4#64 + BitVec.ofNat 64 width + 3#64) := by
  simp only [compareWord,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,xor_memory_effect _ _ _ _ _ (by exact live),
      or_word_effect _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [differenceAt,Regs.get_set_ne,Regs.get_set_same,live,
    Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]

end Crypto.BlsKeyCacheFill.X86_64
