import Proofs.AES128GCMAE.X86InitialCode

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect leaWord lea_word_effect)

def addRegisters (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
def ctrMode : Instr := ⟨.mov .d (.reg .r9) (.imm 1#64), 6⟩

theorem x86_payload_code :
    ciphertextArgs = [move .rdi .rsp, leaWord .rsi .rsp 800#64 8, loadWord .rdx .r12 8#64 5,
      addRegisters .rdx .r12, leaWord .rcx .r14 24#64 4, move .r8 .r15, ctrMode] ∧
    associatedArgs = [loadWord .rax .r13 8#64 4, addRegisters .rax .r13, move .rdx .rax,
      loadWord .rcx .r13 16#64 4, leaWord .rdi .rsp 768#64 8, leaWord .rsi .rsp 704#64 8] ∧
    authenticationArgs = [leaWord .rax .r14 24#64 4, move .rdx .rax, move .rcx .r15,
      leaWord .rdi .rsp 768#64 8, leaWord .rsi .rsp 704#64 8] := by
  decide +kernel

theorem add_registers_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (addRegisters dst src) s = {s with
      regs := s.regs.set dst (s.regs.get dst + s.regs.get src),
      flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags,
      rip := s.rip + 3#64} := by
  simp [addRegisters, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.trunc_q, Flags.addResult]

theorem ctr_mode_effect (s : Cpu) (live : s.ms = none) :
    step ctrMode s = {s with regs := s.regs.set .r9 1#64, rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [ctrMode, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.trunc, Value.writeView, Size.mask]

structure CiphertextSetup (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = s.ms
  pc : out.rip = s.rip + 32#64
  schedule : out.regs.get .rdi = s.regs.get .rsp
  counter : out.regs.get .rsi = s.regs.get .rsp + 800#64
  input : out.regs.get .rdx = s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12 + 8#64)
  output : out.regs.get .rcx = s.regs.get .r14 + 24#64
  count : out.regs.get .r8 = s.regs.get .r15
  mode : out.regs.get .r9 = 1#64
  kept : ∀ r : GPR, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → out.regs.get r = s.regs.get r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3400000 in
theorem place_ciphertext_arguments (s : Cpu) (live : s.ms = none) : CiphertextSetup s (execute ciphertextArgs s) := by
  rw [x86_payload_code.1]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, lea_word_effect, load_word_effect, add_registers_effect, ctr_mode_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, live.symm, rfl, rfl, rfl, (BitVec.add_comm _ _), rfl, rfl, rfl, ?_⟩
  intro r a b c d e f
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ c.symm,
    Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm, Regs.get_set_ne _ _ _ _ f.symm]

structure HashSetup (s out : Cpu) (source : Val) (len : Val) (span : Nat) : Prop where
  memory : out.mem = s.mem
  live : out.ms = s.ms
  pc : out.rip = s.rip + BitVec.ofNat 64 span
  state : out.regs.get .rdi = s.regs.get .rsp + 768#64
  key : out.regs.get .rsi = s.regs.get .rsp + 704#64
  input : out.regs.get .rdx = source
  count : out.regs.get .rcx = len
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3600000 in
theorem place_associated_arguments (s : Cpu) (live : s.ms = none) :
    HashSetup s (execute associatedArgs s) (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .r13 + 8#64))
      (s.mem.readSize .q (s.regs.get .r13 + 16#64)) 30 := by
  rw [x86_payload_code.2.1]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, lea_word_effect, load_word_effect, add_registers_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, live.symm, rfl, rfl, rfl, BitVec.add_comm _ _, rfl, ?_⟩
  intro r a b c d e
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm,
    Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm]

set_option maxRecDepth 10000 in
theorem place_authentication_arguments (s : Cpu) (live : s.ms = none) :
    HashSetup s (execute authenticationArgs s) (s.regs.get .r14 + 24#64) (s.regs.get .r15) 26 := by
  rw [x86_payload_code.2.2]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, lea_word_effect, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, live.symm, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r a b c d e
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm,
    Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm]

end Crypto.AES128GCMAE.X86_64
