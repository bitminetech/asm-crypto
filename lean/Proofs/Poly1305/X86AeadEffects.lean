import Proofs.Poly1305.X86AeadCode

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem add_reg_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (addReg dst src) s = { s with
      regs := s.regs.set dst (s.regs.get dst + s.regs.get src)
      flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags
      rip := s.rip + 3#64 } := by
  rw [addReg, step_add_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]

theorem save_word_effect (s : Cpu) (base : GPR) (offset : Word) (src : GPR) (len : Nat) (live : s.ms = none) :
    step (saveWord base offset src len) s = { s with
      mem := s.mem.writeSize .q (s.regs.get base + offset) (s.regs.get src)
      rip := s.rip + BitVec.ofNat 64 len } := by
  rw [saveWord, step_mov_mem_reg _ _ _ live rfl]
  simp [Cpu.getReg, Value.trunc_q, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem store_immediate_effect (s : Cpu) (base : GPR) (offset imm : Word) (len : Nat) (live : s.ms = none) :
    step (storeImmediate base offset imm len) s = { s with
      mem := s.mem.writeSize .q (s.regs.get base + offset) imm
      rip := s.rip + BitVec.ofNat 64 len } := by
  rw [storeImmediate, step_mov s _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, BitVec.add_comm]

def cipherArgs (mode : AeadMode) : List Instr :=
  match mode with
  | .seal => sealCipherArgs
  | .openPacket => openCipherArgs

def cipherSource (mode : AeadMode) (s : Cpu) : Word :=
  match mode with
  | .seal => s.mem.readSize .q (s.regs.get .r12 + 8#64) + s.regs.get .r12
  | .openPacket => s.mem.readSize .q (s.regs.get .rsp + 160#64)

def cipherArgsBytes : AeadMode → Word
  | .seal => 26#64
  | .openPacket => 26#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem cipher_args_effect (mode : AeadMode) (s : Cpu) (live : s.ms = none) :
    let out := execute (cipherArgs mode) s
    out.rip = s.rip + cipherArgsBytes mode ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = ((((((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set .rdx 1#64).set
      .rcx (cipherSource mode s)).set .r8 (s.regs.get .r14 + 24#64)).set .r9 (s.regs.get .r15)) := by
  cases mode <;> simp only [cipherArgs, sealCipherArgs, openCipherArgs, execute, List.foldl_cons, List.foldl_nil]
  all_goals
    simp (config := {decide := true}) [move_effect, immediate_effect, load_word_effect, add_reg_effect,
      lea_word_effect, live, Value.trunc, Size.mask, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same,
      BitVec.add_assoc, cipherSource, cipherArgsBytes]

def recordCipher (mode : AeadMode) : List Instr :=
  match mode with
  | .seal => sealCipherRecord
  | .openPacket => openCipherRecord

def recordedCipher (mode : AeadMode) (s : Cpu) : Word :=
  match mode with
  | .seal => s.regs.get .r14 + 24#64
  | .openPacket => cipherSource .seal s

def cipherRecordBytes : AeadMode → Word
  | .seal => 12#64
  | .openPacket => 16#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem cipher_record_effect (mode : AeadMode) (s : Cpu) (live : s.ms = none) :
    let out := execute (recordCipher mode) s
    out.rip = s.rip + cipherRecordBytes mode ∧ out.ms = none ∧
    out.mem = s.mem.writeSize .q (s.regs.get .rsp + 160#64) (recordedCipher mode s) ∧
    out.regs = s.regs.set .rax (recordedCipher mode s) := by
  cases mode <;> simp only [recordCipher, sealCipherRecord, openCipherRecord, execute, List.foldl_cons, List.foldl_nil]
  all_goals
    simp (config := {decide := true}) [lea_word_effect, load_word_effect, add_reg_effect, save_word_effect,
      live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same, BitVec.add_assoc, recordedCipher,
      cipherSource, cipherRecordBytes]

def aadSource (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .r13 + 8#64) + s.regs.get .r13
def aadCount (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .r13 + 16#64)

def blockArguments (s : Cpu) (src n : Word) : Regs :=
  (((s.regs.set .rdi (s.regs.get .rsp + 64#64)).set .rsi src).set .rdx n).set .rcx 1#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem aad_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadAadArgs s
    out.rip = s.rip + 21#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = blockArguments s (aadSource s) (aadCount s) := by
  simp only [aeadAadArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, add_reg_effect, immediate_effect,
    live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same, Value.trunc, Size.mask, aadSource,
    aadCount, blockArguments, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem data_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadDataArgs s
    out.rip = s.rip + 21#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = blockArguments s (cipherSource .openPacket s) (s.regs.get .r15) := by
  simp only [aeadDataArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, move_effect, immediate_effect,
    live, Regs.get_set_ne, Regs.get_set_same, Value.trunc, Size.mask, cipherSource,
    blockArguments, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem lengths_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadLengthsArgs s
    out.rip = s.rip + 46#64 ∧ out.ms = none ∧
    out.mem = (s.mem.writeSize .q (s.regs.get .rsp + 128#64) (aadCount s)).writeSize .q
      (s.regs.get .rsp + 136#64) (s.regs.get .r15) ∧
    out.regs = blockArguments {s with regs := s.regs.set .rax (s.regs.get .r15)}
      (s.regs.get .rsp + 128#64) 16#64 := by
  simp only [aeadLengthsArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, move_effect, save_word_effect,
    immediate_effect, live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same, Value.trunc,
    Size.mask, aadCount, blockArguments, BitVec.add_assoc]

theorem emit_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadEmitArgs s
    out.rip = s.rip + 13#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = (s.regs.set .rdi (s.regs.get .rsp + 64#64)).set .rsi (s.regs.get .rsp + 144#64) := by
  simp only [aeadEmitArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, live, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Poly1305.X86_64
