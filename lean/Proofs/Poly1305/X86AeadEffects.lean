import Proofs.Poly1305.X86AeadCode

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (dataAccesses operandAccess byteView_read64 byteView_write64 byteView)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (copy_offset_distance)

theorem add_reg_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (addReg dst src) s = { s with
      regs := s.regs.set dst (s.regs.get dst + s.regs.get src)
      flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags
      rip := s.rip + 3#64 } := by
  rw [addReg, step_add_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]

def cipherArgs (mode : AeadMode) : List Instr :=
  match mode with
  | .seal => sealCipherArgs
  | .openPacket => openCipherArgs

def cipherSource (mode : AeadMode) (s : Cpu) : Word :=
  match mode with
  | .seal => s.mem.readSize .q (s.regs.get .r12 + 8#64) + s.regs.get .r12
  | .openPacket => s.mem.readSize .q (s.regs.get .rsp + 160#64)

def cipherArgsBytes : AeadMode → Word
  | .seal => 53#64
  | .openPacket => 53#64

theorem xor_counter_one (s : Cpu) (live : s.ms = none) :
    step aeadXorCounter s = {s with
      mem := s.mem.writeSize .d (s.regs.get .rsp + 128#64) 1#64
      rip := s.rip + 11#64} := by
  have running : s.stopped = false := by simp [Cpu.stopped, live]
  simp [aeadXorCounter, step, running, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset, fromReg, Value.trunc, Size.mask, BitVec.add_comm]

def cipherArgMemory (s : Cpu) :=
  (s.mem.writeSize .d (s.regs.get .rsp + 128#64) 1#64).writeSize .q
    (s.regs.get .rsp + 136#64) (s.regs.get .r15)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem cipher_args_effect (mode : AeadMode) (s : Cpu) (live : s.ms = none)
    (source : cipherSource mode {s with mem := s.mem.writeSize .d (s.regs.get .rsp + 128#64) 1#64}
      = cipherSource mode s) :
    let out := execute (cipherArgs mode) s
    out.rip = s.rip + cipherArgsBytes mode ∧ out.ms = none ∧ out.mem = cipherArgMemory s ∧
    out.regs = ((((((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set
      .rdx (s.regs.get .rsp + 128#64)).set .rcx (cipherSource mode s)).set
      .r8 (s.regs.get .rsp + 136#64)).set .r9 (s.regs.get .r14 + 24#64)) := by
  cases mode <;> simp only [cipherArgs, sealCipherArgs, openCipherArgs, execute, List.foldl_cons, List.foldl_nil]
  all_goals
    simp (config := {decide := true}) [move_effect, xor_counter_one, load_word_effect, add_reg_effect, save_word_effect,
      lea_word_effect, live, Value.trunc, Size.mask, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same,
      BitVec.add_assoc, cipherArgMemory, cipherArgsBytes, cipherSource] at source ⊢
    rw [source]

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

def blockArguments (s : Cpu) (src : Word) : Regs :=
  ((s.regs.set .rdi (s.regs.get .rsp + 64#64)).set .rsi src).set .rdx (s.regs.get .rsp)

def aeadControlMemory (mem : Mem) (sp count : Word) : Mem :=
  (mem.writeSize .q sp count).writeSize .q (sp + 8#64) 1#64

theorem aead_control_memory_count (m : Mem) (sp count : Word) :
    (aeadControlMemory m sp count).readSize .q sp = count := by
  rw [aeadControlMemory, byteView_read64, byteView_write64]
  trans (m.writeSize .q sp count).readSize .q sp
  · rw [byteView_read64]
    apply read64_eq_of_cells
    intro i
    apply write64_cells_outside
    rw [Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (BitVec.ofNat 64 i.val).toNat = i.val from (BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt (by have := i.isLt; omega))]
    have := i.isLt
    omega
  · exact readSize_writeSize_q _ _ _

theorem aead_control_memory_pad (m : Mem) (sp count : Word) :
    (aeadControlMemory m sp count).readSize .q (sp + 8#64) = 1#64 :=
  readSize_writeSize_q _ _ _

theorem aead_control_memory_outside (m : Mem) (sp count p : Word) (apart : 16 ≤ (p - sp).toNat) :
    (byteView (aeadControlMemory m sp count)).cells p = (byteView m).cells p := by
  have next : 8 ≤ (p - (sp + 8#64)).toNat := by
    rw [copy_offset_distance _ _ 8 (by omega)]
    omega
  rw [aeadControlMemory, byteView_write64, write64_cells_outside _ _ _ _ next, byteView_write64,
    write64_cells_outside _ _ _ _ (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem aad_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadAadArgs s
    out.rip = s.rip + 33#64 ∧ out.ms = none ∧ out.mem = aeadControlMemory s.mem (s.regs.get .rsp) (aadCount s) ∧
    out.regs = blockArguments s (aadSource s) := by
  simp only [aeadAadArgs, aeadControlArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, add_reg_effect, save_word_effect,
    store_immediate_effect, live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same, aadSource,
    aadCount, blockArguments, aeadControlMemory, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem data_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadDataArgs s
    out.rip = s.rip + 33#64 ∧ out.ms = none ∧
    out.mem = aeadControlMemory s.mem (s.regs.get .rsp) (s.regs.get .r15) ∧
    out.regs = blockArguments s (cipherSource .openPacket s) := by
  simp only [aeadDataArgs, aeadControlArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, move_effect, save_word_effect,
    store_immediate_effect, live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same, cipherSource,
    blockArguments, aeadControlMemory, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem lengths_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadLengthsArgs s
    out.rip = s.rip + 57#64 ∧ out.ms = none ∧
    out.mem = aeadControlMemory ((s.mem.writeSize .q (s.regs.get .rsp + 128#64) (aadCount s)).writeSize .q
      (s.regs.get .rsp + 136#64) (s.regs.get .r15)) (s.regs.get .rsp) 16#64 ∧
    out.regs = blockArguments {s with regs := s.regs.set .rax (s.regs.get .r15)} (s.regs.get .rsp + 128#64) := by
  simp only [aeadLengthsArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, move_effect, save_word_effect,
    store_immediate_effect, live, Regs.get_set_ne, Regs.get_set_same, Regs.set_set_same,
    aadCount, blockArguments, aeadControlMemory, BitVec.add_assoc]

theorem emit_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadEmitArgs s
    out.rip = s.rip + 13#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = (s.regs.set .rdi (s.regs.get .rsp + 64#64)).set .rsi (s.regs.get .rsp + 144#64) := by
  simp only [aeadEmitArgs, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [lea_word_effect, live, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Poly1305.X86_64
