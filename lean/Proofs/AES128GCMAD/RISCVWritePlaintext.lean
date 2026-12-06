import Proofs.AES128GCMAD.RISCVDecipherRun

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations region_access_write)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperOutputCapacity)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_subset regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell canWrite_write64)
open Crypto.ChaCha20 (atByte)
open Crypto.Reference (ByteList aes128Expand gcmCiphertext gcmCiphertext_size gcmEncryptedPayload gcmEncryptedPayload_size)

def decryptedBytes {base : Addr} (call : Invocation base) : ByteArray :=
  gcmCiphertext (aes128Expand call.key) call.iv (gcmEncryptedPayload call.sealed.bytes)

theorem decrypted_size {base : Addr} (call : Invocation base) : (decryptedBytes call).size = call.sealed.bytes.size - 16 := by
  simp only [decryptedBytes, gcmCiphertext_size, gcmEncryptedPayload_size]

def plaintextValue {base : Addr} (call : Invocation base) : ByteList :=
  ⟨(wrapperOutputCapacity call.cpu).toNat, 24, decryptedBytes call⟩

def outputHeader {base : Addr} (call : Invocation base) : Region := regionSlice (outputBuffer call.cpu call.outputExtent) 8 16

def successWritten {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 (16 + (call.sealed.bytes.size - 16))

theorem written_inside_output {base : Addr} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (successWritten call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p :=
  regionSlice_inside _ _ _ call.outputAccess.valid (by
    have extent := room.trans call.capacity
    change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent
    omega)

theorem header_inside_written {base : Addr} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (outputHeader call).Contains p → (successWritten call).Contains p :=
  regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide) (by omega)
    (by
      have extent := room.trans call.capacity
      change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent
      omega)

theorem payload_inside_written {base : Addr} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (plaintextPayload call).Contains p → (successWritten call).Contains p :=
  regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide) (by omega)
    (by
      have extent := room.trans call.capacity
      change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent
      omega)

def plaintextHeaderOps : List Op :=
  [scalar (.addi 5 0 24) 2, scalar (.store .double 5 21 8) 4,
    scalar (.store .double 22 21 16) 4, scalar (.addi 10 0 0) 2]

def headerWord (s : CPU) (i : Nat) : Addr := if i = 0 then 24#64 else s.reg 22#5

def headerMemory (s : CPU) : Arm64.Memory := writeWords s.mem (s.reg 21#5 + 8#64) (headerWord s) 2

set_option maxRecDepth 11000 in
private theorem header_code : checkFragment 0x26c plaintextHeaderOps = true := by decide +kernel

structure HeaderResult (s out : CPU) : Prop where
  pc : out.pc = s.pc + 12#64
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = headerMemory s

set_option maxRecDepth 11000 in
theorem header_effect (s : CPU) : HeaderResult s (runDecoded plaintextHeaderOps s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero _
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [plaintextHeaderOps, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, zero, headerMemory, headerWord, writeWords, BitVec.add_assoc]

private theorem header_grants {base : Addr} (call : Invocation base) {s : CPU} {before : List (List Access)}
    (path : NativePath call call.cpu before s) (work : WorkRegisters call s) (fits : 24 ≤ call.outputExtent) :
    DataGrants plaintextHeaderOps s := by
  have rights (off : Nat) (width : off + 8 ≤ 24) (aligned : off % 8 = 0) :
      (Access.write (s.reg 21#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [work.arguments.output]
    exact region_access_write _ _ call.outputAccess.valid (fun p h => path.keeps_write p (call.outputAccess.writes p h))
      off .double (by change off + 8 ≤ call.outputExtent; omega) call.outputAligned aligned
  have first := rights 8 (by decide) (by decide)
  have second := rights 16 (by decide) (by decide)
  simp only [plaintextHeaderOps, DataGrants]
  simpa (config := {decide := true}) only [scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_write, Crypto.RISCV64.Width.store, Access.permitted, canWrite_write64,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_write,
    if_false, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true, true_and] using
    (And.intro first (And.intro second True.intro))

theorem header_native {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (deciphered : DecipherResult call entry s)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    let out := runDecoded plaintextHeaderOps s
    Serial base s (observations plaintextHeaderOps s) out ∧ HeaderResult s out ∧ out.pc = wrapperPC base 0x278 := by
  have effect := header_effect s
  refine ⟨wrapper_segment call path header_code deciphered.returns (header_grants call path deciphered.work ?_), effect, ?_⟩
  · have extent := room.trans call.capacity
    omega
  · rw [effect.pc, deciphered.returns, wrapper_pc_plus]

theorem header_preserves_cell {base : Addr} (call : Invocation base) {s : CPU} (work : WorkRegisters call s)
    (fits : 24 ≤ call.outputExtent) (p : Addr) (outside : ¬(outputHeader call).Contains p) :
    (headerMemory s).cells p = s.mem.cells p := by
  have valid := regionSlice_valid _ 8 16 call.outputAccess.valid (by omega : 8 + 16 ≤ call.outputExtent)
  have far := caller_outside_delta _ valid p outside
  apply writeWords_outside
  rw [work.arguments.output]
  exact far

private theorem header_read_offset (s : CPU) : (headerMemory s).read64 (s.reg 21#5 + 8#64) = 24#64 := by
  have word : (headerMemory s).read64 ((s.reg 21#5 + 8#64) + 0#64) = 24#64 :=
    writeWords_word s.mem (s.reg 21#5 + 8#64) (headerWord s) 2 0 (by decide) (by decide)
  rw [BitVec.add_zero] at word
  exact word

private theorem header_read_count (s : CPU) : (headerMemory s).read64 (s.reg 21#5 + 16#64) = s.reg 22#5 := by
  have word : (headerMemory s).read64 ((s.reg 21#5 + 8#64) + 8#64) = s.reg 22#5 :=
    writeWords_word s.mem (s.reg 21#5 + 8#64) (headerWord s) 2 1 (by decide) (by decide)
  rw [BitVec.add_assoc] at word
  exact word

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2800000 in
theorem header_encoded {base : Addr} (call : Invocation base) {entry s out : CPU}
    (deciphered : DecipherResult call entry s) (header : HeaderResult s out)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (capacity : out.mem.read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu) :
    EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base (plaintextValue call) := by
  have extent := room.trans call.capacity
  have fits : 24 ≤ call.outputExtent := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change out.mem.read64 (call.cpu.reg 14#5) = _
    rw [capacity, plaintextValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change out.mem.read64 (call.cpu.reg 14#5 + 8#64) = 24#64
    have address : call.cpu.reg 14#5 + 8#64 = s.reg 21#5 + 8#64 :=
      congrArg (· + 8#64) deciphered.work.arguments.output.symm
    rw [header.memory, address]
    exact header_read_offset s
  · change out.mem.read64 (call.cpu.reg 14#5 + 16#64) = BitVec.ofNat 64 (decryptedBytes call).size
    have address : call.cpu.reg 14#5 + 16#64 = s.reg 21#5 + 16#64 :=
      congrArg (· + 16#64) deciphered.work.arguments.output.symm
    have n : s.reg 22#5 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
      rw [← deciphered.work.count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [header.memory, address, decrypted_size]
    exact (header_read_count s).trans n
  · intro i
    have bounded : i.val < call.sealed.bytes.size - 16 := by
      have h := i.isLt
      change i.val < (decryptedBytes call).size at h
      rwa [decrypted_size] at h
    let p := call.cpu.reg 14#5 + BitVec.ofNat 64 (24 + i.val)
    have pos : p = atByte (plaintextPayload call).base i.val := by
      simp only [p, atByte, plaintextPayload, regionSlice, outputBuffer, BitVec.ofNat_add, BitVec.add_assoc]
    have hit : (plaintextPayload call).Contains p := by
      rw [pos]
      exact caller_region_contains_offset _ (plaintext_payload_geometry call room).1 i.val bounded
    have outside : ¬(outputHeader call).Contains p := fun inside =>
      regionSlices_disjoint _ 8 16 24 (call.sealed.bytes.size - 16) call.outputAccess.valid (by decide) extent p ⟨inside, hit⟩
    change out.mem.read8 p = _
    rw [header.memory, read8_of_cell p (header_preserves_cell call deciphered.work fits p outside), pos]
    exact deciphered.bytes ⟨i.val, bounded⟩

end Crypto.AES128GCMAD.RISCV64
