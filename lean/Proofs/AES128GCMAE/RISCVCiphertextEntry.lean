import Proofs.AES128GCMAE.RISCVCiphertextGeometry
import Proofs.AES128GCMAE.RISCVInitialCipher
import Proofs.AES128GCMAE.RISCVInitialGrants

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg Width)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations ctrXorPC region_access_read)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)

theorem NativePath.shared_cell {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (p : Addr) (shared : call.scope.shared p) :
    s.mem.cells p = call.cpu.mem.cells p := by
  apply path.keeps_unwritable
  apply Bool.eq_false_iff.mpr
  exact fun writes => call.separate p (call.permissions.write p writes) shared

theorem NativePath.input_encoding {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) : EncodedByteList s.mem (inputBuffer call.cpu call.inputExtent).base call.plaintext :=
  call.inputEncoding.preserved call.inputLayout call.inputSize call.inputAccess.valid
    (fun p h => path.shared_cell call p (.inr (.inr (.inl h))))

theorem NativePath.aad_encoding {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) : EncodedByteList s.mem (aadBuffer call.cpu call.aadExtent).base call.associated :=
  call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
    (fun p h => path.shared_cell call p (.inr (.inr (.inr (.inl h)))))

theorem WorkRegisters.count_nat {base : Addr} {call : Invocation base} {s : CPU} (work : WorkRegisters call.cpu s) :
    (s.reg 22#5).toNat = call.plaintext.bytes.size := by
  rw [work.count]
  exact input_count call

private theorem ciphertext_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (work : WorkRegisters call.cpu s) : DataGrants ciphertextArgs s := by
  have fit : 8 + 8 ≤ call.inputExtent := by
    obtain ⟨header, _, _, payload⟩ := call.inputLayout
    have := call.inputSize
    omega
  have grant : (Access.read (s.reg 19#5 + 8#64) .double).permitted s.mem = true := by
    rw [work.input]
    exact region_access_read _ _ call.inputAccess.valid (fun p h => path.keeps_read p (call.inputAccess.bytes p h))
      8 .double fit call.inputAligned (by decide)
  simp only [ciphertextArgs, DataGrants]
  simpa (config := {decide := true}) only [scalar, jal, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, if_false, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, Bool.and_true, true_and] using (And.intro grant True.intro)

attribute [local irreducible] runDecoded

set_option maxRecDepth 11000 in
theorem ciphertext_entry {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (encrypted : InitialCipherResult call entry s) :
    Serial base s (observations ciphertextArgs s) (runDecoded ciphertextArgs s) ∧
      PlacedCiphertext call (runDecoded ciphertextArgs s) := by
  have args := ciphertext_args_effect s
  have encoded := path.input_encoding call
  have place : PlacedCiphertext call (runDecoded ciphertextArgs s) := by
    refine ⟨?_, ?_, args.stack.trans encrypted.stack, args.keys.trans encrypted.stack,
      args.counter.trans (congrArg (· + 800#64) encrypted.stack), ?_, ?_,
      (congrArg BitVec.toNat args.count).trans encrypted.work.count_nat, args.mode, ?_, ?_⟩
    · rw [args.pc, encrypted.returns]
      simp [wrapperPC, ctrXorPC, aesBase, Crypto.AES128CTR.RISCV64.ctrXorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [args.link, encrypted.returns, wrapper_pc_plus]
    · rw [args.source, encrypted.work.input]
      have offset := encoded.offset
      change s.mem.read64 (call.cpu.reg 12#5 + 8#64) = BitVec.ofNat 64 call.plaintext.offset at offset
      rw [offset]
      rfl
    · rw [args.target, encrypted.work.output]
      rfl
    · rw [args.payload, encrypted.work.output]
      rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [args.saved _ (by decide)]
      exacts [encrypted.work.iv, encrypted.work.input, encrypted.work.associated, encrypted.work.output, encrypted.work.count]
  exact ⟨wrapper_segment call path rv_ciphertext_args encrypted.returns (ciphertext_grants call path encrypted.work), place⟩

end Crypto.AES128GCMAE.RISCV64
