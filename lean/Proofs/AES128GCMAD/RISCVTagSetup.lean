import Proofs.AES128GCMAD.RISCVHashCompose
import Proofs.AES128GCMAD.RISCVTag
import Proofs.AES128GCMAE.RISCVTagValue

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations region_access_read)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack full_words_read64 full_words_value)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (aes128Expand gcmBlockValue gcmEncryptedPayload gcmEncryptedPayload_size gcmTag)
open AES128GHASH.RV64 (fullWords)
open EthLib.Base.ByteOrder (ofBE_toBE toBE)

def expectedTagOps : List Op :=
  [scalar (.load .double 5 2 768) 4, scalar (.load .double 6 2 776) 4,
    scalar (.load .double 7 2 720) 4, scalar (.load .double 28 2 728) 4,
    scalar (.xor 5 5 7) 4, scalar (.xor 6 6 28) 4]

set_option maxRecDepth 11000 in
private theorem expected_tag_code : checkFragment 0x198 expectedTagOps = true := by decide +kernel

structure TagRegisters (s out : CPU) : Prop where
  next : out.pc = s.pc + 24#64
  memory : out.mem = s.mem
  lo : out.reg 5#5 = s.mem.read64 (s.reg 2#5 + 768#64) ^^^ s.mem.read64 (s.reg 2#5 + 720#64)
  hi : out.reg 6#5 = s.mem.read64 (s.reg 2#5 + 776#64) ^^^ s.mem.read64 (s.reg 2#5 + 728#64)
  keeps : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → out.reg r = s.reg r

attribute [local irreducible] Arm64.Memory.read64

set_option maxRecDepth 11000 in
theorem expected_tag_effect (s : CPU) : TagRegisters s (runDecoded expectedTagOps s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [expectedTagOps, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, BitVec.add_assoc]
  · rfl
  · simp (config := {decide := true}) [expectedTagOps, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
  · simp (config := {decide := true}) [expectedTagOps, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
  · intro r h5 h6 h7 h28
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op member
    simp only [expectedTagOps, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fun hit => h5 (Option.some.inj hit).symm, fun hit => h6 (Option.some.inj hit).symm,
      fun hit => h7 (Option.some.inj hit).symm, fun hit => h28 (Option.some.inj hit).symm,
      fun hit => h5 (Option.some.inj hit).symm, fun hit => h6 (Option.some.inj hit).symm]

private theorem tag_setup_data {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (sp : s.reg 2#5 = wrapperStack call.cpu) : DataGrants expectedTagOps s := by
  have rights (off : Nat) (fit : off + 8 ≤ 928) (aligned : off % 8 = 0) :
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    have range := work_slot_geometry call 0 928 (by decide)
    have address : (workSlot call.cpu 0 928).base = s.reg 2#5 := by
      rw [sp]
      change wrapperStack call.cpu + 0#64 = _
      exact BitVec.add_zero _
    have alignedBase : (workSlot call.cpu 0 928).base.toNat % 8 = 0 := by
      rw [address, sp]
      have padding := workspace_aligned call
      omega
    rw [← address]
    exact region_access_read _ _ range.1 (fun p h => path.keeps_read p (call.stackAccess.bytes p (range.2 p h)))
      off .double fit alignedBase aligned
  simp only [expectedTagOps, DataGrants]
  simpa (config := {decide := true}) only [scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, if_false, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, Bool.and_true, true_and] using
    (And.intro (rights 768 (by decide) (by decide)) (And.intro (rights 776 (by decide) (by decide))
      (And.intro (rights 720 (by decide) (by decide)) (And.intro (rights 728 (by decide) (by decide)) True.intro))))

private theorem reverse_xor (a b : Addr) : Arm64.rev64 (a ^^^ b) = Arm64.rev64 a ^^^ Arm64.rev64 b := by
  simp only [Arm64.rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

private theorem reverse_xor_words (a b c d : Addr) :
    BitVec.append (Arm64.rev64 (a ^^^ c)) (Arm64.rev64 (b ^^^ d)) =
      BitVec.append (Arm64.rev64 a) (Arm64.rev64 b) ^^^ BitVec.append (Arm64.rev64 c) (Arm64.rev64 d) := by
  rw [reverse_xor, reverse_xor]
  exact BitVec.xor_append.symm

private theorem encoded_block_value (value : AES128GHASH.Block) : gcmBlockValue (toBE 16 value.toNat) = value := by
  unfold gcmBlockValue
  rw [ofBE_toBE, Nat.mod_eq_of_lt value.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem expected_tag_value {base : Addr} (call : Invocation base) {s out : CPU}
    (state : HashState call s (authenticationValue call)) (tag : TagRegisters s out) :
    BitVec.append (Arm64.rev64 (out.reg 5#5)) (Arm64.rev64 (out.reg 6#5)) =
      gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes)) := by
  rw [tag.lo, tag.hi, state.stack, reverse_xor_words]
  have words : (fullWords s.mem (workSlot call.cpu 768 16).base).pack =
      BitVec.append (Arm64.rev64 (s.mem.read64 (wrapperStack call.cpu + 768#64)))
        (Arm64.rev64 (s.mem.read64 (wrapperStack call.cpu + 776#64))) := by
    rw [full_words_read64]
    simp [workSlot, BitVec.add_assoc]
  have maskWords : gcmBlockValue (blockAt s.mem (wrapperStack call.cpu + 720#64)) =
      BitVec.append (Arm64.rev64 (s.mem.read64 (wrapperStack call.cpu + 720#64)))
        (Arm64.rev64 (s.mem.read64 (wrapperStack call.cpu + 728#64))) := by
    rw [← full_words_value, full_words_read64]
    simp [BitVec.add_assoc]
  rw [← words, ← maskWords, state.value, state.mask]
  simp only [gcmTag, authenticationValue, encryptedValue, associatedValue, referenceHashKey, referenceMask,
    authLengths, gcmEncryptedPayload_size, encoded_block_value]

set_option maxRecDepth 11000 in
theorem expected_tag_native {base : Addr} (call : Invocation base) {s : CPU} {before : List (List Access)}
    (path : NativePath call call.cpu before s) (pc : s.pc = wrapperPC base 0x198)
    (state : HashState call s (authenticationValue call)) :
    let out := runDecoded expectedTagOps s
    Serial base s (observations expectedTagOps s) out ∧ out.pc = wrapperPC base 0x1b0 ∧
      TagRegisters s out ∧
      BitVec.append (Arm64.rev64 (out.reg 5#5)) (Arm64.rev64 (out.reg 6#5)) =
        gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes)) := by
  have tag := expected_tag_effect s
  refine ⟨wrapper_segment call path expected_tag_code pc (tag_setup_data call path state.stack), ?_, tag,
    expected_tag_value call state tag⟩
  rw [tag.next, pc, wrapper_pc_plus]

end Crypto.AES128GCMAD.RISCV64
