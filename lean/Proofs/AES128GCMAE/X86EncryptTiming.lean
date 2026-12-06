import Proofs.AES128GCMAE.X86EncryptPrefix
import Proofs.AES128GCMAE.X86HashTiming

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.AES128CTR.X86_64 (encrypt4PublicRegisters encrypt4_public_trace encrypt4_access_of_regions PublicRegisters
  ctrXorPublicRegisters ctr_xor_public_trace ctr_xor_separation_of_regions)
open Crypto.Reference (aes128Expand gcmRequired)

theorem SamePublic.payload_pointers {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (inputPayload a).base = (inputPayload b).base ∧ (ciphertextPayload a).base = (ciphertextPayload b).base := by
  simp only [inputPayload, ciphertextPayload, Crypto.HMACSHA256.regionSlice, inputBuffer, outputBuffer,
    same.registers .rdx (by simp), same.registers .r8 (by simp), same.inputOffset, and_self]

set_option maxRecDepth 11000 in
theorem EncryptPrefixTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (traceA : EncryptPrefixTrace a left) (traceB : EncryptPrefixTrace b right)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨_, firstA, ctrA, frontA, ctrPathA, initA, argsA, pathA, placedA, keysA, eqA⟩ := traceA.phases
  obtain ⟨_, firstB, ctrB, frontB, ctrPathB, initB, argsB, pathB, placedB, keysB, eqB⟩ := traceB.phases
  have work := common_workspace same
  have cipherPublic : PublicRegisters encrypt4PublicRegisters firstA firstB := by
    refine ⟨argsA.pc.trans argsB.pc.symm, ?_⟩
    intro r member
    simp only [encrypt4PublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [argsA.rsp, argsB.rsp, work]
    · rw [argsA.schedule, argsB.schedule, work]
    · rw [argsA.blocks, argsB.blocks, work]
  have geomA := (initial_cipher_geometry a argsA).2
  have geomB := (initial_cipher_geometry b argsB).2
  have leafA := encrypt4_access_of_regions (aesBase base) firstA argsA.live argsA.pc geomA a.aesSpan (literals_kept a initA)
  have leafB := encrypt4_access_of_regions (aesBase base) firstB argsB.live argsB.pc geomB b.aesSpan (literals_kept b initB)
  have blockTrace := encrypt4_public_trace (aesBase base) cipherPublic argsA.pc argsA.live argsB.live leafA leafB
  have ctrPublic : PublicRegisters ctrXorPublicRegisters ctrA ctrB := by
    refine ⟨placedA.pc.trans placedB.pc.symm, ?_⟩
    intro r member
    simp only [ctrXorPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [placedA.rsp, placedB.rsp, work]
    · rw [placedA.schedule, placedB.schedule, work]
    · rw [placedA.counter, placedB.counter, work]
    · rw [placedA.input, placedB.input, same.payload_pointers.1]
    · rw [placedA.output, placedB.output, same.payload_pointers.2]
    · apply BitVec.eq_of_toNat_eq
      rw [placedA.count, placedB.count, same.inputCount]
    · rw [placedA.mode, placedB.mode]
  have accessA := ctr_xor_separation_of_regions (aesBase base) ctrA .low32 (aes128Expand a.key) placedA.live placedA.pc
    (ciphertext_regions a placedA roomA).2 placedA.mode a.aesSpan (literals_kept a pathA) keysA
  have accessB := ctr_xor_separation_of_regions (aesBase base) ctrB .low32 (aes128Expand b.key) placedB.live placedB.pc
    (ciphertext_regions b placedB roomB).2 placedB.mode b.aesSpan (literals_kept b pathB) keysB
  have cipherTrace := ctr_xor_public_trace (aesBase base) .low32 ctrPublic placedA.pc placedA.live placedB.live placedA.mode
    (aes128Expand a.key) (aes128Expand b.key) accessA accessB
  rw [eqA, eqB, blockTrace, cipherTrace]
  simp only [initialSetupEvents, work, same.registers .rsi (by simp), same.registers .rdx (by simp)]

end Crypto.AES128GCMAE.X86_64
