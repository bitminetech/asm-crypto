import Proofs.AES128GCMAD.X86Accepted

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.AES128GCMAE.X86_64 (wrapperStack wrapperOutputCapacity inputBuffer outputBuffer)
open Crypto.AES128CTR.X86_64 (expand_public_trace expandPublicRegisters expand_access_of_regions PublicRegisters
  encrypt4PublicRegisters encrypt4_public_trace encrypt4_access_of_regions ctrXorPublicRegisters ctr_xor_public_trace
  ctr_xor_separation_of_regions caller_return_public)
open Crypto.Reference (aes128Expand)

set_option maxRecDepth 11000 in
theorem FirstMaterialTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (f : FirstMaterialTrace a left) (g : FirstMaterialTrace b right) : left = right := by
  obtain ⟨keyA, encA, _, _, goA, argsA, prepA, blocksA, eqA⟩ := f.phases
  obtain ⟨keyB, encB, _, _, goB, argsB, prepB, blocksB, eqB⟩ := g.phases
  have stack := common_workspace same
  have encodedA := expansion_key_bytes a goA argsA
  have encodedB := expansion_key_bytes b goB argsB
  have accessA := expand_access_of_regions (aesBase base) keyA a.key (expansion_geometry a argsA).2
    argsA.live argsA.pc a.aesSpan (literals_kept a goA) encodedA
  have accessB := expand_access_of_regions (aesBase base) keyB b.key (expansion_geometry b argsB).2
    argsB.live argsB.pc b.aesSpan (literals_kept b goB) encodedB
  have publicArgs : PublicRegisters expandPublicRegisters keyA keyB := by
    refine ⟨argsA.pc.trans argsB.pc.symm, ?_⟩
    intro r hit
    simp only [expandPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · rw [argsA.rsp, argsB.rsp, stack]
    · rw [argsA.key, argsB.key, same.registers .rdi (by simp)]
    · rw [argsA.schedule, argsB.schedule, stack]
  have expanded := expand_public_trace (aesBase base) publicArgs argsA.pc argsA.live argsB.live
    a.key b.key accessA.work accessB.work encodedA encodedB
  have blockPublic : PublicRegisters encrypt4PublicRegisters encA encB := by
    refine ⟨blocksA.pc.trans blocksB.pc.symm, ?_⟩
    intro r hit
    simp only [encrypt4PublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · rw [blocksA.rsp, blocksB.rsp, stack]
    · rw [blocksA.schedule, blocksB.schedule, stack]
    · rw [blocksA.blocks, blocksB.blocks, stack]
  have leafA := encrypt4_access_of_regions (aesBase base) encA blocksA.live blocksA.pc
    (initial_cipher_geometry a blocksA).2 a.aesSpan (literals_kept a prepA)
  have leafB := encrypt4_access_of_regions (aesBase base) encB blocksB.live blocksB.pc
    (initial_cipher_geometry b blocksB).2 b.aesSpan (literals_kept b prepB)
  have encrypted := encrypt4_public_trace (aesBase base) blockPublic blocksA.pc blocksA.live blocksB.live leafA leafB
  rw [eqA, eqB, expanded, encrypted, stack]
  simp only [initialSetupEvents, stack, same.registers .rsi (by simp)]

private theorem payload_addresses {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (ciphertextPayload a).base = (ciphertextPayload b).base ∧ (plaintextPayload a).base = (plaintextPayload b).base := by
  simp only [ciphertextPayload, plaintextPayload, regionSlice, inputBuffer, outputBuffer,
    same.registers .rdx (by simp), same.registers .r8 (by simp), same.inputOffset, and_self]

set_option maxRecDepth 10500 in
theorem DecipherTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (f : DecipherTrace a left) (g : DecipherTrace b right)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨s, _, pathA, placedA, keysA, leftEq⟩ := f.body
  obtain ⟨t, _, pathB, placedB, keysB, rightEq⟩ := g.body
  have work := common_workspace same
  have values : PublicRegisters ctrXorPublicRegisters s t := by
    refine ⟨placedA.pc.trans placedB.pc.symm, ?_⟩
    intro r hit
    simp only [ctrXorPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [placedA.rsp, placedB.rsp, work]
    · rw [placedA.schedule, placedB.schedule, work]
    · rw [placedA.counter, placedB.counter, work]
    · rw [placedA.input, placedB.input, (payload_addresses same).1]
    · rw [placedA.output, placedB.output, (payload_addresses same).2]
    · apply BitVec.eq_of_toNat_eq
      rw [placedA.count, placedB.count, same.inputCount]
    · rw [placedA.mode, placedB.mode]
  have readA := ctr_xor_separation_of_regions (aesBase base) s .low32 (aes128Expand a.key) placedA.live placedA.pc
    (decipher_regions a placedA roomA).2 placedA.mode a.aesSpan (literals_kept a pathA) keysA
  have readB := ctr_xor_separation_of_regions (aesBase base) t .low32 (aes128Expand b.key) placedB.live placedB.pc
    (decipher_regions b placedB roomB).2 placedB.mode b.aesSpan (literals_kept b pathB) keysB
  have observed := ctr_xor_public_trace (aesBase base) .low32 values placedA.pc placedA.live placedB.live placedA.mode
    (aes128Expand a.key) (aes128Expand b.key) readA readB
  rw [leftEq, rightEq, observed, work]

theorem AcceptedTailTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (f : AcceptedTailTrace a left) (g : AcceptedTailTrace b right)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨_, s, textA, pcA, liveA, stackA, leftEq⟩ := f.sections
  obtain ⟨_, t, textB, pcB, liveB, stackB, rightEq⟩ := g.sections
  have stack := stackA.trans ((common_workspace same).trans stackB.symm)
  have back := caller_return_public 824#64 7 (pcA.trans pcB.symm) stack liveA liveB
  rw [leftEq, rightEq, textA.same_observations same textB roomA roomB, back, same.registers .r8 (by simp)]

end Crypto.AES128GCMAD.X86_64
