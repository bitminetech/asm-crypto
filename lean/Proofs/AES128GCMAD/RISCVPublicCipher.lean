import Proofs.AES128GCMAD.RISCVPublicGuard
import Proofs.AES128GCMAD.RISCVCompletion
import Proofs.AES128CTR.RISCV64ExpandReplay

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations public_fragment expandCallPublicRegisters expand_public_trace
  expand_access_of_regions encryptPublicRegisters encrypt4_access_of_regions encrypt4_public_trace
  ctrXorPublicRegisters ctr_xor_separation_of_regions ctr_xor_public_trace)
open Crypto.Reference (aes128Expand)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)

private theorem expansion_args_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) :
    expansionFront a.cpu = expansionFront b.cpu := by
  have flow : PublicFlow [] (afterGuards a.cpu) (afterGuards b.cpu) :=
    ⟨(ready_for_auth a tagA roomA).2.pc.trans (ready_for_auth b tagB roomB).2.pc.symm, by simp⟩
  have args := (public_fragment (ops := expansionArgs) (selected := []) (by decide +kernel) flow).1
  simp only [expansionFront, guard_events_public a b same tagA tagB, args]

set_option maxRecDepth 11000 in
theorem expansion_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {eventsA eventsB} (left : ExpansionTrace a s eventsA) (right : ExpansionTrace b t eventsB)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : eventsA = eventsB := by
  obtain ⟨entryA, pathA, readyA, _, _, traceA, _⟩ := left.entry
  obtain ⟨entryB, pathB, readyB, _, _, traceB, _⟩ := right.entry
  have flow : PublicFlow expandCallPublicRegisters entryA entryB := by
    refine ⟨readyA.pc.trans readyB.pc.symm, ?_⟩
    intro r member
    simp only [expandCallPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact readyA.stack.trans (same.workspace.trans readyB.stack.symm)
    · exact readyA.key.trans ((same.registers 10#5 (by decide)).trans readyB.key.symm)
    · exact readyA.schedule.trans (same.workspace.trans readyB.schedule.symm)
  obtain ⟨rA, apartA⟩ := expansion_geometry a pathA readyA
  obtain ⟨rB, apartB⟩ := expansion_geometry b pathB readyB
  have bytesA := expansion_key a pathA readyA
  have bytesB := expansion_key b pathB readyB
  have accessA := expand_access_of_regions (aesBase base) entryA a.key readyA.pc (aes_aligned a)
    rA.layout apartA (Serial.keeps_constants a pathA).literalBytes bytesA
  have accessB := expand_access_of_regions (aesBase base) entryB b.key readyB.pc (aes_aligned b)
    rB.layout apartB (Serial.keeps_constants b pathB).literalBytes bytesB
  rw [traceA, traceB, expansion_args_public same tagA tagB roomA roomB,
    expand_public_trace (aesBase base) flow readyA.pc (aes_aligned a) a.key b.key accessA.body accessB.body bytesA bytesB]

theorem initial_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {entryA entryB s t : CPU} (left : ExpansionResult a entryA s) (right : ExpansionResult b entryB t) :
    observations initialArgs s = observations initialArgs t := by
  have work := work_public same left.work right.work
  have flow : PublicFlow [0#5, 2#5, 18#5] s t := by
    refine ⟨left.returns.trans right.returns.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.stack.trans (same.workspace.trans right.stack.symm)
    · exact work.nonce
  exact (public_fragment (ops := initialArgs) (selected := []) (by decide +kernel) flow).1

theorem initial_child_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {priorA priorB}
    (pathA : NativePath a a.cpu priorA s) (pathB : NativePath b b.cpu priorB t)
    (left : PlacedInitialCipher a s) (right : PlacedInitialCipher b t) :
    Crypto.AES128CTR.RISCV64.encryptEvents s = Crypto.AES128CTR.RISCV64.encryptEvents t := by
  have flow : PublicFlow encryptPublicRegisters s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [encryptPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.stack.trans (same.workspace.trans right.stack.symm)
    · exact left.keys.trans (same.workspace.trans right.keys.symm)
    · exact left.blocks.trans ((congrArg (· + 704#64) same.workspace).trans right.blocks.symm)
  have aAccess := encrypt4_access_of_regions (aesBase base) s left.pc (aes_aligned a) (initial_cipher_geometry a pathA left).2
  have bAccess := encrypt4_access_of_regions (aesBase base) t right.pc (aes_aligned b) (initial_cipher_geometry b pathB right).2
  exact encrypt4_public_trace (aesBase base) flow left.pc (aes_aligned a) aAccess bAccess

theorem SamePublic.plaintext_address {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    (plaintextPayload a).base = (plaintextPayload b).base := by
  simp only [plaintextPayload, outputBuffer, Crypto.HMACSHA256.regionSlice, same.registers 14#5 (by decide)]

theorem decipher_child_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {priorA priorB}
    (pathA : NativePath a a.cpu priorA s) (pathB : NativePath b b.cpu priorB t)
    (left : PlacedDecipher a s) (right : PlacedDecipher b t)
    (keysA : Crypto.AES128CTR.RISCV64.CtrXorSchedule s (aes128Expand a.key))
    (keysB : Crypto.AES128CTR.RISCV64.CtrXorSchedule t (aes128Expand b.key))
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) :
    Crypto.AES128CTR.RISCV64.ctrXorEvents s = Crypto.AES128CTR.RISCV64.ctrXorEvents t := by
  have flow : PublicFlow ctrXorPublicRegisters s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [ctrXorPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.stack.trans (same.workspace.trans right.stack.symm)
    · exact left.keys.trans (same.workspace.trans right.keys.symm)
    · exact left.counter.trans ((congrArg (· + 800#64) same.workspace).trans right.counter.symm)
    · exact left.source.trans (same.ciphertext_address.trans right.source.symm)
    · exact left.target.trans (same.plaintext_address.trans right.target.symm)
    · exact BitVec.eq_of_toNat_eq (left.count.trans ((congrArg (· - 16) same.inputCount).trans right.count.symm))
    · exact left.mode.trans right.mode.symm
  obtain ⟨aR, aApart⟩ := decipher_geometry a pathA left roomA
  obtain ⟨bR, bApart⟩ := decipher_geometry b pathB right roomB
  have accessA := ctr_xor_separation_of_regions (aesBase base) s (aes128Expand a.key) left.pc (aes_aligned a) aR.layout aApart keysA
  have accessB := ctr_xor_separation_of_regions (aesBase base) t (aes128Expand b.key) right.pc (aes_aligned b) bR.layout bApart keysB
  exact ctr_xor_public_trace (aesBase base) flow left.pc (aes_aligned a) _ _ accessA accessB

end Crypto.AES128GCMAD.RISCV64
