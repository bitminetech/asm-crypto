import Proofs.AES128GCMAE.RISCVPublic
import Proofs.AES128CTR.RISCV64ExpandReplay

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations public_fragment expandCallPublicRegisters expand_public_trace
  expand_access_of_regions encryptPublicRegisters encrypt4_access_of_regions encrypt4_public_trace
  ctrXorPublicRegisters ctr_xor_separation_of_regions ctr_xor_public_trace)
open Crypto.Reference (aes128Expand gcmRequired)

private theorem expansion_args_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) :
    expansionFront a.cpu = expansionFront b.cpu := by
  have flow : PublicFlow [] (wrapperGuard a.cpu) (wrapperGuard b.cpu) :=
    ⟨(expansion_arguments a roomA).1.trans (expansion_arguments b roomB).1.symm, by simp⟩
  have args := (public_fragment (ops := expansionArgs) (selected := []) (by decide +kernel) flow).1
  simp only [expansionFront, guard_public a b same, args]

set_option maxRecDepth 11000 in
theorem expansion_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {eventsA eventsB} (left : ExpansionTrace a s eventsA) (right : ExpansionTrace b t eventsB)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : eventsA = eventsB := by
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
  rw [traceA, traceB, expansion_args_public same roomA roomB,
    expand_public_trace (aesBase base) flow readyA.pc (aes_aligned a) a.key b.key accessA.body accessB.body bytesA bytesB]

private theorem initial_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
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
    · exact work.iv
  exact (public_fragment (ops := initialArgs) (selected := []) (by decide +kernel) flow).1

private theorem initial_child_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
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

private theorem ciphertext_args_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {firstA firstB s t : CPU} (left : InitialCipherResult a firstA s) (right : InitialCipherResult b firstB t) :
    observations ciphertextArgs s = observations ciphertextArgs t := by
  have work := work_public same left.work right.work
  have flow : PublicFlow [0#5, 2#5, 19#5, 21#5, 22#5] s t := by
    refine ⟨left.returns.trans right.returns.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.stack.trans (same.workspace.trans right.stack.symm)
    · exact work.input
    · exact work.output
    · exact work.count
  exact (public_fragment (ops := ciphertextArgs) (selected := []) (by decide +kernel) flow).1

private theorem ciphertext_child_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {priorA priorB}
    (pathA : NativePath a a.cpu priorA s) (pathB : NativePath b b.cpu priorB t)
    (left : PlacedCiphertext a s) (right : PlacedCiphertext b t)
    (keysA : Crypto.AES128CTR.RISCV64.CtrXorSchedule s (aes128Expand a.key))
    (keysB : Crypto.AES128CTR.RISCV64.CtrXorSchedule t (aes128Expand b.key))
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) :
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
    · exact left.source.trans (same.input_address.trans right.source.symm)
    · exact left.target.trans (same.ciphertext_address.trans right.target.symm)
    · exact BitVec.eq_of_toNat_eq (left.count.trans (same.inputCount.trans right.count.symm))
    · exact left.mode.trans right.mode.symm
  obtain ⟨aR, aApart⟩ := ciphertext_geometry a pathA left roomA
  obtain ⟨bR, bApart⟩ := ciphertext_geometry b pathB right roomB
  have accessA := ctr_xor_separation_of_regions (aesBase base) s (aes128Expand a.key) left.pc (aes_aligned a) aR.layout aApart keysA
  have accessB := ctr_xor_separation_of_regions (aesBase base) t (aes128Expand b.key) right.pc (aes_aligned b) bR.layout bApart keysB
  exact ctr_xor_public_trace (aesBase base) flow left.pc (aes_aligned a) _ _ accessA accessB

set_option maxRecDepth 11000 in
theorem encrypt_prefix_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {keyA keyB expandedA expandedB : CPU} {eventsA eventsB : List (List Crypto.RISCV64.Access)}
    (expandedLeft : ExpansionResult a keyA expandedA) (expandedRight : ExpansionResult b keyB expandedB)
    (left : EncryptPrefixTrace a expandedA eventsA) (right : EncryptPrefixTrace b expandedB eventsB)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) :
    eventsA = eventsB := by
  obtain ⟨firstA, afterA, ctrA, _, _, pathF, readyF, result, pathC, readyC, keysC, _, _, _, eventA⟩ := left.phases
  obtain ⟨firstB, afterB, ctrB, _, _, pathF', readyF', result', pathC', readyC', keysC', _, _, _, eventB⟩ := right.phases
  rw [eventA, eventB, initial_public same expandedLeft expandedRight,
    initial_child_public same pathF pathF' readyF readyF', ciphertext_args_public same result result',
    ciphertext_child_public same pathC pathC' readyC readyC' keysC keysC' roomA roomB]

end Crypto.AES128GCMAE.RISCV64
