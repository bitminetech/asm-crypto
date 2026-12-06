import Proofs.AES128GCMAD.RISCVPublicCipher

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_append public_fragment)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)

theorem first_material_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {sa sb ea eb : CPU} {eventsA eventsB : List (List Access)}
    (left : FirstMaterialTrace a sa eventsA) (right : FirstMaterialTrace b sb eventsB)
    (expA : ExpansionResult a ea sa) (expB : ExpansionResult b eb sb) : eventsA = eventsB := by
  obtain ⟨entryA, _, pathA, childA, _, traceA⟩ := left.phases
  obtain ⟨entryB, _, pathB, childB, _, traceB⟩ := right.phases
  rw [traceA, traceB, initial_public same expA expB, initial_child_public same pathA pathB childA childB]

private theorem cursor_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) {s t : CPU}
    (left : FirstMaterial a s) (right : FirstMaterial b t) : observations cursorArgs s = observations cursorArgs t := by
  have registers := work_public same left.work right.work
  have flow : PublicFlow [19#5] s t :=
    ⟨left.pc.trans right.pc.symm, fun r hit => by
      have h : r = 19#5 := by simpa only [List.mem_singleton] using hit
      subst r
      exact registers.sealed⟩
  exact (public_fragment (ops := cursorArgs) (selected := []) (by decide +kernel) flow).1

private theorem associated_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) {s t : CPU}
    (posA : s.pc = wrapperPC base 0xd8) (posB : t.pc = wrapperPC base 0xd8)
    (left : HashState a s 0#128) (right : HashState b t 0#128) :
    observations associatedArgs s = observations associatedArgs t := by
  have registers := work_public same left.work right.work
  have flow : PublicFlow [0#5, 2#5, 20#5] s t := by
    refine ⟨posA.trans posB.symm, ?_⟩
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.stack.trans (same.workspace.trans right.stack.symm)
    · exact registers.associated
  exact (public_fragment (ops := associatedArgs) (selected := []) (by decide +kernel) flow).1

private theorem encrypted_public {s t : CPU} (pc : s.pc = t.pc) :
    observations authenticationArgs s = observations authenticationArgs t := by
  have flow : PublicFlow [] s t := ⟨pc, by simp⟩
  exact (public_fragment (ops := authenticationArgs) (selected := []) (by decide +kernel) flow).1

theorem authentication_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {ea eb : List (List Access)} (left : AuthenticationTrace a s ea) (right : AuthenticationTrace b t eb)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : ea = eb := by
  obtain ⟨expandedA, materialA, cursorA, aHashA, cipherA, frontA, firstA, aadA, cA, lA, expandA, matA, initialA, _, _,
    cursorPcA, cursorInfoA, aadPcA, cipherPcA, _, cipherStateA, aadPhaseA, cipherPhaseA, lengthPhaseA, shapeA⟩ := left.stages
  obtain ⟨expandedB, materialB, cursorB, aHashB, cipherB, frontB, firstB, aadB, cB, lB, expandB, matB, initialB, _, _,
    cursorPcB, cursorInfoB, aadPcB, cipherPcB, _, cipherStateB, aadPhaseB, cipherPhaseB, lengthPhaseB, shapeB⟩ := right.stages
  have setupA := expansion_public same expandA expandB tagA tagB roomA roomB
  obtain ⟨eA, _, _, evA, _, _, _⟩ := expandA.entry
  obtain ⟨eB, _, _, evB, _, _, _⟩ := expandB.entry
  have first := first_material_public same initialA initialB evA evB
  have cursor := cursor_public same matA matB
  have aad := hash_phase_public same aadPhaseA aadPhaseB same.associated_address same.aadCount
    (associated_public same cursorPcA cursorPcB cursorInfoA cursorInfoB)
  have inputCount : (ciphertextPayload a).bytes = (ciphertextPayload b).bytes := congrArg (· - 16) same.inputCount
  have encrypted := hash_phase_public same cipherPhaseA cipherPhaseB same.ciphertext_address inputCount
    (encrypted_public (aadPcA.trans aadPcB.symm))
  have work := work_public same cipherStateA.work cipherStateB.work
  have lengthFlow : PublicFlow [0#5, 2#5, 20#5] cipherA cipherB := by
    refine ⟨cipherPcA.trans cipherPcB.symm, ?_⟩
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl
    · exact public_zero _ _
    · exact cipherStateA.stack.trans (same.workspace.trans cipherStateB.stack.symm)
    · exact work.associated
  have lengthBase : (workSlot a.cpu 784 16).base = (workSlot b.cpu 784 16).base :=
    congrArg (· + 784#64) same.workspace
  have lengths := hash_phase_public same lengthPhaseA lengthPhaseB lengthBase rfl (public_lengths_setup lengthFlow)
  rw [shapeA, shapeB, setupA, first, cursor, aad, encrypted, lengths]

private theorem expected_tag_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) {s t : CPU}
    (left : Authenticated a s) (right : Authenticated b t) :
    observations expectedTagOps s = observations expectedTagOps t := by
  exact (public_fragment (ops := expectedTagOps) (known := [2#5]) (selected := []) (by decide +kernel)
    ⟨left.pc.trans right.pc.symm, fun r h => by
      have member : r = 2#5 := by simpa only [List.mem_singleton] using h
      subst r
      exact left.state.stack.trans (same.workspace.trans right.state.stack.symm)⟩).1

private theorem tag_check_public {s t : CPU} (same : PublicFlow [0#5, 22#5, 23#5] s t) :
    observations tagCompareCode s = observations tagCompareCode t := by
  have compare := public_fragment (ops := tagDifference) (selected := []) (by decide +kernel) same
  have final (u : CPU) : observations [tagBranch] u = [[Access.fetch u.pc 4]] := rfl
  rw [tagCompareCode, observations_append, observations_append, compare.1, final, final, compare.2.pc]

set_option maxRecDepth 11000 in
theorem checked_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {ea eb : List (List Access)} (left : CheckedTrace a s ea) (right : CheckedTrace b t eb)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat) : ea = eb := by
  obtain ⟨hashA, prepA, authA, materialA, stagesA, rfl, _, traceA⟩ := left.parts
  obtain ⟨hashB, prepB, authB, materialB, stagesB, rfl, _, traceB⟩ := right.parts
  have registerA := expected_tag_effect hashA
  have registerB := expected_tag_effect hashB
  have together := work_public same materialA.state.work materialB.state.work
  have keep (r : Reg) (away5 : r ≠ 5#5) (away6 : r ≠ 6#5) (away7 : r ≠ 7#5) (away28 : r ≠ 28#5)
      (value : hashA.reg r = hashB.reg r) :
      (runDecoded expectedTagOps hashA).reg r = (runDecoded expectedTagOps hashB).reg r :=
    (registerA.keeps r away5 away6 away7 away28).trans (value.trans (registerB.keeps r away5 away6 away7 away28).symm)
  have flow : PublicFlow [0#5, 22#5, 23#5] (runDecoded expectedTagOps hashA) (runDecoded expectedTagOps hashB) := by
    refine ⟨registerA.next.trans ((congrArg (· + 24#64) (materialA.pc.trans materialB.pc.symm)).trans registerB.next.symm), ?_⟩
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl
    · exact public_zero _ _
    · exact keep _ (by decide) (by decide) (by decide) (by decide) together.count
    · exact keep _ (by decide) (by decide) (by decide) (by decide)
        (materialA.state.payload.trans (same.ciphertext_address.trans materialB.state.payload.symm))
  rw [traceA, traceB, authentication_public same stagesA stagesB tagA tagB roomA roomB,
    expected_tag_public same materialA materialB, tag_check_public flow]

end Crypto.AES128GCMAD.RISCV64
