import Proofs.AES128GCMAE.RISCVPublicEncrypt
import Proofs.AES128GCMAE.RISCVAcceptedReturn

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations public_fragment)
open Crypto.Reference (gcmRequired)

private theorem associated_flow {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (aad : s.reg 20#5 = t.reg 20#5) : PublicFlow [0#5, 2#5, 20#5] s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact public_zero _ _
  · exact sp
  · exact aad

private theorem auth_setup_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (length : s.reg 22#5 = t.reg 22#5) (source : s.reg 23#5 = t.reg 23#5) :
    observations authenticationArgs s = observations authenticationArgs t := by
  have flow : PublicFlow [0#5, 2#5, 22#5, 23#5] s t := by
    refine ⟨pc, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact sp
    · exact length
    · exact source
  exact (public_fragment (ops := authenticationArgs) (selected := []) (by decide +kernel) flow).1

set_option maxRecDepth 11000 in
theorem accepted_body_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {eventsA eventsB : List (List Access)}
    (left : BodyTrace a s eventsA) (right : BodyTrace b t eventsB)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : eventsA = eventsB := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, expA, encA, ctA, pcAA, pcCA, aadA, cipherA,
    authA, textA, sizesA, eventsLeft⟩ := left.stages
  obtain ⟨_, _, _, _, _, _, _, _, _, _, expB, encB, ctB, pcAB, pcCB, aadB, cipherB,
    authB, textB, sizesB, eventsRight⟩ := right.stages
  obtain ⟨_, _, _, expandedA, _, _, _⟩ := expA.entry
  obtain ⟨_, _, _, expandedB, _, _, _⟩ := expB.entry
  have aadFlow := associated_flow (ctA.returns.trans ctB.returns.symm)
    (ctA.stack.trans (same.workspace.trans ctB.stack.symm)) (work_public same ctA.work ctB.work).associated
  have aadSetup := (public_fragment (ops := associatedArgs) (selected := []) (by decide +kernel) aadFlow).1
  have aadTrace := hash_phase_public same authA authB same.associated_address same.aadCount aadSetup
  have textSetup := auth_setup_public (pcAA.trans pcAB.symm)
    (aadA.stack.trans (same.workspace.trans aadB.stack.symm)) (work_public same aadA.work aadB.work).count
    (aadA.payload.trans (same.ciphertext_address.trans aadB.payload.symm))
  have textTrace := hash_phase_public same textA textB same.ciphertext_address same.inputCount textSetup
  have sizeSetup := public_lengths_setup (associated_flow (pcCA.trans pcCB.symm)
    (cipherA.stack.trans (same.workspace.trans cipherB.stack.symm)) (work_public same cipherA.work cipherB.work).associated)
  have sizePointer : (workSlot a.cpu 784 16).base = (workSlot b.cpu 784 16).base :=
    congrArg (· + 784#64) same.workspace
  have sizeTrace := hash_phase_public same sizesA sizesB sizePointer rfl sizeSetup
  rw [eventsLeft, eventsRight, expansion_public same expA expB roomA roomB,
    encrypt_prefix_public same expandedA expandedB encA encB roomA roomB, aadTrace, textTrace, sizeTrace]

set_option maxRecDepth 11000 in
theorem writeback_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} (left : AcceptedBody a s) (right : AcceptedBody b t) : writebackEvents s = writebackEvents t := by
  have work := work_public same left.state.work right.state.work
  have flow : PublicFlow [0#5, 2#5, 21#5, 22#5, 23#5] s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact public_zero _ _
    · exact left.state.stack.trans (same.workspace.trans right.state.stack.symm)
    · exact work.output
    · exact work.count
    · exact left.state.payload.trans (same.ciphertext_address.trans right.state.payload.symm)
  have tag := public_fragment (ops := tagOperands) (selected := [0#5, 7#5, 21#5, 22#5]) (by decide +kernel) flow
  have lo := public_fragment (ops := storeLeWord 5 0) (selected := [0#5, 7#5, 21#5, 22#5]) (by decide +kernel) tag.2
  have hi := public_fragment (ops := storeLeWord 6 8) (selected := [0#5, 21#5, 22#5]) (by decide +kernel) lo.2
  have header := public_fragment (ops := writeHeader) (selected := []) (by decide +kernel) hi.2
  simp only [writebackEvents, tagPrepared, tagFirst, tagBoth]
  rw [tag.1, lo.1, hi.1, header.1]

structure AcceptedTrace {base : Addr} (call : Invocation base) (events : List (List Access)) : Prop where
  stages : ∃ s prior, BodyTrace call s prior ∧ AcceptedBody call s ∧ WritebackResult call s (outputReady s) ∧
    events = (prior ++ writebackEvents s) ++ observations returnCode (outputReady s)

theorem accepted_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {eventsA eventsB : List (List Access)} (left : AcceptedTrace a eventsA) (right : AcceptedTrace b eventsB)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : eventsA = eventsB := by
  obtain ⟨_, _, bodyA, readyA, wroteA, eventsLeft⟩ := left.stages
  obtain ⟨_, _, bodyB, readyB, wroteB, eventsRight⟩ := right.stages
  rw [eventsLeft, eventsRight, accepted_body_public same bodyA bodyB roomA roomB, writeback_public same readyA readyB,
    return_public (wroteA.pc.trans wroteB.pc.symm) (wroteA.stack.trans (same.workspace.trans wroteB.stack.symm))]

end Crypto.AES128GCMAE.RISCV64
