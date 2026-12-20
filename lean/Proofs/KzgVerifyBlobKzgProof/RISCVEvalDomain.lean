import Proofs.KzgVerifyBlobKzgProof.RISCVEvalRoots
import Proofs.KzgDomain.Qualified.RISCVPair

set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches entered_frame_observations frame frame_effect)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc)

open private first_observations second_observations from Proofs.KzgDomain.Qualified.RISCVPair
open private total_bound observations_length epilogue_count from Proofs.KzgDomain.Qualified.RISCVCorrectness

theorem paired_bounded {base : Addr} {a b : Call base} (leftEnv : Environment base a.cpu)
    (rightEnv : Environment base b.cpu) (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right ∧ trace.length ≤ stepBound := by
  obtain ⟨beforeA, mA, startA, firstA⟩ := a.ready.first_call leftEnv
  obtain ⟨beforeB, mB, startB, firstB⟩ := b.ready.first_call rightEnv
  have eq := firstA.nativeTrace.trans
    ((first_observations (a.ready.pc.trans b.ready.pc.symm) shared.stack).trans firstB.nativeTrace.symm)
  subst beforeB
  have rootStack : (rootView base a.cpu).reg 2#5 = (rootView base b.cpu).reg 2#5 := by
    change (rootEntry base a.cpu).reg 2#5 = (rootEntry base b.cpu).reg 2#5
    rw [root_entry_stack, root_entry_stack, shared.stack]
  have rootDest : (rootView base a.cpu).reg 11#5 = (rootView base b.cpu).reg 11#5 := by
    change (rootEntry base a.cpu).reg 11#5 = (rootEntry base b.cpu).reg 11#5
    rw [root_entry_destination, root_entry_destination, shared.destination]
  have rootInput : (rootView base a.cpu).reg 10#5 = (rootView base b.cpu).reg 10#5 := by
    change (rootEntry base a.cpu).reg 10#5 = (rootEntry base b.cpu).reg 10#5
    rw [root_entry_order, root_entry_order]
  obtain ⟨_, _, roots, bound, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.blob_roots a.ready.native_roots.borrowed b.ready.native_roots.borrowed rootStack rootInput rootDest
  obtain ⟨mRootA, midA, rootA⟩ := firstA.schedule_roots resultA pathA
  obtain ⟨mRootB, midB, rootB⟩ := firstB.schedule_roots resultB pathB
  obtain ⟨prepA, mCallA, entryA, secondA⟩ := firstA.second_call rootA
  obtain ⟨prepB, mCallB, entryB, secondB⟩ := firstB.second_call rootB
  have eq := secondA.nativeTrace.trans
    ((second_observations (rootA.middle_arguments.1.trans rootB.middle_arguments.1.symm)).trans secondB.nativeTrace.symm)
  subst prepB
  obtain ⟨revA, mBitA, swappedA, bitA⟩ := secondA.run_reversal firstA rootA
  obtain ⟨revB, mBitB, swappedB, bitB⟩ := secondB.run_reversal firstB rootB
  have sameBit : Crypto.Poly1305.RISCV64.PublicFlow Crypto.KzgBitReversal.RISCV64.entryPublic
      (Crypto.KzgBitReversal.RISCV64.entered entryA) (Crypto.KzgBitReversal.RISCV64.entered entryB) := by
    let left := secondA.native_reversal firstA rootA
    let right := secondB.native_reversal firstB rootB
    obtain ⟨_, pcA, regA, nA, dA⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryA
    obtain ⟨_, pcB, regB, nB, dB⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryB
    refine ⟨?_, ?_⟩
    · rw [pcA, pcB, show entryA.pc = reversalBase base from left.pc, show entryB.pc = reversalBase base from right.pc]
    intro r member
    simp only [Crypto.KzgBitReversal.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact (secondA.register_eq _).trans ((reversal_entry_edge rootA.middle_arguments.1).2.1.trans
        ((reversal_entry_edge rootB.middle_arguments.1).2.1.symm.trans (secondB.register_eq _).symm))
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact (secondA.reverse_dest rootA).trans (shared.destination.trans (secondB.reverse_dest rootB).symm)
    · rw [nA, nB]
      exact left.lengthArg.trans right.lengthArg.symm
    · rw [dA, dB]
      exact left.sizeArg.trans right.sizeArg.symm
  have sameReverse : revA = revB := by
    open Crypto.KzgBitReversal.RISCV64 Crypto.Poly1305.RISCV64 in
    rw [bitA.nativeTrace, bitB.nativeTrace, callCode, Crypto.Poly1305.RISCV64.observations_append, Crypto.Poly1305.RISCV64.observations_append, enter_trace, enter_trace]
    rw [show entryA.pc = reversalBase base from (secondA.native_reversal firstA rootA).pc,
      show entryB.pc = reversalBase base from (secondB.native_reversal firstB rootB).pc,
      secondA.order_ptr rootA, secondB.order_ptr rootB,
      secondA.stride_ptr rootA, secondB.stride_ptr rootB]
    exact congrArg (_ ++ ·) (invocation_trace 12 32 sameBit)
  subst revB
  obtain ⟨finishA, mFinishA, outA, lastA⟩ := bitA.run_finish firstA rootA secondA
  obtain ⟨finishB, mFinishB, outB, lastB⟩ := bitB.run_finish firstB rootB secondB
  have finishEq := lastA.tracePublic.trans ((congrArg (fun sp => Crypto.HMACSHA256.RISCV64.epilogueEvents .key
    (base + 66#64) (sp - 112#64)) shared.stack).trans lastB.tracePublic.symm)
  subst finishB
  refine ⟨_, outA, outB, .phases firstA rootA secondA bitA lastA, .phases firstB rootB secondB bitB lastB, ?_⟩
  have firstSteps := (congrArg List.length firstA.nativeTrace).trans (observations_length _ _)
  have prepSteps := (congrArg List.length secondA.nativeTrace).trans (observations_length _ _)
  have finalSteps := (congrArg List.length lastA.tracePublic).trans (epilogue_count _ _)
  exact total_bound firstSteps bound prepSteps bitA.bound finalSteps

#print axioms paired_bounded

end Crypto.Kzg.Domain.Qualified.RISCV64
