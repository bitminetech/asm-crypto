import Proofs.KzgDomain.RISCVCorrectness
import Proofs.KzgDomain.RISCVRootPublic
import Proofs.X25519Invert.RISCV64PublicBoundary

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches entered_frame_observations frame frame_effect)
open Crypto.X25519.Invert.RISCV64 (observations observations_append execute)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc)

private theorem first_observations {a b : CPU} (pc : a.pc = b.pc) (stack : a.reg 2#5 = b.reg 2#5) :
    observations rootFragment a = observations rootFragment b := by
  let tail := ([Crypto.Kzg.RootsOfUnity.RISCV64.move 9 10, sizeArg, rootsCall]).filterMap projectWrapper
  have tailOnly (u : CPU) : observations tail u =
      [[Access.fetch u.pc 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4]] := rfl
  have framePC (u : CPU) : (framed 0 u).pc = u.pc + 28#64 := by
    rw [(entered_frame_matches u).1, enteredFrame_pc]
  change observations (Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ tail) a = observations (Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ tail) b
  rw [observations_append, observations_append, (entered_frame_observations a).1, (entered_frame_observations b).1]
  change _ ++ observations tail (Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.frame 0) a) =
    _ ++ observations tail (Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.frame 0) b)
  rw [frame_effect, frame_effect, tailOnly, tailOnly, framePC, framePC, pc, stack]

private theorem second_observations {a b : CPU} (pc : a.pc = b.pc) :
    observations reversalFragment a = observations reversalFragment b := by
  change [[Access.fetch a.pc 2], [Access.fetch (a.pc + 2#64) 2],
    [Access.fetch (a.pc + 2#64 + 2#64) 4], [Access.fetch (a.pc + 2#64 + 2#64 + 4#64) 4]] =
      [[Access.fetch b.pc 2], [Access.fetch (b.pc + 2#64) 2],
    [Access.fetch (b.pc + 2#64 + 2#64) 4], [Access.fetch (b.pc + 2#64 + 2#64 + 4#64) 4]]
  rw [pc]

attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.invocationCode

set_option maxHeartbeats 4000000 in
theorem paired_scheduled {base : Addr} {a b : Call base} (leftEnv : Environment base a.cpu)
    (rightEnv : Environment base b.cpu) (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right := by
  obtain ⟨beforeA, mA, startA, firstA⟩ := a.ready.first_call leftEnv
  obtain ⟨beforeB, mB, startB, firstB⟩ := b.ready.first_call rightEnv
  have eq := firstA.nativeTrace.trans
    ((first_observations (a.ready.pc.trans b.ready.pc.symm) shared.stack).trans firstB.nativeTrace.symm)
  subst beforeB
  have rootStack : (rootView base a.cpu).reg 2#5 = (rootView base b.cpu).reg 2#5 := by
    change (rootEntry a.cpu).reg 2#5 = (rootEntry b.cpu).reg 2#5
    rw [root_entry_stack, root_entry_stack, shared.stack]
  have rootDest : (rootView base a.cpu).reg 10#5 = (rootView base b.cpu).reg 10#5 := by
    change (rootEntry a.cpu).reg 10#5 = (rootEntry b.cpu).reg 10#5
    rw [root_entry_destination, root_entry_destination, shared.destination]
  obtain ⟨_, _, roots, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.RISCV64.paired_with_results a.ready.native_roots b.ready.native_roots rootStack rootDest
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
      (reverseView base a.cpu entryA) (reverseView base b.cpu entryB) := by
    refine ⟨secondA.agree.pc.symm.trans ((reversal_entry_edge rootA.middle_arguments.1).1.trans
      ((reversal_entry_edge rootB.middle_arguments.1).1.symm.trans secondB.agree.pc)), ?_⟩
    intro r member
    change r ∈ [0#5, 1#5, 10#5, 11#5, 12#5] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact (secondA.register_eq _).trans ((reversal_entry_edge rootA.middle_arguments.1).2.1.trans
        ((reversal_entry_edge rootB.middle_arguments.1).2.1.symm.trans (secondB.register_eq _).symm))
    · exact (secondA.reverse_dest rootA).trans (shared.destination.trans (secondB.reverse_dest rootB).symm)
    · exact (secondA.register_eq _).trans ((reversal_entry_arguments midA).2.2.1.trans
        ((reversal_entry_arguments midB).2.2.1.symm.trans (secondB.register_eq _).symm))
    · exact (secondA.register_eq _).trans ((reversal_entry_arguments midA).2.2.2.trans
        ((reversal_entry_arguments midB).2.2.2.symm.trans (secondB.register_eq _).symm))
  have sameReverse := bitA.nativeTrace.trans ((Crypto.KzgBitReversal.RISCV64.invocation_trace 12 32 sameBit).trans bitB.nativeTrace.symm)
  subst revB
  obtain ⟨finishA, mFinishA, outA, lastA⟩ := bitA.run_finish firstA rootA secondA
  obtain ⟨finishB, mFinishB, outB, lastB⟩ := bitB.run_finish firstB rootB secondB
  have finishEq := lastA.tracePublic.trans ((congrArg (fun sp => Crypto.HMACSHA256.RISCV64.epilogueEvents .key
    (base + 48#64) (sp - 112#64)) shared.stack).trans lastB.tracePublic.symm)
  subst finishB
  exact ⟨_, outA, outB, .phases firstA rootA secondA bitA lastA, .phases firstB rootB secondB bitB lastB⟩

end Crypto.Kzg.Domain.RISCV64
