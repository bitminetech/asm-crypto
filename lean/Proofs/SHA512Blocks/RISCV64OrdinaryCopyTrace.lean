import Proofs.SHA512Blocks.RISCV64OrdinaryBlocksTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryTailRestore
import Proofs.SHA512OneShot.RISCV64TailCopySail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (TailCopyPlacement tailCopy_sailTracePublic tailCopySetup_effect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def copyArguments : List Reg := [0, 2, 8, 9, 18]
private def copyRegisters := (publicPath seedUpdateCopySetup copyArguments).getD []

private def copyPlacement {base : Addr} {s : CPU} {n : Nat} (m : TailCopyMemory base s n) :
    TailCopyPlacement s n where
  guard i := copyGuard_fromText m i.val (by omega) (seedCopy_keepsText m i.val (by omega))
  byteMove i := by
    have text := seedCopy_keepsText m i.val (by omega)
    have guard := copyGuard_fromText m i.val (by omega) text
    exact copyMove_fromText m i (text.segment guard (by decide +kernel) rfl)

private theorem copyArgsMatch {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5) (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (offset : a.message.offset = b.message.offset) (length : a.message.bytes.size = b.message.bytes.size) :
    PublicFlow copyArguments (afterBlocks (updateEntry a.view)) (afterBlocks (updateEntry b.view)) := by
  have x := ordinaryTailEntry a
  have y := ordinaryTailEntry b
  have bytes := congrArg (fun n : Nat => n / 128) length
  have source :=  congrArg₂ (· + ·) descriptor
    (congrArg (BitVec.ofNat 64) (congrArg₂ (· + ·) offset (congrArg (128 * ·) bytes)))
  refine ⟨x.pc.trans y.pc.symm, fun r member => ?_⟩
  simp only [copyArguments, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· - 432#64) sp).trans y.stack.symm)
  · exact x.context.trans ((congrArg (· - 320#64) sp).trans y.context.symm)
  · exact x.source.trans (source.trans y.source.symm)
  · exact x.length.trans ((congrArg (BitVec.ofNat 64) length).trans y.length.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryCopyMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5) (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset) (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (tailEnd (afterBlocks (updateEntry a.view)) (tailLength a)) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (tailEnd (afterBlocks (updateEntry b.view)) (tailLength b)) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 4440 := by
  let sa := afterBlocks (updateEntry a.view)
  let sb := afterBlocks (updateEntry b.view)
  let na := tailLength a
  let nb := tailLength b
  have count : na = nb := congrArg (· % 128) length
  obtain ⟨_, pastA, pastB, cost⟩ := ordinaryBlocksMatched a b sp descriptor output offset length
  let setupA := ordinaryTailSetup a
  let setupB := ordinaryTailSetup b
  have setupFlow : publicPath seedUpdateCopySetup copyArguments = some copyRegisters := by decide +kernel
  obtain ⟨_, argsA, argsB, started, nArgs⟩ := borrowedSegment_matchedPublic_count setupA.args setupB.args
    (a.scoped.preserved pastA.permissions) (b.scoped.preserved pastB.permissions)
    copySetup_checked.1 copySetup_checked.2 copySetup_decode setupFlow (copyArgsMatch a b sp descriptor offset length)
  have frontA := pastA.append argsA
  have frontB := pastB.append argsB
  have pmB : TailCopyPlacement (tailStart sb) na := by rw [count]; exact copyPlacement setupB.memory
  have initial := copyArgsMatch a b sp descriptor offset length
  have shapeA := tailCopySetup_effect sa
  have shapeB := tailCopySetup_effect sb
  have publicLoop : PublicFlow [0, 2, 6, 7, 9] (tailStart sa) (tailStart sb) := by
    refine ⟨started.pc, fun r member => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact shapeA.stack.trans ((initial.regs 2#5 (by decide)).trans shapeB.stack.symm)
    · exact setupA.memory.count.trans ((congrArg (BitVec.ofNat 64) count).trans setupB.memory.count.symm)
    · exact shapeA.destination.trans ((congrArg (· + 72#64) (initial.regs 8#5 (by decide))).trans shapeB.destination.symm)
    · exact shapeA.source.trans ((initial.regs 9#5 (by decide)).trans shapeB.source.symm)
  obtain ⟨_, copiedA, copiedB, nCopy⟩ := tailCopy_sailTracePublic na (copyPlacement setupA.memory) pmB
    (a.scoped.preserved frontA.permissions) (b.scoped.preserved frontB.permissions) publicLoop
  have endB : seedCopyAfterGuard (runSeedCopy (tailStart sb) na) = tailEnd sb nb :=
    congrArg (fun k => seedCopyAfterGuard (runSeedCopy (tailStart sb) k)) count
  refine ⟨_, frontA.append copiedA, frontB.append (endB ▸ copiedB), ?_⟩
  have bound : na < 128 := Nat.mod_lt _ (by decide)
  have setup : seedUpdateCopySetup.length ≤ 8 := by decide +kernel
  simp only [List.length_append, nArgs]
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
