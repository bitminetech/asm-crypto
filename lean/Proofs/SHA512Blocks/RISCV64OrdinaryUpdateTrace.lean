import Proofs.SHA512Blocks.RISCV64OrdinaryCopyTrace

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath callerLeave)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_observed borrowedSegment_matchedPublic_count scalarReturn_observedPublic)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryUpdateMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5)
    (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset)
    (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (copyReturned a) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (copyReturned b) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 4460 := by
  obtain ⟨_, pastA, pastB, cost⟩ := ordinaryCopyMatched a b sp descriptor output offset length
  let closeA := ordinaryUpdateClose a pastA
  let closeB := ordinaryUpdateClose b pastB
  have sameFrame : a.memory.frame.base = b.memory.frame.base := congrArg (· - 1184#64) sp
  have x := copyReturnGeometry a
  have y := copyReturnGeometry b
  have same : PublicFlow [0, 2] (copyDone a) (copyDone b) := by
    refine ⟨x.1.trans y.1.symm, fun r h => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.2.trans ((congrArg (· + 752#64) sameFrame).trans y.2.symm)
  let known := (publicPath seedFinalizeStatus [0, 2]).getD []
  have statusFlow : publicPath seedFinalizeStatus [0, 2] = some known := by decide +kernel
  obtain ⟨_, statusA, statusB, shared, statusCount⟩ := borrowedSegment_matchedPublic_count
    closeA.status closeB.status (a.scoped.preserved pastA.permissions) (b.scoped.preserved pastB.permissions)
    status_checked.1 status_checked.2 seedUpdateStatus_decode statusFlow same
  have subset : ∀ r, r ∈ ([0, 2] : List Crypto.RISCV64.Reg) → r ∈ known := by decide +kernel
  have sameStatus : PublicFlow [0, 2] (copyStatus a) (copyStatus b) :=
    ⟨shared.pc, fun r h => shared.regs r (subset r h)⟩
  have shape : (callerLeave 0).dropLast ++ [Crypto.SHA512Block.RISCV64.scalar .ret 2] = callerLeave 0 := by
    decide +kernel
  have leaveDefined : (publicPath (callerLeave 0).dropLast [0, 2]).isSome = true := by decide +kernel
  have leaveEvents := scalarReturn_observedPublic sameStatus leaveDefined
  rw [shape] at leaveEvents
  have frontA := pastA.append statusA
  have frontB := pastB.append statusB
  have restoredA := borrowedSegment_observed closeA.restored tail_checked.1 tail_checked.2
    seedUpdateTail_decode (a.scoped.preserved frontA.permissions)
  have restoredB := borrowedSegment_observed closeB.restored tail_checked.1 tail_checked.2
    seedUpdateTail_decode (b.scoped.preserved frontB.permissions)
  refine ⟨_, frontA.append restoredA, frontB.append (leaveEvents.symm ▸ restoredB), ?_⟩
  simp only [List.length_append, statusCount, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
  have bound : seedFinalizeStatus.length + (callerLeave 0).length ≤ 20 := by decide +kernel
  omega

end Crypto.SHA512Blocks.RISCV64.Caller
