import Proofs.SHA512Blocks.RISCV64OrdinaryGateTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryBlockAdmission

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def gateRegisters : List Reg := [0, 2, 8, 9, 12]
private def buffersRegisters := (publicPath fullBuffersCode gateRegisters).getD []
private def enteredRegisters := (publicPath directCallCode buffersRegisters).getD []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem ordinaryBlocksMatched {base : Addr} (a b : Invocation base)
    (sp : a.view.reg 2#5 = b.view.reg 2#5)
    (descriptor : a.view.reg 10#5 = b.view.reg 10#5) (output : a.view.reg 11#5 = b.view.reg 11#5)
    (offset : a.message.offset = b.message.offset) (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ events,
      BorrowedSailTrace a.memory.scope.protected a.view events (afterBlocks (updateEntry a.view)) ∧
      BorrowedSailTrace b.memory.scope.protected b.view events (afterBlocks (updateEntry b.view)) ∧
      events.length ≤ 16400 * (a.message.bytes.size / 128) + 320 := by
  let sa := updateEntry a.view
  let sb := updateEntry b.view
  let n := fullCount sa
  have xa := ordinaryUpdateGate_view a
  have xb := ordinaryUpdateGate_view b
  have count : fullCount sa = fullCount sb := xa.count.trans
    ((congrArg (fun k : Nat => BitVec.ofNat 64 k >>> 7) length).trans xb.count.symm)
  obtain ⟨events, gateA, gateB, nGate⟩ := ordinaryGateMatched a b sp descriptor output length
  by_cases empty : n = 0#64
  · have ea : fullCount sa = 0#64 := empty
    have eb : fullCount sb = 0#64 := count.symm.trans empty
    rw [show updateEntry a.view = sa from rfl, show updateEntry b.view = sb from rfl, afterBlocks, afterBlocks,
      if_pos ea, if_pos eb]
    exact ⟨events, gateA, gateB, by omega⟩
  · have eb : fullCount sb ≠ 0#64 := fun h => empty (count.trans h)
    let da := ordinaryBlockDispatch a empty
    let db := ordinaryBlockDispatch b eb
    have pc : (gated sa).pc = (gated sb).pc := by
      rw [show (gated sa).pc = _ from xa.cursor, show (gated sb).pc = _ from xb.cursor, if_neg empty, if_neg eb]
    have stack := xa.stack.trans ((congrArg (· - 432#64) sp).trans xb.stack.symm)
    have ctx := xa.context.trans ((congrArg (· - 320#64) sp).trans xb.context.symm)
    have source := xa.source.trans ((congrArg₂ (· + ·) descriptor (congrArg (BitVec.ofNat 64) offset)).trans xb.source.symm)
    have gateAgreement : PublicFlow gateRegisters (gated sa) (gated sb) := by
      refine ⟨pc, fun r member => ?_⟩
      simp only [gateRegisters, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact stack
      · exact ctx
      · exact source
      · exact count
    have prepFlow : publicPath fullBuffersCode gateRegisters = some buffersRegisters := by decide +kernel
    obtain ⟨_, prepA, prepB, prep, nPrep⟩ := borrowedSegment_matchedPublic_count da.buffers db.buffers
      (a.scoped.preserved gateA.permissions) (b.scoped.preserved gateB.permissions)
      fullBuffersCheck.1 fullBuffersCheck.2 fullBuffersDecode prepFlow gateAgreement
    have startedA := gateA.append prepA
    have startedB := gateB.append prepB
    have callFlow : publicPath directCallCode buffersRegisters = some enteredRegisters := by decide +kernel
    obtain ⟨_, callA, callB, _, nCall⟩ := borrowedSegment_matchedPublic_count da.call db.call
      (a.scoped.preserved startedA.permissions) (b.scoped.preserved startedB.permissions)
      directCall_checked.1 directCall_checked.2 directCall_decode callFlow prep
    have toCoreA := startedA.append callA
    have toCoreB := startedB.append callB
    have sameCore : PublicFlow [0, 2, 10, 11, 12] (fullEntry sa) (fullEntry sb) := by
      refine ⟨da.pc.trans db.pc.symm, fun r member => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact da.stack.trans ((congrArg (· - 432#64) sp).trans db.stack.symm)
      · exact da.context.trans ((congrArg (· - 320#64) sp).trans db.context.symm)
      · exact da.payload.trans ((congrArg₂ (· + ·) descriptor (congrArg (BitVec.ofNat 64) offset)).trans db.payload.symm)
      · exact da.countPointer.trans ((congrArg (fun p : Addr => p - 432#64 + 104#64) sp).trans db.countPointer.symm)
    have coreA := ordinaryBlockSubcall a empty
    have coreB : Subcall (fullEntry sb) n := by
      change Subcall (fullEntry sb) (fullCount sa)
      rw [count]
      exact ordinaryBlockSubcall b eb
    obtain ⟨_, nativeA, nativeB, cost⟩ := coreA.publicTrace coreB
      (a.scoped.preserved toCoreA.permissions) (b.scoped.preserved toCoreB.permissions) sameCore
    have doneA : afterBlocks sa = returned (fullEntry sa) n.toNat := if_neg empty
    have doneB : afterBlocks sb = returned (fullEntry sb) n.toNat :=
      (if_neg eb).trans (congrArg (fun k : Addr => returned (fullEntry sb) k.toNat) count.symm)
    refine ⟨_, doneA.symm ▸ toCoreA.append nativeA, doneB.symm ▸ toCoreB.append nativeB, ?_⟩
    have sizes : fullBuffersCode.length + directCallCode.length ≤ 16 := by decide +kernel
    rw [show n.toNat = _ from logicalCountSize a] at cost
    simp only [List.length_append, nPrep, nCall]
    omega

end Crypto.SHA512Blocks.RISCV64.Caller
