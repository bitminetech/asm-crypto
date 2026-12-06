import Proofs.SHA512Block.RISCV64SeedUpdateCallSail
import Proofs.SHA512Block.RISCV64SeedUpdatePublicTrace
import Proofs.SHA512Block.RISCV64SeedFinalizeFrameSail
import Proofs.SHA512Block.RISCV64SeedFinalizePublicTrace

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerEnter callerLeave PublicFlow publicPath decodeChunk checkFragment)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_observed borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count observePolyCode observePolyCode_length scalarReturn_observedPublic)

private def entryRegs : List Reg := [0, 2, 10, 11]
private def atBodyRegs := (publicPath (callerEnter 0) entryRegs).getD []
private def tailRegs : List Reg := [0, 2]
private def returnRegs := (publicPath seedFinalizeStatus tailRegs).getD []
private def returnPrefix := (callerLeave 0).dropLast

private theorem returnObserved {s t : CPU} (same : PublicFlow returnRegs s t) :
    observePolyCode (callerLeave 0) s = observePolyCode (callerLeave 0) t := by
  have shape : callerLeave 0 = returnPrefix ++ [scalar .ret 2] := by decide +kernel
  have kept : ∀ r : Reg, r ∈ [0, 2] → r ∈ returnRegs := by decide +kernel
  rw [shape]
  exact scalarReturn_observedPublic ⟨same.pc, fun r h => same.regs r (kept r h)⟩ (by decide +kernel)

private theorem tailFlow {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    PublicFlow tailRegs s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [tailRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact stack

private theorem entryFlow {s t : CPU} (same : PublicFlow atBodyRegs s t) : PublicFlow entryRegs s t :=
  ⟨same.pc, fun r h => same.regs r ((by decide +kernel : ∀ r : Reg, r ∈ entryRegs → r ∈ atBodyRegs) r h)⟩

set_option maxRecDepth 8192 in
theorem seedUpdateCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : SeedUpdateCallPlacement s) (pt : SeedUpdateCallPlacement t)
    (is : SeedUpdateInput (seedUpdateEntered s)) (it : SeedUpdateInput (seedUpdateEntered t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (input : seedUpdateInput (seedUpdateEntered s) = seedUpdateInput (seedUpdateEntered t)) :
    ∃ es, BorrowedSailTrace a.protected s es (seedUpdateReturned s) ∧
      BorrowedSailTrace b.protected t es (seedUpdateReturned t) ∧ es.length ≤ 4096 := by
  have setup : publicPath (callerEnter 0) entryRegs = some atBodyRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) seedUpdateSave_decode setup same
  obtain ⟨_, updateS, updateT, c1⟩ := seedUpdate_sailTracePublic_count ps.body pt.body
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (entryFlow entered)
    ⟨is.noBytes, is.length⟩ ⟨it.noBytes, it.length⟩ input
  have bodyS := enterS.append updateS
  have bodyT := enterT.append updateT
  have ds := seedUpdateData_effect (seedUpdateEntered s) is
  have dt := seedUpdateData_effect (seedUpdateEntered t) it
  have bodyPC := ds.pc.trans ((congrArg (· + 146#64) entered.pc).trans dt.pc.symm)
  have bodySP := ds.stack.trans ((entered.regs 2#5 (by decide)).trans dt.stack.symm)
  have statusFlow : publicPath seedFinalizeStatus tailRegs = some returnRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved bodyS.permissions) (rt.preserved bodyT.permissions)
    (by decide +kernel) (by decide +kernel) seedUpdateStatus_decode statusFlow (tailFlow bodyPC bodySP)
  have beforeS := bodyS.append statusS
  have beforeT := bodyT.append statusT
  have retS := borrowedSegment_observed ps.tail (by decide +kernel) (by decide +kernel) seedUpdateTail_decode
    (rs.preserved beforeS.permissions)
  have retT := borrowedSegment_observed pt.tail (by decide +kernel) (by decide +kernel) seedUpdateTail_decode
    (rt.preserved beforeT.permissions)
  refine ⟨_, beforeS.append retS, beforeT.append ((returnObserved done).symm ▸ retT), ?_⟩
  simp only [List.length_append, c0, c2, observePolyCode_length]
  have short : (callerEnter 0).length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 128 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem seedUpdateCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : SeedUpdateCallPlacement s) (pt : SeedUpdateCallPlacement t)
    (is : SeedUpdateInput (seedUpdateEntered s)) (it : SeedUpdateInput (seedUpdateEntered t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (input : seedUpdateInput (seedUpdateEntered s) = seedUpdateInput (seedUpdateEntered t)) :
    ∃ es, BorrowedSailTrace a.protected s es (seedUpdateReturned s) ∧
      BorrowedSailTrace b.protected t es (seedUpdateReturned t) := by
  obtain ⟨es, a, b, _⟩ := seedUpdateCall_sailTracePublic_count ps pt is it rs rt same input
  exact ⟨es, a, b⟩

set_option maxRecDepth 8192 in
theorem seedFinalizeCall_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalizeCallPlacement s) (pt : SeedFinalizeCallPlacement t)
    (is : SeedFinalizeInput (seedFinalizeEntered s) seedS) (it : SeedFinalizeInput (seedFinalizeEntered t) seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalizeReturned s) ∧
      BorrowedSailTrace b.protected t es (seedFinalizeReturned t) ∧ es.length ≤ 65536 := by
  have setup : publicPath (callerEnter 0) entryRegs = some atBodyRegs := by decide +kernel
  obtain ⟨_, enterS, enterT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.enter pt.enter rs rt
    (by decide +kernel) (by decide +kernel) seedFinalizeFrame_decode setup same
  obtain ⟨_, finalizeS, finalizeT, finalized, c1⟩ := seedFinalBody_sailTracePublic_count ps.body pt.body is it
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) (entryFlow entered)
  have bodyS := enterS.append finalizeS
  have bodyT := enterT.append finalizeT
  have statusFlow : publicPath seedFinalizeStatus tailRegs = some returnRegs := by decide +kernel
  obtain ⟨_, statusS, statusT, done, c2⟩ := borrowedSegment_matchedPublic_count ps.status pt.status
    (rs.preserved bodyS.permissions) (rt.preserved bodyT.permissions)
    (by decide +kernel) (by decide +kernel) seedFinalizeStatus_decode statusFlow
    (tailFlow finalized.pc (finalized.regs 2#5 (by decide)))
  have beforeS := bodyS.append statusS
  have beforeT := bodyT.append statusT
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) seedFinalizeLeave_decode
    (rs.preserved beforeS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) seedFinalizeLeave_decode
    (rt.preserved beforeT.permissions)
  refine ⟨_, beforeS.append retS, beforeT.append ((returnObserved done).symm ▸ retT), ?_⟩
  simp only [List.length_append, c0, c2, observePolyCode_length]
  have short : (callerEnter 0).length + seedFinalizeStatus.length + (callerLeave 0).length ≤ 128 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem seedFinalizeCall_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalizeCallPlacement s) (pt : SeedFinalizeCallPlacement t)
    (is : SeedFinalizeInput (seedFinalizeEntered s) seedS) (it : SeedFinalizeInput (seedFinalizeEntered t) seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalizeReturned s) ∧
      BorrowedSailTrace b.protected t es (seedFinalizeReturned t) := by
  obtain ⟨es, a, b, _⟩ := seedFinalizeCall_sailTracePublic_count ps pt is it rs rt same
  exact ⟨es, a, b⟩

end Crypto.SHA512Block.RISCV64
