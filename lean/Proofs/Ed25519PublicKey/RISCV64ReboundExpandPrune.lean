import Proofs.Ed25519PublicKey.RISCV64ExpandPruneSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.Ed25519PublicKey.RISCV64ReboundSeed

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute callerLeave PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.Reference.SHA512Block (hashSeed)

private def pruneInputs : List Reg := [0, 2, 8]
private def pruneLoadRegs := (publicPath clampLoadCode pruneInputs).getD []
private def pruneStoreRegs := (publicPath clampStoreCode pruneInputs).getD []
private def returnPrefix := (callerLeave 64).dropLast

set_option maxRecDepth 8192 in
theorem reboundPrune_matched {s t : CPU} {a b : BorrowScope}
    (ps : PrunePlacement s) (pt : PrunePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow pruneInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (expandAfterPrune s) ∧
      BorrowedSailTrace b.protected t es (expandAfterPrune t) ∧ es.length ≤ 128 := by
  have loadFlow : publicPath clampLoadCode pruneInputs = some pruneLoadRegs := by decide +kernel
  have storeFlow : publicPath clampStoreCode pruneInputs = some pruneStoreRegs := by decide +kernel
  obtain ⟨_, loadS, loadT, loaded, c0⟩ := borrowedSegment_matchedPublic_count ps.load pt.load rs rt
    (by decide +kernel) (by decide +kernel) expandPruneLoad_decode loadFlow same
  have orS := clampOr_borrowed ps.fetch ps.opcode (rs.preserved loadS.permissions)
  have orT := clampOr_borrowed pt.fetch pt.opcode (rt.preserved loadT.permissions)
  have orTrace : [[Access.fetch (clampLoaded s).pc 4]] = [[Access.fetch (clampLoaded t).pc 4]] :=
    congrArg (fun pc => [[Access.fetch pc 4]]) loaded.pc
  have beforeS := loadS.append orS
  have beforeT := loadT.append (orTrace.symm ▸ orT)
  have inStore : PublicFlow pruneInputs (clampMasked s) (clampMasked t) := by
    refine ⟨congrArg (· + 4#64) loaded.pc, ?_⟩
    intro r member
    have small : ∀ r : Reg, r ∈ pruneInputs → r ∈ pruneLoadRegs := by decide +kernel
    have kept (u : CPU) : (clampMasked u).reg r = (clampLoaded u).reg r := by
      have spare : r ≠ 5#5 := by
        intro h
        subst r
        exact (by decide +kernel : 5#5 ∉ pruneInputs) member
      by_cases zero : r = 0#5
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      unfold clampMasked clampOr NativeOp.step
      simp [Crypto.RISCV64.reg_put, spare, zero]
    exact (kept s).trans ((loaded.regs r (small r member)).trans (kept t).symm)
  obtain ⟨_, storeS, storeT, pruned, c1⟩ := borrowedSegment_matchedPublic_count ps.store pt.store
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) expandPruneStore_decode storeFlow inStore
  rw [← runPrune_split] at storeS storeT
  rw [← runPrune_split s, ← runPrune_split t] at pruned
  have outS := beforeS.append storeS
  have outT := beforeT.append storeT
  have observed : observePolyCode (callerLeave 64) (runPrune s) = observePolyCode (callerLeave 64) (runPrune t) := by
    have subset : ∀ r : Reg, r ∈ [0, 2] → r ∈ pruneStoreRegs := by decide +kernel
    rw [show callerLeave 64 = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic ⟨pruned.pc, fun r h => pruned.regs r (subset r h)⟩ (by decide +kernel)
  have retS := borrowedSegment_observed ps.leave (by decide +kernel) (by decide +kernel) expandPruneLeave_decode
    (rs.preserved outS.permissions)
  have retT := borrowedSegment_observed pt.leave (by decide +kernel) (by decide +kernel) expandPruneLeave_decode
    (rt.preserved outT.permissions)
  refine ⟨_, outS.append retS, outT.append (observed.symm ▸ retT), ?_⟩
  simp only [List.length_append, List.length_singleton, c0, c1, observePolyCode_length]
  decide +kernel


theorem reboundPrune_reference {s out : CPU} {seed : Vector UInt8 32}
    (sha : PhysicalSeedResult s out seed)
    (destination : out.reg 8#5 = s.reg 11#5) (i : Fin 32) :
    (expandAfterPrune out).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
      (prunedBytes (hashSeed seed))[i.val].toBitVec := by
  have digest (j : Fin 64) : out.mem.read8 (out.reg 8#5 + BitVec.ofNat 64 j.val) =
      (hashSeed seed)[j.val].toBitVec :=
    (congrArg (fun p : Addr => out.mem.read8 (p + BitVec.ofNat 64 j.val)) destination).trans (sha.bytes j)
  unfold expandAfterPrune
  rw [Crypto.Poly1305.RISCV64.caller_return_memory 64 (runPrune out), ← destination]
  exact runPrune_reference out (hashSeed seed) digest i

end Crypto.Ed25519.PublicKey.RISCV64
