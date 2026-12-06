import Proofs.SHA512Block.RISCV64SeedPreparePublicTrace
import Proofs.SHA512Block.RISCV64OneBlockPublicTrace
import Proofs.SHA512Block.RISCV64SeedDigestPublicTrace
import Proofs.SHA512Block.RISCV64SeedFinalizeResult

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count)
open Crypto.Reference.SHA512Block (seedBlock)

private def compressorSetupRegs : List Reg := [0, 2, 8, 9, 18]
private def compressorOutputs := (publicPath enterSeedCompressor compressorSetupRegs).getD []
private def resetRegs : List Reg := [0, 2, 8, 9]
private def resetOutputs := (publicPath digestReset resetRegs).getD []

set_option maxRecDepth 8192 in
private theorem compressorReady_count {s t : CPU} {a b : BorrowScope}
    (ps : SeedFinalizePlacement s) (pt : SeedFinalizePlacement t)
    (rs : ScopedPermissions a (seedFinalPrepared s).mem) (rt : ScopedPermissions b (seedFinalPrepared t).mem)
    (same : PublicFlow compressorSetupRegs (seedFinalPrepared s) (seedFinalPrepared t)) :
    ∃ es, BorrowedSailTrace a.protected (seedFinalPrepared s) es (seedCompressorEntry s) ∧
      BorrowedSailTrace b.protected (seedFinalPrepared t) es (seedCompressorEntry t) ∧
      PublicFlow [0, 2, 10, 11, 12] (seedCompressorEntry s) (seedCompressorEntry t) ∧ es.length ≤ 128 := by
  have flow : publicPath enterSeedCompressor compressorSetupRegs = some compressorOutputs := by decide +kernel
  obtain ⟨_, calledS, calledT, called, c0⟩ := borrowedSegment_matchedPublic_count ps.call pt.call rs rt
    (by decide +kernel) (by decide +kernel) seedCompressCall_decode flow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11, 12] → r ∈ compressorOutputs := by decide +kernel
  refine ⟨_, calledS, calledT, ⟨called.pc, fun r h => called.regs r (subset r h)⟩, ?_⟩
  rw [c0]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem compressorReturnFlow {s t : CPU} {seedS seedT : Vector UInt8 32}
    (is : SeedFinalizeInput s seedS) (it : SeedFinalizeInput t seedT)
    (same : PublicFlow compressorSetupRegs (seedFinalPrepared s) (seedFinalPrepared t)) :
    PublicFlow resetRegs (seedCompressorReturn s) (seedCompressorReturn t) := by
  have one := runOneBlock_result (seedCompressorEntry s) (seedBlock seedS) (seedCompressor_ready s seedS is)
  have two := runOneBlock_result (seedCompressorEntry t) (seedBlock seedT) (seedCompressor_ready t seedT it)
  have cs := enterSeedCompressor_effect (seedFinalPrepared s)
  have ct := enterSeedCompressor_effect (seedFinalPrepared t)
  have pcS := one.returns.trans cs.returns
  have pcT := two.returns.trans ct.returns
  refine ⟨pcS.trans ((congrArg (· + 10#64) same.pc).trans pcT.symm), ?_⟩
  intro r held
  simp only [resetRegs, List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact (one.stack.trans cs.stack).trans ((same.regs 2#5 (by decide)).trans (two.stack.trans ct.stack).symm)
  · exact ((one.saved ⟨1, by decide⟩).trans cs.preservedContext).trans
      ((same.regs 8#5 (by decide)).trans ((two.saved ⟨1, by decide⟩).trans ct.preservedContext).symm)
  · exact ((one.saved ⟨2, by decide⟩).trans cs.preservedOutput).trans
      ((same.regs 9#5 (by decide)).trans ((two.saved ⟨2, by decide⟩).trans ct.preservedOutput).symm)

set_option maxRecDepth 8192 in
theorem seedFinalBody_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalizePlacement s) (pt : SeedFinalizePlacement t)
    (is : SeedFinalizeInput s seedS) (it : SeedFinalizeInput t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalBody s) ∧
      BorrowedSailTrace b.protected t es (seedFinalBody t) ∧
      PublicFlow [0, 2, 5, 8, 9] (seedFinalBody s) (seedFinalBody t) ∧ es.length ≤ 32768 := by
  obtain ⟨_, paddedS, paddedT, padded, c0⟩ := seedFinalPrepare_sailTracePublic_count ps.prepare pt.prepare rs rt same is.count it.count is.copied it.copied
  obtain ⟨_, callS, callT, called, c1⟩ := compressorReady_count ps pt
    (rs.preserved paddedS.permissions) (rt.preserved paddedT.permissions) padded
  have beforeS := paddedS.append callS
  have beforeT := paddedT.append callT
  obtain ⟨_, compressedS, compressedT, c2⟩ := runOneBlock_sailTracePublic_count (seedCompressor_ready s seedS is) (seedCompressor_ready t seedT it)
    ps.compress pt.compress (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions) called
  have afterS := beforeS.append compressedS
  have afterT := beforeT.append compressedT
  have flow : publicPath digestReset resetRegs = some resetOutputs := by decide +kernel
  obtain ⟨_, resetS, resetT, ready, c3⟩ := borrowedSegment_matchedPublic_count ps.reset pt.reset
    (rs.preserved afterS.permissions) (rt.preserved afterT.permissions)
    (by decide +kernel) (by decide +kernel) digestReset_decode flow (compressorReturnFlow is it padded)
  have preDigestS := afterS.append resetS
  have preDigestT := afterT.append resetT
  have subset : ∀ r : Reg, r ∈ [0, 2, 5, 8, 9] → r ∈ resetOutputs := by decide +kernel
  obtain ⟨_, digestS, digestT, ended, c4⟩ := emitDigest_sailTracePublic_count ps.emit pt.emit
    (rs.preserved preDigestS.permissions) (rt.preserved preDigestT.permissions)
    ⟨ready.pc, fun r h => ready.regs r (subset r h)⟩ 8 (by decide)
  refine ⟨_, preDigestS.append digestS, preDigestT.append digestT, ended, ?_⟩
  simp only [List.length_append, c3]
  have short : digestReset.length ≤ 128 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem seedFinalBody_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalizePlacement s) (pt : SeedFinalizePlacement t)
    (is : SeedFinalizeInput s seedS) (it : SeedFinalizeInput t seedT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalBody s) ∧
      BorrowedSailTrace b.protected t es (seedFinalBody t) ∧
      PublicFlow [0, 2, 5, 8, 9] (seedFinalBody s) (seedFinalBody t) := by
  obtain ⟨es, a, b, f, _⟩ := seedFinalBody_sailTracePublic_count ps pt is it rs rt same
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
