import Proofs.SHA512OneShot.RISCV64FinalizeDigest
import Proofs.SHA512OneShot.RISCV64LengthStageSail
import Proofs.SHA512Block.RISCV64SeedDigestPublicTrace
import Proofs.SHA512Block.RISCV64SeedFinalizeSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def callRegs : List Reg := [0, 2, 8, 9, 18]
private def enteredRegs := (publicPath enterSeedCompressor callRegs).getD []
private def resetRegs : List Reg := [0, 2, 8, 9]
private def resetOutput := (publicPath digestReset resetRegs).getD []

structure FinalDigestPlacement (s : CPU) where
  length : LengthPlacement s
  call : SegmentAccess enterSeedCompressorImage enterSeedCompressor (writeEncodedLength s) (digestCall s)
  compressor : CompressorPlacement 1 (digestCall s)
  reset : SegmentAccess digestResetImage digestReset (digestReturn s) (digestStart s)
  emit : DigestPlacement (digestStart s)

private theorem whenReturned {s t : CPU} (p q : Block)
    (is : CompressorInput (digestCall s) [p]) (it : CompressorInput (digestCall t) [q])
    (same : PublicFlow callRegs (writeEncodedLength s) (writeEncodedLength t)) :
    PublicFlow resetRegs (digestReturn s) (digestReturn t) := by
  have ls := runCompressor_one (digestCall s) p is
  have rs := runCompressor_one (digestCall t) q it
  have lc := enterSeedCompressor_effect (writeEncodedLength s)
  have rc := enterSeedCompressor_effect (writeEncodedLength t)
  have pcS := ls.returns.trans lc.returns
  have pcT := rs.returns.trans rc.returns
  refine ⟨pcS.trans ((congrArg (· + 10#64) same.pc).trans pcT.symm), ?_⟩
  intro r member
  simp only [resetRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact (ls.stack.trans lc.stack).trans ((same.regs 2#5 (by decide)).trans (rs.stack.trans rc.stack).symm)
  · exact ((ls.saved 1).trans lc.preservedContext).trans
      ((same.regs 8#5 (by decide)).trans ((rs.saved 1).trans rc.preservedContext).symm)
  · exact ((ls.saved 2).trans lc.preservedOutput).trans
      ((same.regs 9#5 (by decide)).trans ((rs.saved 2).trans rc.preservedOutput).symm)

set_option maxRecDepth 8192 in
theorem finishDigest_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : FinalDigestPlacement s) (pt : FinalDigestPlacement t)
    (p q : Block) (is : CompressorInput (digestCall s) [p]) (it : CompressorInput (digestCall t) [q])
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow callRegs s t)
    (x y : BitVec 64) (sx : s.mem.read64 (s.reg 8#5 + 64#64) = x) (ty : t.mem.read64 (t.reg 8#5 + 64#64) = y) :
    ∃ es, BorrowedSailTrace a.protected s es (finishDigest s) ∧
      BorrowedSailTrace b.protected t es (finishDigest t) ∧
      PublicFlow [0, 2, 5, 8, 9] (finishDigest s) (finishDigest t) ∧ es.length ≤ 20000 := by
  obtain ⟨_, lengthS, lengthT, prepared, count⟩ := writeLength_sailTracePublic ps.length pt.length rs rt same x y sx ty
  have flow : publicPath enterSeedCompressor callRegs = some enteredRegs := by decide +kernel
  obtain ⟨_, callS, callT, called, links⟩ := borrowedSegment_matchedPublic_count ps.call pt.call
    (rs.preserved lengthS.permissions) (rt.preserved lengthT.permissions)
    (by decide +kernel) (by decide +kernel) seedCompressCall_decode flow prepared
  have beforeS := lengthS.append callS
  have beforeT := lengthT.append callT
  have keep : ∀ r : Reg, r ∈ [0, 2, 10, 11, 12] → r ∈ enteredRegs := by decide +kernel
  have left := deriveLoopInputs _ _ (compressorOperands _ _ is) is.fit
  have right := deriveLoopInputs _ _ (compressorOperands _ _ it) it.fit
  obtain ⟨_, coreS, coreT, core⟩ := runCompressor_sailTracePublic [p] [q] rfl ps.compressor pt.compressor left right
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    ⟨called.pc, fun r h => called.regs r (keep r h)⟩
  have midS := beforeS.append coreS
  have midT := beforeT.append coreT
  have after := whenReturned p q is it prepared
  have restore : publicPath digestReset resetRegs = some resetOutput := by decide +kernel
  obtain ⟨_, resetS, resetT, reset, zero⟩ := borrowedSegment_matchedPublic_count ps.reset pt.reset
    (rs.preserved midS.permissions) (rt.preserved midT.permissions)
    (by decide +kernel) (by decide +kernel) digestReset_decode restore after
  have doneS := midS.append resetS
  have doneT := midT.append resetT
  have available : ∀ r : Reg, r ∈ [0, 2, 5, 8, 9] → r ∈ resetOutput := by decide +kernel
  obtain ⟨_, outS, outT, complete, emit⟩ := emitDigest_sailTracePublic_count ps.emit pt.emit
    (rs.preserved doneS.permissions) (rt.preserved doneT.permissions)
    ⟨reset.pc, fun r h => reset.regs r (available r h)⟩ 8 (by decide)
  refine ⟨_, doneS.append outS, doneT.append outT, complete, ?_⟩
  simp only [List.length_append, links, zero]
  have loading : enterSeedCompressor.length + digestReset.length ≤ 16 := by decide +kernel
  have one : 16400 * ([p] : List Block).length + 64 = 16464 := rfl
  rw [one] at core
  omega

end Crypto.SHA512OneShot.RISCV64
