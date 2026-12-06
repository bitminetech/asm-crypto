import Proofs.SHA512OneShot.RISCV64BlockLoopSail
import Proofs.SHA512OneShot.RISCV64BlockLoopOperands

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow execute publicPath)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  borrowedSegment_observed observePolyCode observePolyCode_length scalarReturn_observedPublic)

private def callRegisters : List Reg := [0, 2, 10, 11, 12]
private def saveRegisters := (publicPath (wideEnter 640) callRegisters).getD []
private def afterGuardRegisters := (publicPath blockGate saveRegisters).getD []
private def returnPrefix := (wideLeave 640).dropLast

def compressorEnd (n : Nat) (s : CPU) : CPU := runBlocks n (blockAfterGate s)
def runCompressor (n : Nat) (s : CPU) : CPU := execute (wideLeave 640) (compressorEnd n s)

structure CompressorPlacement (n : Nat) (s : CPU) where
  entered : SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s)
  gate : SegmentAccess blockGateImage blockGate (blockSaved s) (blockAfterGate s)
  body : LoopPlacement n (blockAfterGate s)
  epilogue : SegmentAccess blockReturnImage (wideLeave 640) (compressorEnd n s) (runCompressor n s)

set_option maxRecDepth 8192 in
theorem runCompressor_sailTracePublic {s t : CPU} {a b : BorrowScope} (left right : List Block)
    (equal : left.length = right.length)
    (ps : CompressorPlacement left.length s) (pt : CompressorPlacement right.length t)
    (is : LoopInputs left (blockAfterGate s)) (it : LoopInputs right (blockAfterGate t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow callRegisters s t) :
    ∃ events, BorrowedSailTrace a.protected s events (runCompressor left.length s) ∧
      BorrowedSailTrace b.protected t events (runCompressor right.length t) ∧
      events.length ≤ 16400 * left.length + 64 := by
  have saveFlow : publicPath (wideEnter 640) callRegisters = some saveRegisters := by decide +kernel
  have gateFlow : publicPath blockGate saveRegisters = some afterGuardRegisters := by decide +kernel
  obtain ⟨_, saveS, saveT, entered, saveCount⟩ := borrowedSegment_matchedPublic_count ps.entered pt.entered
    rs rt (by decide +kernel) (by decide +kernel) blockSave_decode saveFlow same
  obtain ⟨_, guardS, guardT, guarded, guardCount⟩ := borrowedSegment_matchedPublic_count ps.gate pt.gate
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) blockGate_decode gateFlow entered
  have firstS := saveS.append guardS
  have firstT := saveT.append guardT
  have subset : ∀ r : Reg, r ∈ callRegisters → r ∈ afterGuardRegisters := by decide +kernel
  have inner : PublicFlow callRegisters (blockAfterGate s) (blockAfterGate t) :=
    ⟨guarded.pc, fun r seen => guarded.regs r (subset r seen)⟩
  obtain ⟨_, ranS, ranT, finished, ranCount⟩ := runBlocks_sailTracePublic left right equal ps.body pt.body is it
    (rs.preserved firstS.permissions) (rt.preserved firstT.permissions) inner
  have preS := firstS.append ranS
  have preT := firstT.append ranT
  have retire : observePolyCode (wideLeave 640) (compressorEnd left.length s) =
      observePolyCode (wideLeave 640) (compressorEnd right.length t) := by
    rw [show wideLeave 640 = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    have kept : ∀ r : Reg, r ∈ [0, 2] → r ∈ callRegisters := by decide +kernel
    exact scalarReturn_observedPublic ⟨finished.pc, fun r seen => finished.regs r (kept r seen)⟩ (by decide +kernel)
  have returnS := borrowedSegment_observed ps.epilogue (by decide +kernel) (by decide +kernel) blockReturn_decode
    (rs.preserved preS.permissions)
  have returnT := borrowedSegment_observed pt.epilogue (by decide +kernel) (by decide +kernel) blockReturn_decode
    (rt.preserved preT.permissions)
  refine ⟨_, preS.append returnS, preT.append (retire.symm ▸ returnT), ?_⟩
  simp only [List.length_append, saveCount, guardCount, observePolyCode_length]
  have short : (wideEnter 640).length + blockGate.length + (wideLeave 640).length ≤ 64 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
