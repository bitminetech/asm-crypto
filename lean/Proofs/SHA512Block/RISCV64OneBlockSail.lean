import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.SHA512Block.RISCV64OneBlockCall
import Proofs.SHA512Block.RISCV64LoopDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (Block)

private theorem save_checked :
    checkFragment blockSaveImage 0 (wideEnter 640) = true ∧
      (blockSaveImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

def blockAfterGate (s : CPU) := execute blockGate (blockSaved s)

private theorem gate_checked :
    checkFragment blockGateImage 0 blockGate = true ∧
      (blockGateImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem header_checked :
    checkFragment blockHeaderImage 0 blockSetup = true ∧
      (blockHeaderImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem tail_checked :
    checkFragment blockTailImage 0 oneBlockTail = true ∧
      (blockTailImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem return_checked :
    checkFragment blockReturnImage 0 (wideLeave 640) = true ∧
      (blockReturnImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

structure OneBlockPlacement (s : CPU) where
  save : SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s)
  gate : SegmentAccess blockGateImage blockGate (blockSaved s) (blockAfterGate s)
  header : SegmentAccess blockHeaderImage blockSetup (blockAfterGate s) (blockInside s)
  body : BlockCorePlacement (blockInside s)
  tail : SegmentAccess blockTailImage oneBlockTail (blockFinished s) (blockBeforeReturn s)
  epilogue : SegmentAccess blockReturnImage (wideLeave 640) (blockBeforeReturn s) (runOneBlock s)

attribute [local irreducible] blockCore wideEnter wideLeave oneBlockTail

theorem blockSetup_end (s : CPU) :
    execute blockSetup (blockAfterGate s) = blockInside s := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- One fixed-size call to the linked compressor, including its RV64
Sail spills, branch paths, feed-forward stores, and return. -/
theorem runOneBlock_sail (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (place : OneBlockPlacement s) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (runOneBlock s) ∧
      StateAgrees out (runOneBlock s) ∧ SystemRegistersAgree m out ∧
      OneBlockResult s (runOneBlock s) block := by
  obtain ⟨saveEv, saveEnd, saveRun, saveView, saveSys⟩ :=
    segment_sail place.save save_checked.1 save_checked.2 blockSave_decode board view
  obtain ⟨gateEv, gateEnd, gateRun, gateView, gateSys⟩ :=
    segment_sail place.gate gate_checked.1 gate_checked.2 blockGate_decode (board.of_system saveSys) saveView
  have throughGate := saveSys.trans gateSys
  obtain ⟨headEv, headEnd, headRun, headView, headSys⟩ :=
    segment_sail place.header header_checked.1 header_checked.2 blockHeader_decode (board.of_system throughGate) gateView
  rw [blockSetup_end] at headRun headView
  have throughHeader := throughGate.trans headSys
  obtain ⟨bodyEv, bodyEnd, bodyRun, bodyView, bodySys, _⟩ :=
    blockCore_sail (blockInside s) block (blockInside_ready s block ready)
      place.body (board.of_system throughHeader) headView
  have throughBody := throughHeader.trans bodySys
  obtain ⟨tailEv, tailEnd, tailRun, tailView, tailSys⟩ :=
    segment_sail place.tail tail_checked.1 tail_checked.2 blockTail_decode (board.of_system throughBody) bodyView
  have throughTail := throughBody.trans tailSys
  obtain ⟨retEv, retEnd, retRun, retView, retSys⟩ :=
    segment_sail place.epilogue return_checked.1 return_checked.2 blockReturn_decode (board.of_system throughTail) tailView
  exact ⟨saveEv ++ (gateEv ++ (headEv ++ (bodyEv ++ (tailEv ++ retEv)))), retEnd,
    frozen_append saveRun (frozen_append gateRun (frozen_append headRun (frozen_append bodyRun (frozen_append tailRun retRun)))),
    retView, throughTail.trans retSys, runOneBlock_result s block ready⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem runOneBlock_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (place : OneBlockPlacement s) : ScopedSeedPhase scope s (runOneBlock s) := by
  have save : ScopedSeedPhase scope s (blockSaved s) :=
    ScopedSeedPhase.segment place.save save_checked.1 save_checked.2 blockSave_decode
  have gate : ScopedSeedPhase scope (blockSaved s) (blockAfterGate s) :=
    ScopedSeedPhase.segment place.gate gate_checked.1 gate_checked.2 blockGate_decode
  have start := ScopedSeedPhase.segment (scope := scope) place.header header_checked.1 header_checked.2 blockHeader_decode
  rw [blockSetup_end] at start
  have body := blockCore_borrowed (scope := scope) (blockInside s) block (blockInside_ready s block ready) place.body
  have tail : ScopedSeedPhase scope (blockFinished s) (blockBeforeReturn s) :=
    ScopedSeedPhase.segment place.tail tail_checked.1 tail_checked.2 blockTail_decode
  have epilogue : ScopedSeedPhase scope (blockBeforeReturn s) (runOneBlock s) :=
    ScopedSeedPhase.segment place.epilogue return_checked.1 return_checked.2 blockReturn_decode
  exact save.trans (gate.trans (start.trans (body.trans (tail.trans epilogue))))

end Crypto.SHA512Block.RISCV64
