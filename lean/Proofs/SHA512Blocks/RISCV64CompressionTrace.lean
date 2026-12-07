import Proofs.SHA512Blocks.RISCV64NativeShell
import Proofs.SHA512Blocks.BoundaryEffect
import Proofs.SHA512OneShot.RISCV64BlockLoopSail

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort (ChunkImageDecodeAt DecodeProfile RegisterMachine polyInstruction)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow decodeChunk execute publicPath)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64 (SegmentAccess blockSaveImage blockGateImage blockReturnImage
  blockGate blockSave_decode blockGate_decode blockReturn_decode scalar wideEnter wideLeave)
open Crypto.SHA512OneShot.RISCV64 (LoopInputs LoopPlacement runBlocks runBlocks_sailTracePublic)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count
  borrowedSegment_observed observePolyCode observePolyCode_length scalarReturn_observedPublic)

def saved (s : CPU) := execute (wideEnter 640) s
def counted (s : CPU) := execute [countLoad] (saved s)
def gated (s : CPU) := execute blockGate (counted s)
def computed (s : CPU) (n : Nat) := runBlocks n (gated s)
def positioned (s : CPU) (n : Nat) := execute [statusWrite] (computed s n)
def returned (s : CPU) (n : Nat) := execute (wideLeave 640) (positioned s n)

structure NativePlacement (s : CPU) (n : Nat) where
  entry : SegmentAccess blockSaveImage (wideEnter 640) s (saved s)
  count : SegmentAccess countLoadImage [countLoad] (saved s) (counted s)
  gate : SegmentAccess blockGateImage blockGate (counted s) (gated s)
  body : LoopPlacement n (gated s)
  status : SegmentAccess statusWriteImage [statusWrite] (computed s n) (positioned s n)
  finish : SegmentAccess blockReturnImage (wideLeave 640) (positioned s n) (returned s n)

private def publicRegs : List Reg := [0, 2, 10, 11, 12]
private def savedRegs := (publicPath (wideEnter 640) publicRegs).getD []
private def loadedRegs := (publicPath [countLoad] savedRegs).getD []
private def gatedRegs := (publicPath blockGate publicRegs).getD []
private def positionedRegs := (publicPath [statusWrite] publicRegs).getD []
private def returnPrefix := (wideLeave 640).dropLast

theorem count_decode (m : RegisterMachine) (i : Nat) (profile : DecodeProfile m)
    (within : i < countLoadImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk countLoadImage m i := by
  have one : i < 1 := within
  have zero : i = 0 := by omega
  subst i
  exact countLoad_sailDecode m profile

theorem status_decode (m : RegisterMachine) (i : Nat) (profile : DecodeProfile m)
    (within : i < statusWriteImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk statusWriteImage m i := by
  have one : i < 1 := within
  have zero : i = 0 := by omega
  subst i
  exact statusWrite_sailDecode m profile

set_option maxRecDepth 8192 in
theorem returned_sailTracePublic {s t : CPU} {a b : BorrowScope} (left right : List Block)
    (lengths : left.length = right.length)
    (sPlacement : NativePlacement s left.length) (tPlacement : NativePlacement t right.length)
    (sInputs : LoopInputs left (gated s)) (tInputs : LoopInputs right (gated t))
    (sRights : ScopedPermissions a s.mem) (tRights : ScopedPermissions b t.mem)
    (initial : PublicFlow publicRegs s t)
    (count : (counted s).reg 12#5 = (counted t).reg 12#5) :
    ∃ events, BorrowedSailTrace a.protected s events (returned s left.length) ∧
      BorrowedSailTrace b.protected t events (returned t right.length) ∧
      events.length ≤ 16400 * left.length + 64 := by
  have savedFlow : publicPath (wideEnter 640) publicRegs = some savedRegs := by decide +kernel
  have countFlow : publicPath [countLoad] savedRegs = some loadedRegs := by decide +kernel
  have gateFlow : publicPath blockGate publicRegs = some gatedRegs := by decide +kernel
  have statusFlow : publicPath [statusWrite] publicRegs = some positionedRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, views, saveCount⟩ := borrowedSegment_matchedPublic_count sPlacement.entry tPlacement.entry
    sRights tRights (by decide +kernel) (by decide +kernel) blockSave_decode savedFlow initial
  obtain ⟨_, countS, countT, known, countCount⟩ := borrowedSegment_matchedPublic_count sPlacement.count tPlacement.count
    (sRights.preserved saveS.permissions) (tRights.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) count_decode countFlow views
  have compared : PublicFlow publicRegs (counted s) (counted t) := by
    refine ⟨known.pc, ?_⟩
    intro r included
    by_cases loaded : r = 12#5
    · subst r
      exact count
    · have rest : ∀ i : Reg, i ∈ publicRegs → i ≠ 12#5 → i ∈ loadedRegs := by decide +kernel
      exact known.regs r (rest r included loaded)
  have takenS := saveS.append countS
  have takenT := saveT.append countT
  obtain ⟨_, gateS, gateT, guard, gateCount⟩ := borrowedSegment_matchedPublic_count sPlacement.gate tPlacement.gate
    (sRights.preserved takenS.permissions) (tRights.preserved takenT.permissions)
    (by decide +kernel) (by decide +kernel) blockGate_decode gateFlow compared
  have beforeS := takenS.append gateS
  have beforeT := takenT.append gateT
  have same : PublicFlow publicRegs (gated s) (gated t) := by
    have retain : ∀ r : Reg, r ∈ publicRegs → r ∈ gatedRegs := by decide +kernel
    exact ⟨guard.pc, fun r h => guard.regs r (retain r h)⟩
  obtain ⟨_, loopS, loopT, result, loopCount⟩ := runBlocks_sailTracePublic left right lengths
    sPlacement.body tPlacement.body sInputs tInputs
    (sRights.preserved beforeS.permissions) (tRights.preserved beforeT.permissions) same
  have readyS := beforeS.append loopS
  have readyT := beforeT.append loopT
  obtain ⟨_, statusS, statusT, finalPublic, statusCount⟩ := borrowedSegment_matchedPublic_count
    sPlacement.status tPlacement.status (sRights.preserved readyS.permissions)
    (tRights.preserved readyT.permissions) (by decide +kernel) (by decide +kernel)
    status_decode statusFlow result
  have endS := readyS.append statusS
  have endT := readyT.append statusT
  have matched : observePolyCode (wideLeave 640) (positioned s left.length) =
      observePolyCode (wideLeave 640) (positioned t right.length) := by
    rw [show wideLeave 640 = returnPrefix ++ [scalar .ret 2] by decide +kernel]
    have retain : ∀ r : Reg, r ∈ [0, 2] → r ∈ positionedRegs := by decide +kernel
    exact scalarReturn_observedPublic ⟨finalPublic.pc, fun r seen => finalPublic.regs r (retain r seen)⟩ (by decide +kernel)
  have retireS := borrowedSegment_observed sPlacement.finish (by decide +kernel) (by decide +kernel)
    blockReturn_decode (sRights.preserved endS.permissions)
  have retireT := borrowedSegment_observed tPlacement.finish (by decide +kernel) (by decide +kernel)
    blockReturn_decode (tRights.preserved endT.permissions)
  refine ⟨_, endS.append retireS, endT.append (matched.symm ▸ retireT), ?_⟩
  simp only [List.length_append, saveCount, countCount, gateCount, statusCount, observePolyCode_length, List.length_cons, List.length_nil]
  have bound : (wideEnter 640).length + 1 + blockGate.length + 1 + (wideLeave 640).length ≤ 64 := by
    decide +kernel
  omega

end Crypto.SHA512Blocks.RISCV64
