import Proofs.SHA512Block.ARM64SeedFinalReference
import Proofs.SHA512Block.ARM64SeedPadOutside

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

private theorem compressionArgs_thenBranch (s : Arm64.State) :
    runDecoded [compressionBL] (runDecoded compressionArgs s) = runDecoded seedCallCode s := rfl

private theorem blockEntry_isCall (s : Arm64.State) :
    finalBlockEntry s = runDecoded seedCallCode (finalPadLength s) :=
  compressionArgs_thenBranch (finalPadLength s)

private theorem initializedDigestMemory (s : Arm64.State) :
    (runDecoded digestInitialize s).mem = s.mem := rfl

private theorem statusKeepsMemory (s : Arm64.State) : (finalReturning s).mem = s.mem := rfl

private theorem padStack (s : Arm64.State) (place : SeedPadPlacement s) :
    (finalPadLength s).sp = s.sp := by
  let marked := markerRun s
  let padded := seedZeroPrefix marked 95
  have first := seedMarker_effect s place.marker
  have loop := seedZeroPrefix_effect marked first.cursor place.zero 95 (by decide)
  have finish := zeroTest_effect padded ⟨128, by decide⟩ loop.cursor
  have skip := seedSkip_effect (finalPadRun s) (padControl s place).count
  exact (seedLength_effect (finalPadSkipped s) place.length).stack.trans
    (skip.stack.trans (finish.stack.trans (loop.stack.trans first.stack)))

attribute [local irreducible] finalStarted oneBlockReturn emitDigest finalPadLength finalBlockEntry finalBlockReturned

set_option maxRecDepth 8192 in
theorem finalEmit_keepsOutside (s : Arm64.State) (grant : DigestOutputGrant (finalEmitStart s))
    (p : Word) (apart : 64 ≤ (p - (finalEmitStart s).readReg64 .x20).toNat) :
    (finalEmitted s).mem.cells p = (finalBlockReturned s).mem.cells p := by
  let emit := finalEmitStart s
  have init : emit.mem = (finalBlockReturned s).mem := initializedDigestMemory (finalBlockReturned s)
  have written : (finalEmitted s).mem = Crypto.HMACSHA256.ARM64.writeWords emit.mem
      (emit.readReg64 .x20) (serializedWord emit) 8 := (emitDigest_effect emit grant 8 (by decide)).memory
  rw [written, writeWords_outside _ _ _ 8 _ apart]
  exact congrArg (fun m : Arm64.Memory => m.cells p) init

private theorem blockEntry_view (s : Arm64.State) :
    SeedCallView (finalPadLength s) (finalBlockEntry s) :=
  Eq.mpr (congrArg (SeedCallView (finalPadLength s)) (blockEntry_isCall s))
    (seedCall_effect (finalPadLength s))

private theorem blockDeparture_keepsOutside (block : Arm64.State) (input : OneBlockInput block)
    (p : Word) (stack : 640 ≤ (p - (block.sp - 640#64)).toNat)
    (hash : 64 ≤ (p - hashAddress block).toNat) :
    (oneBlockReturn block).mem.cells p = block.mem.cells p :=
  (runOneBlock_result block input).outside p stack hash

private theorem blockBeforePointers (s : Arm64.State) (pad : SeedPadPlacement s) :
    let block := finalBlockEntry s
    block.sp = s.sp ∧ hashAddress block = s.readReg64 .x19 :=
  ⟨(blockEntry_view s).stack.trans (padStack s pad),
    (blockEntry_view s).context.trans (finalPadLength_pointers s pad).1⟩

private theorem blockDeparture_withPointers (block : Arm64.State) (input : OneBlockInput block)
    (p sp ctx : Word) (stackPtr : block.sp = sp) (ctxPtr : hashAddress block = ctx)
    (space : 640 ≤ (p - (sp - 640#64)).toNat) (hash : 64 ≤ (p - ctx).toNat) :
    (oneBlockReturn block).mem.cells p = block.mem.cells p := by
  subst sp ctx
  exact blockDeparture_keepsOutside block input p space hash

private theorem blockReturn_shape (s : Arm64.State) :
    finalBlockReturned s = oneBlockReturn (finalBlockEntry s) := by
  unfold finalBlockReturned
  rfl

private theorem blockReturn_keepsOutside (s : Arm64.State) (pad : SeedPadPlacement s)
    (input : OneBlockInput (finalBlockEntry s)) (p : Word)
    (space : 640 ≤ (p - (s.sp - 640#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x19).toNat) :
    (finalBlockReturned s).mem.cells p = (finalBlockEntry s).mem.cells p := by
  have ptr := blockBeforePointers s pad
  have actual : (oneBlockReturn (finalBlockEntry s)).mem.cells p = (finalBlockEntry s).mem.cells p :=
    blockDeparture_withPointers (finalBlockEntry s) input p s.sp (s.readReg64 .x19) ptr.1 ptr.2 space hash
  exact (congrArg (fun st : Arm64.State => st.mem.cells p) (blockReturn_shape s)).trans actual

set_option maxRecDepth 8192 in
theorem finalCompression_keepsOutside {base : Word} (s : Arm64.State) (place : FinalBodyPlacement base s)
    (p : Word) (space : 640 ≤ (p - (s.sp - 640#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x19).toNat) (buffer : 128 ≤ (p - s.readReg64 .x21).toNat) :
    (finalBlockReturned s).mem.cells p = s.mem.cells p :=
  (blockReturn_keepsOutside s place.padding place.words p space hash).trans
    ((congrArg (fun m : Arm64.Memory => m.cells p) (blockEntry_view s).memory).trans
      (seedPad_keepsOutside s place.padding p buffer))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem seedFinal_keepsOutside {base s} (place : SeedFinalPlacement base s) (p : Word)
    (savedFrame : 96 ≤ (p - (s.sp - 96#64)).toNat)
    (blockFrame : 640 ≤ (p - (s.sp - 96#64 - 640#64)).toNat)
    (hash : 64 ≤ (p - s.readReg64 .x0).toNat)
    (buffer : 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat)
    (output : 64 ≤ (p - s.readReg64 .x1).toNat) :
    (seedFinalReturned s).mem.cells p = s.mem.cells p := by
  let t := finalStarted s
  let done := finalEmitted t
  have frame := seedFrame_enter .finalize s place.prologue
  have args := finalArgs_effect (finalSaved s)
  have start := finalStart_effect s place.prologue
  have mem : t.mem = frameMem s 96#64 := by
    unfold t finalStarted
    exact args.memory.trans frame.memory
  have initKept : t.mem.cells p = s.mem.cells p := by
    rw [mem]
    exact writeWords_outside _ _ _ 12 _ savedFrame
  have liveStack : t.sp = s.sp - 96#64 := by
    unfold t finalStarted
    exact args.stack.trans (by simpa only [SeedRoutine.locals, BitVec.sub_zero] using frame.stack)
  have coreKept := finalCompression_keepsOutside t place.body p (by rw [liveStack]; exact blockFrame)
    (by rw [start.1]; exact hash) (by rw [start.2.2]; exact buffer)
  have emitKept := finalEmit_keepsOutside t place.body.digest p
    (by rw [(finalEmitStart_pointers t place.body.padding place.body.words).2, start.2.1]; exact output)

  have restore := seedFrame_leave .finalize s (finalReturning done) place.epilogue
  have epilogue : (seedFinalReturned s).mem = done.mem := restore.memory.trans (statusKeepsMemory done)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) epilogue).trans
    (emitKept.trans (coreKept.trans initKept))

end Crypto.SHA512Block.ARM64
