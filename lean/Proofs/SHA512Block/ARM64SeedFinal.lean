import Proofs.SHA512Block.ARM64SeedFinalFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)

def seedFinalReturned (s : Arm64.State) := finalReturned (finalEmitted (finalStarted s))

structure SeedFinalPlacement (base : Word) (s : Arm64.State) : Prop where
  prologue : SeedFrameGrants s
  body : FinalBodyPlacement base (finalStarted s)
  epilogue : SeedFrameReturn .finalize s (finalReturning (finalEmitted (finalStarted s)))

structure SeedFinalPath (base : Word) (s : Arm64.State) : Prop where
  before : FinalPath base s (finalCallSite (finalStarted s))
  call : Replay (seedFinalProgram base) (finalCallSite (finalStarted s)) [compressionBL]
    [instructionObservation compressionBL (finalCallSite (finalStarted s))] (finalBlockEntry (finalStarted s))
  compression : BlockPath (base + 240#64) (finalBlockEntry (finalStarted s)) (finalBlockReturned (finalStarted s))
  after : FinalPath base (finalBlockReturned (finalStarted s)) (seedFinalReturned s)
  abi : SeedFrameRestored s (finalReturning (finalEmitted (finalStarted s))) (seedFinalReturned s)

attribute [local irreducible] emitDigest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedFinal_replays (base : Word) (s : Arm64.State) (placement : SeedFinalPlacement base s)
    (entry : s.pc = base) (code : (seedFinalProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) : SeedFinalPath base s := by
  obtain ⟨start, pc, started⟩ := finalStart_replays base s placement.prologue entry code live
  obtain ⟨front, call, block, emitted, endPC, kept⟩ := finalBody_replays base (finalStarted s) placement.body
    pc (start.keepCode code) started
  obtain ⟨finish, abi⟩ := finalReturn_replays base s _ placement.epilogue endPC kept live
  exact ⟨start.trans front, call, block, emitted.trans finish, abi⟩

end Crypto.SHA512Block.ARM64
