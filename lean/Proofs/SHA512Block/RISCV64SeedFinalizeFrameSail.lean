import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedFinalizeResult
import Proofs.SHA512Block.RISCV64SeedFinalFrameDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

def seedFinalizeBeforeReturn (s : CPU) :=
  execute seedFinalizeStatus (seedFinalBody (seedFinalizeEntered s))

def seedFinalizeReturned (s : CPU) :=
  execute (callerLeave 0) (seedFinalizeBeforeReturn s)

structure SeedFinalizeCallPlacement (s : CPU) where
  enter : Part seedFinalizeFrameImage (callerEnter 0) s
  body : SeedFinalizePlacement (seedFinalizeEntered s)
  status : Part seedFinalizeStatusImage seedFinalizeStatus (seedFinalBody (seedFinalizeEntered s))
  leave : Part seedFinalizeReturnImage (callerLeave 0) (seedFinalizeBeforeReturn s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalizeCall_sail (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed)
    (place : SeedFinalizeCallPlacement s) :
    SeedPhase s (seedFinalizeReturned s) :=
  (SeedPhase.segment place.enter seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode).trans
    ((seedFinalBody_sail _ seed (seedCompressor_ready _ seed inv) place.body).trans
    ((SeedPhase.segment place.status seedFinalize_status_checked.1 seedFinalize_status_checked.2 seedFinalizeStatus_decode).trans
    (SeedPhase.segment place.leave seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode)))

set_option maxRecDepth 8192 in
theorem seedFinalizeCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed)
    (place : SeedFinalizeCallPlacement s) :
    ScopedSeedPhase scope s (seedFinalizeReturned s) :=
  (ScopedSeedPhase.segment place.enter seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode).trans
    ((seedFinalBody_borrowed _ seed (seedCompressor_ready _ seed inv) place.body).trans
    ((ScopedSeedPhase.segment place.status seedFinalize_status_checked.1 seedFinalize_status_checked.2 seedFinalizeStatus_decode).trans
    (ScopedSeedPhase.segment place.leave seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode)))

end Crypto.SHA512Block.RISCV64
