import Proofs.BlsFpMul.ARMStandardFacts
namespace Crypto.BlsFpMul.ARM64.StandardCall

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

set_option maxRecDepth 20000 in
theorem stepCount : stagedCode.length = 456 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem image_decodes : checkStraightLine StandardPublic.program 0 stagedCode = true := by
  decide +kernel

theorem allowedCode : stagedCode.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted image_decodes

set_option maxRecDepth 24000 in
theorem pathOfCall {base : Address} (c : Call base)
    (running : (run c.cpu).status = .Running) :
    ∃ events, Replay (StandardPublic.program base) c.cpu stagedCode events (run c.cpu) := by
  exact Crypto.Poly1305.ARM64.fragment_replay (bytes := Standard.arm64Instructions) (off := 0)
    image_decodes (by simpa using c.pc) c.codeLoaded running


theorem pathOfRun {base : Address} (c : Invocation base)
    (running : (run c.cpu).status = .Running) :
    ∃ events, Replay (StandardPublic.program base) c.cpu stagedCode events (run c.cpu) :=
  pathOfCall c.toCall running

end Crypto.BlsFpMul.ARM64.StandardCall
