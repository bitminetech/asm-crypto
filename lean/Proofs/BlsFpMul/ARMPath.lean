import Proofs.BlsFpMul.ARMAuthority
namespace Crypto.BlsFpMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

set_option maxRecDepth 20000 in
theorem stepCount : code.length = 451 := by decide +kernel

theorem allowedCode : code.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted image_decodes

theorem pathOfRun {base : Address} (c : Invocation base)
    (running : (run c.cpu).status = .Running) :
    ∃ events, Replay (image base) c.cpu code events (run c.cpu) := by
  exact Crypto.Poly1305.ARM64.fragment_replay (bytes := arm64Instructions) (off := 0)
    image_decodes (by simpa using c.pc) c.codeLoaded running

end Crypto.BlsFpMul.ARM64
