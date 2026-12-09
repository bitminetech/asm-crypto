import Proofs.BlsFpNeg.ARM64StandardActual
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFpNeg.ARM64.Standard.Actual
open Crypto.BlsFpNeg
open Crypto.BlsFpNeg.ARM64.Standard (entryMoves)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage fragment_replay)
open Crypto.AES128CTR.ARM64 (nativeSaved)

def image (base : BitVec 64) : Arm64.Program :=
  routineImage Crypto.BlsFpNeg.StandardImage.arm64Instructions base

set_option maxRecDepth 8192 in
theorem image_decodes : checkStraightLine image 0 fullCode = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (runDecoded fullCode s) := by
  apply Crypto.AES128CTR.ARM64.decoded_register_frame
  decide +kernel

theorem native_trace {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (ops : Operands (runDecoded entryMoves s))
    (valid : (readWords s.mem (s.readReg64 .x0)).value < modulus) :
    ∃ events, Replay (image base) s fullCode events (runDecoded fullCode s) := by
  apply fragment_replay image_decodes (by simpa using pc) loaded
  exact (entry_serial s ops valid).2.2.2.1.trans live

#print axioms native_trace
#print axioms frame
end Crypto.BlsFpNeg.ARM64.Standard.Actual
