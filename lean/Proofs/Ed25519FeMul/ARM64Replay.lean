import Proofs.Ed25519FeMul.ARM64Composition
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Ed25519.FeMul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage fragment_replay)
open Crypto.AES128CTR.ARM64 (nativeSaved)

def image (base : BitVec 64) : Arm64.Program := routineImage instructions base

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem image_decodes : checkStraightLine image 0 program = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (runDecoded program s) := by
  apply Crypto.AES128CTR.ARM64.decoded_register_frame
  decide +kernel

set_option maxRecDepth 32768 in
theorem native_trace {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem)
    (ops : Crypto.X25519.Add.ARM64.Operands (runDecoded argumentPermutation s))
    (align : (runDecoded argumentPermutation s).spAligned = true)
    (stack : Crypto.X25519.Mul.ARM64.StackRead (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s)) ∧
      Crypto.X25519.Mul.ARM64.StackWrite (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s))) :
    ∃ events, Replay (image base) s program events (runDecoded program s) := by
  apply fragment_replay image_decodes (by simpa using pc) loaded
  exact (serial_result s ops align stack).2.2.2.1.trans live

end Crypto.Ed25519.FeMul.ARM64
