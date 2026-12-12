import Proofs.Poly1305.ARM64Replay

namespace Crypto.ARM64

open Crypto.Poly1305.ARM64 (routineImage decodeAt)

theorem declared_instruction (bytes : List (Array UInt8)) (base pc : BitVec 64) (offset : Nat) (op : Arm64.Instr)
    (relative : (pc - base).toNat = offset) (decoded : decodeAt (routineImage bytes) offset = some op) :
    (routineImage bytes base).fetch pc = some op := by
  change (((routineImage bytes base).readWordOff (pc - base).toNat).bind Arm64.decode) = _
  rw [relative]
  exact decoded

end Crypto.ARM64
