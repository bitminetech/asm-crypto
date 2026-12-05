import Models.BlsFpPowImage
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64Code

namespace Crypto.BlsFpPow.ARM64

open Crypto.Keccak256.ARM64 (decodeChunk)

theorem decoded : (arm64Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel

def flow (offset : Nat) (instruction : Arm64.Instr) : Option Crypto.HMACSHA256.Flow :=
  match instruction with
  | .dataProc2 .W64 .LSRV .. => some .next
  | _ => Crypto.Poly1305.ARM64.flow offset instruction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem checked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk (fun _ => 4) flow
      (-arm64MulDelta).toNat arm64Instructions (arm64CallSites.map (fun site => (site, 0))) 464 = true := by
  decide +kernel

end Crypto.BlsFpPow.ARM64
