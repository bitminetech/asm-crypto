import Proofs.P256Verify.Sites
import Proofs.P256Verify.X86Replay

namespace Crypto.P256.Verify.X86_64
open X86
open VerifyImage.X86_64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination : Child → BitVec 64
  | .lift => 1136
  | .multiply => 1648
  | .affine => 4944
  | .product => 5376
  | .addition => 2160
  | .power => 5104

def site (i : Fin 13) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (i : Fin 13) : Instr :=
  ⟨.call (.rel (destination (operation i) - BitVec.ofNat 64 (site i) - 5#64)),5⟩

theorem transfer_checked : ∀ i : Fin 13,
    checkFragment (site i) [transfer i] = true := by
  decide +kernel

end Crypto.P256.Verify.X86_64
