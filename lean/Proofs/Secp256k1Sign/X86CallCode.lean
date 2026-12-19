import Proofs.Secp256k1Sign.Sites
import Proofs.Secp256k1Sign.X86Grants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open SignImage.X86_64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination (os : SignImage.X86_64.System) : Child → BitVec 64
  | .mac => match os with | .linux => -8544#64 | .windows => -14240#64 | .macos => -2048#64
  | .multiply => 4048
  | .affine => 6784
  | .product => 7216
  | .sum => 8192
  | .power => 6944

def site (i : Fin 16) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (os : SignImage.X86_64.System) (i : Fin 16) : Instr :=
  ⟨.call (.rel (destination os (armX86Operation i) - BitVec.ofNat 64 (site i) - 5#64)),5⟩

theorem transfer_checked (os) : ∀ i : Fin 16,
    checkFragment os (site i) [transfer os i] = true := by
  cases os <;> decide +kernel

end Crypto.Secp256k1.Sign.X86_64
