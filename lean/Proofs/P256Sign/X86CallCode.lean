import Proofs.P256Sign.Sites
import Proofs.P256Sign.X86Grants

namespace Crypto.P256.Sign.X86_64
open X86
open SignImage.X86_64 (callSites instructions)

set_option maxRecDepth 85000
set_option maxHeartbeats 120000000

def destination (os : SignImage.X86_64.System) : Child → BitVec 64
  | .mac => match os with | .linux => -22624#64 | .windows => -3840#64 | .macos => -1856#64
  | .multiply => 3888
  | .affine => 7184
  | .product => 7616
  | .sum => 8592
  | .power => 7344

def site (i : Fin 16) : Nat := callSites[i.val]'(by exact i.isLt)

def transfer (os : SignImage.X86_64.System) (i : Fin 16) : Instr :=
  ⟨.call (.rel (destination os (armX86Operation i) - BitVec.ofNat 64 (site i) - 5#64)),5⟩

theorem transfer_checked (os) : ∀ i : Fin 16,
    checkFragment os (site i) [transfer os i] = true := by
  cases os <;> decide +kernel

end Crypto.P256.Sign.X86_64
