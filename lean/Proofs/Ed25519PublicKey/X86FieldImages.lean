import Models.Ed25519PublicKeyImage
import Models.X25519AddImage
import Models.Curve25519SubImage
import Models.X25519MulImage
import Models.Ed25519FreezeImage

namespace Crypto.Ed25519.PublicKey.X86_64

set_option maxRecDepth 8192 in
theorem fieldImages_checked :
    Ed25519PublicKeyImage.X86_64.fe_add = Crypto.X25519.Add.x86Instructions ∧
    Ed25519PublicKeyImage.X86_64.fe_sub = Crypto.Curve25519Sub.X86_64.instructions ∧
    Ed25519PublicKeyImage.X86_64.fe_mul = Crypto.X25519.Mul.X86_64.instructions ∧
    Ed25519PublicKeyImage.X86_64.fe_freeze = Crypto.Ed25519.Freeze.x86Instructions := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
