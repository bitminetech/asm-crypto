import Models.Ed25519PublicKeyImage
import Models.SHA512SeedImage
import Models.SHA512InitImage
import Models.Curve25519SubImage
import Models.X25519AddImage
import Models.X25519MulImage
import Models.Ed25519FreezeImage

namespace Crypto.Ed25519.PublicKey

namespace X86_64

theorem field_add_image :
    Ed25519PublicKeyImage.X86_64.fe_add = X25519.Add.x86Instructions := by decide +kernel

theorem field_sub_image :
    Ed25519PublicKeyImage.X86_64.fe_sub = Curve25519Sub.X86_64.instructions := by decide +kernel

theorem field_mul_image :
    Ed25519PublicKeyImage.X86_64.fe_mul = X25519.Mul.X86_64.instructions := by decide +kernel

theorem field_freeze_image :
    Ed25519PublicKeyImage.X86_64.fe_freeze = Freeze.x86Instructions := by decide +kernel

theorem sha512_init_image :
    SHA512SeedImage.X86_64.init = SHA512.X86Code := by decide +kernel

end X86_64

namespace ARM64

theorem field_add_image :
    Ed25519PublicKeyImage.ARM64.fe_add = X25519.Add.arm64Instructions := by decide +kernel

theorem field_sub_image :
    Ed25519PublicKeyImage.ARM64.fe_sub = Curve25519Sub.ARM64.instructions := by decide +kernel

theorem field_mul_image :
    Ed25519PublicKeyImage.ARM64.fe_mul = X25519.Mul.ARM64.instructions := by decide +kernel

theorem field_freeze_image :
    Ed25519PublicKeyImage.ARM64.fe_freeze = Freeze.arm64Instructions := by decide +kernel

theorem sha512_init_image :
    SHA512SeedImage.ARM64.init = SHA512.ARM64Code := by decide +kernel

end ARM64

namespace RISCV64

theorem field_add_image :
    Ed25519PublicKeyImage.RISCV64.fe_add = X25519.Add.riscvInstructions := by decide +kernel

theorem field_sub_image :
    Ed25519PublicKeyImage.RISCV64.fe_sub = Curve25519Sub.RISCV64.instructions := by decide +kernel

theorem field_mul_image :
    Ed25519PublicKeyImage.RISCV64.fe_mul = X25519.Mul.RISCV64.instructions := by decide +kernel

theorem field_freeze_image :
    Ed25519PublicKeyImage.RISCV64.fe_freeze = Freeze.riscvInstructions := by decide +kernel

theorem sha512_init_image :
    SHA512SeedImage.RISCV64.init = SHA512.RISCV64Code := by decide +kernel

end RISCV64

end Crypto.Ed25519.PublicKey
