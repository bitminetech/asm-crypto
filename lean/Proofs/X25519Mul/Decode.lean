import Models.X25519MulImage
import Proofs.Poly1305.X86Code
import Proofs.Poly1305.RISCV64Code

namespace Crypto.X25519.Mul

set_option maxRecDepth 32768 in
theorem x86_decoded :
    X86_64.instructions.all (fun bytes => (Crypto.Poly1305.X86_64.decodeChunk bytes).any
      fun op => op.len == bytes.size) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem rv_decoded :
    RISCV64.instructions.all (fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any
      fun op => op.width == bytes.size) = true := by decide +kernel

end Crypto.X25519.Mul
