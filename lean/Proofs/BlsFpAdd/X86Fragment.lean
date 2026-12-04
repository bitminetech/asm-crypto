import Proofs.BlsFpAdd.X86Serial
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFpAdd.X86_64

theorem checked : Crypto.P256.ModAdd.X86_64.checkFragment x86Instructions 0 code = true := by decide +kernel

end Crypto.BlsFpAdd.X86_64
