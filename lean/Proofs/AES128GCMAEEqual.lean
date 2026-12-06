import Proofs.AES128GCMAE.ARMEqual
import Proofs.AES128GCMAE.X86Equal
import Proofs.AES128GCMAE.RISCVEqual

namespace Crypto.AES128GCMAE.ARM64.aes128_gcm_ae

abbrev requirements := Crypto.AES128GCMAE.ARM64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAE.ARM64.equal

end Crypto.AES128GCMAE.ARM64.aes128_gcm_ae

namespace Crypto.AES128GCMAE.X86_64.aes128_gcm_ae

abbrev requirements := Crypto.AES128GCMAE.X86_64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAE.X86_64.equal

end Crypto.AES128GCMAE.X86_64.aes128_gcm_ae

namespace Crypto.AES128GCMAE.RISCV64.aes128_gcm_ae

abbrev requirements := Crypto.AES128GCMAE.RISCV64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAE.RISCV64.equal

end Crypto.AES128GCMAE.RISCV64.aes128_gcm_ae
