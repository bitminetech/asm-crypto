import Proofs.Ed25519ScalarAdd.ARM64Ambient
import Proofs.Ed25519ScalarAdd.X86Ambient
import Proofs.Ed25519ScalarAdd.RISCV64Ambient
import Proofs.Ed25519ScalarAdd.RFCRecord
import Proofs.Secp256k1ModAdd

/- Both linked leaves use the same instructions, 104-byte modulus layout
   and P-256 reference. Each archive is checked independently. -/

namespace Crypto.P256.ModAdd.ARM64.Standard.p256_mod_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add.equal

end Crypto.P256.ModAdd.ARM64.Standard.p256_mod_add

namespace Crypto.P256.ModAdd.X86_64.Standard.p256_mod_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModAdd.X86_64.secp256k1_mod_add.equal

end Crypto.P256.ModAdd.X86_64.Standard.p256_mod_add

namespace Crypto.P256.ModAdd.RISCV64.Standard.p256_mod_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModAdd.RISCV64.secp256k1_mod_add.equal

end Crypto.P256.ModAdd.RISCV64.Standard.p256_mod_add
