import Proofs.HMACSHA256.RISCV64SailPlacedCalls
import Proofs.HKDFSHA256.RISCV64SailAcceptedOffsets

namespace Crypto.HMACSHA256.RISCV64

open Crypto.Baseline

namespace hmac_sha256

def requirements : Stateless.Requirements :=
  (entryPlacedSailTransfer (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)).specification.requirements

theorem equal : Stateless.Equal requirements :=
  placedSailEqual (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)

end hmac_sha256

namespace hmac_key

def requirements : Stateless.Requirements :=
  (keyPlacedSailTransfer (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)).specification.requirements

theorem equal : Stateless.Equal requirements :=
  placedSailEqual (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)

end hmac_key

namespace hmac_finish

def requirements : Stateless.Requirements :=
  (finishPlacedSailTransfer (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)).specification.requirements

theorem equal : Stateless.Equal requirements :=
  placedSailEqual (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)

end hmac_finish

end Crypto.HMACSHA256.RISCV64
