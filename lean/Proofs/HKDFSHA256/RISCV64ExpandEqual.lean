import Proofs.HKDFSHA256.RISCV64SailPlacedCalls
import Proofs.HKDFSHA256.RISCV64SailAcceptedOffsets

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.Baseline

namespace hkdf_expand

def requirements : Stateless.Requirements :=
  (expandPlacedSailTransfer (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)).specification.requirements

theorem equal : Stateless.Equal requirements :=
  placedSailEqual (fun _ _ board => Crypto.HKDFSHA256.RISCV64.certified_hkdf_decode board)

end hkdf_expand

end Crypto.HKDFSHA256.RISCV64
