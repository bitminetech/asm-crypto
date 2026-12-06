import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort

/-- Placement and grants for a measured contiguous fragment of the compressor. -/
structure SegmentAccess (image : List (Array UInt8)) (code : List Op) (s out : CPU) where
  imageBytes : loaded image s.pc s
  executable : CodeGrants image s.pc s
  grants : DataGrants code s
  placement : ChunkCodePlacement image s.pc s.mem
  dataRAM : ∀ events, Replay image s.pc s code events out →
    ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2

end Crypto.SHA512Block.RISCV64
