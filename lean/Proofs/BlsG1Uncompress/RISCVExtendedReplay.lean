import Proofs.BlsG1Uncompress.RISCVStandardMixedReplay
import Proofs.BlsG1Uncompress.RISCVSqrtStandardSetup
import Proofs.BlsG1Uncompress.RISCVSqrtStandardPair

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

/-- Wrapper and arithmetic execution, including the nested square-root child. -/
inductive ExtendedReplay (base : Addr) (polyChildren scalarChildren : List (List (Array UInt8) × Addr)) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : ExtendedReplay base polyChildren scalarChildren s [] s
  | mixed {s t u : CPU} {a b : List (List Access)}
      (front : StandardMixedReplay base polyChildren scalarChildren s a t)
      (tail : ExtendedReplay base polyChildren scalarChildren t b u) :
      ExtendedReplay base polyChildren scalarChildren s (a ++ b) u
  | sqrt {s t u : CPU} {a b : List (List Access)}
      (front : Crypto.BlsFpSqrt.RISCV64.Standard.Native (sqrtStandardTarget base) s a t)
      (tail : ExtendedReplay base polyChildren scalarChildren t b u) :
      ExtendedReplay base polyChildren scalarChildren s (a ++ b) u

theorem ExtendedReplay.append {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t u : CPU} {a b : List (List Access)}
    (front : ExtendedReplay base polyChildren scalarChildren s a t)
    (back : ExtendedReplay base polyChildren scalarChildren t b u) :
    ExtendedReplay base polyChildren scalarChildren s (a ++ b) u := by
  induction front with
  | nil => exact back
  | mixed run tail ih => simpa only [List.append_assoc] using ExtendedReplay.mixed run (ih back)
  | sqrt run tail ih => simpa only [List.append_assoc] using ExtendedReplay.sqrt run (ih back)

end Crypto.BlsG1Uncompress.RISCV64
