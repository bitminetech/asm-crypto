import Proofs.BlsG1Uncompress.RISCVLinkedFrame

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

/-- Native execution through the wrapper, Poly fragments, and scalar children. -/
inductive StandardMixedReplay (base : Addr) (polyChildren scalarChildren : List (List (Array UInt8) × Addr)) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : StandardMixedReplay base polyChildren scalarChildren s [] s
  | poly {s t u : CPU} {a b : List (List Access)}
      (front : LinkedReplay base polyChildren s a t)
      (tail : StandardMixedReplay base polyChildren scalarChildren t b u) :
      StandardMixedReplay base polyChildren scalarChildren s (a ++ b) u
  | scalar {s t u : CPU} {a b : List (List Access)}
      {bytes : List (Array UInt8)} {addr : Addr}
      (member : (bytes, addr) ∈ scalarChildren)
      (front : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr s a t)
      (tail : StandardMixedReplay base polyChildren scalarChildren t b u) :
      StandardMixedReplay base polyChildren scalarChildren s (a ++ b) u

theorem StandardMixedReplay.append {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t u : CPU} {a b : List (List Access)}
    (front : StandardMixedReplay base polyChildren scalarChildren s a t)
    (back : StandardMixedReplay base polyChildren scalarChildren t b u) :
    StandardMixedReplay base polyChildren scalarChildren s (a ++ b) u := by
  induction front with
  | nil => exact back
  | poly run tail ih => simpa only [List.append_assoc] using StandardMixedReplay.poly run (ih back)
  | scalar member run tail ih => simpa only [List.append_assoc] using StandardMixedReplay.scalar member run (ih back)

end Crypto.BlsG1Uncompress.RISCV64
