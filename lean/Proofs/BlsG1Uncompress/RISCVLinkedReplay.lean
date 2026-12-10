import Proofs.BlsG1Uncompress.RISCVStatusReplay
import Proofs.Poly1305.RISCV64Replay
import Proofs.ModularAdd.RISCVReplay

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op)

/-- Linked native execution may step either the wrapper or an explicitly listed child image. -/
inductive LinkedReplay (base : Addr) (children : List (List (Array UInt8) × Addr)) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : LinkedReplay base children s [] s
  | wrapper {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : LinkedReplay base children (op.step s) events t) :
      LinkedReplay base children s (op.accesses s :: events) t
  | child {s t : CPU} {op : Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
      {bytes : List (Array UInt8)} {addr : Addr}
      (member : (bytes, addr) ∈ children)
      (fetched : Crypto.Poly1305.RISCV64.fetch bytes addr s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : LinkedReplay base children (op.step s) events t) :
      LinkedReplay base children s (op.accesses s :: events) t

theorem LinkedReplay.append {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t u : CPU} {a b : List (List Access)}
    (front : LinkedReplay base children s a t) (back : LinkedReplay base children t b u) :
    LinkedReplay base children s (a ++ b) u := by
  induction front with
  | nil => exact back
  | wrapper fetched grants _ ih => exact .wrapper fetched grants (ih back)
  | child member fetched grants _ ih => exact .child member fetched grants (ih back)

theorem Replay.linked {base : Addr} {children : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : Replay base s events t) :
    LinkedReplay base children s events t := by
  induction run with
  | nil => exact .nil _
  | step fetched grants _ ih => exact .wrapper fetched grants ih

theorem child_linked {base addr : Addr} {children : List (List (Array UInt8) × Addr)}
    {bytes : List (Array UInt8)} {s t : CPU} {code : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (member : (bytes, addr) ∈ children)
    (run : Crypto.Poly1305.RISCV64.Replay bytes addr s code events t) :
    LinkedReplay base children s events t := by
  induction run with
  | nil => exact .nil _
  | step fetched grants _ ih => exact .child member fetched grants ih

/-- The wrapper replay uses the shared linked-scalar scheduler's exact fetch semantics. -/
theorem Replay.shared {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay base s events t) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base s events t := by
  induction run with
  | nil => exact .nil _
  | step fetched grants _ ih =>
    apply Crypto.P256.ModAdd.RISCV64.Linked.Replay.step _ grants ih
    exact fetched

theorem poly_replay_length {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) :
    events.length = ops.length := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (· + 1) ih

end Crypto.BlsG1Uncompress.RISCV64
