import Proofs.BlsFpPow.RISCVStandardAuthority

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Replay loaded)

inductive Native (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : Native base s [] s
  | wrapper {s t out : CPU} {head tail : List (List Access)}
      (current : Serial base s head t) (rest : Native base t tail out) :
      Native base s (head ++ tail) out
  | product {s t out : CPU} {head tail : List (List Access)}
      (image : loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s)
      (placement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s.mem)
      (current : Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode head t)
      (rest : Native base t tail out) : Native base s (head ++ tail) out

def Native.ofWrapper {base : Addr} {s t : CPU} {events : List (List Access)}
    (wrap : Serial base s events t) : Native base s events t := by
  simpa only [List.append_nil] using Native.wrapper wrap (.done t)

theorem Native.append {base : Addr} {s t u : CPU} {head tail : List (List Access)}
    (first : Native base s head t) (rest : Native base t tail u) : Native base s (head ++ tail) u := by
  induction first with
  | done => exact rest
  | wrapper wrap _ ih => simpa only [List.append_assoc] using Native.wrapper wrap (ih rest)
  | product code placed block _ ih => simpa only [List.append_assoc] using Native.product code placed block (ih rest)

theorem Replay.keeps_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Replay bytes base s ops events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step cpu _ op _ _ _ _ _ ih => exact ih.trans (op.permissions cpu p)

theorem Native.perm {base : Addr} {s t : CPU} {events : List (List Access)} (path : Native base s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | done => rfl
  | wrapper run _ ih => exact ih.trans (run.keeps_permission p)
  | product _ _ run _ ih => exact ih.trans (Replay.keeps_perm run p)

theorem Native.borrowed {base : Addr} {s t : CPU} {events : List (List Access)} (path : Native base s events t)
    {scope : BorrowScope} (right : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction path with
  | done => simp
  | wrapper run _ ih =>
    intro e h
    rcases List.mem_append.mp h with front | back
    · exact run.borrowed right e front
    · exact ih (right.preserved run.keeps_permission) e back
  | product _ _ run _ ih =>
    intro e h
    rcases List.mem_append.mp h with front | back
    · exact run.borrowed_accesses right e front
    · exact ih (right.preserved (Replay.keeps_perm run)) e back

end Crypto.BlsFpPow.RISCV64.Standard
