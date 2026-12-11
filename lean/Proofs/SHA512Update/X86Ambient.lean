import Proofs.SHA512Update.X86Caller
import Proofs.SHA512Update.X86FocusedReplay

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedSchedule Routine)

theorem native_schedule {root rights s out events} {scope : BorrowScope}
    (path : UpdateReplay root rights s events out) (permissions : ScopedAuthority scope rights)
    (code : ∀ (routine : UpdateRoutine) j, j < routine.routine.width →
      scope.protected (routine.routine.address root + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (actual : Mem)
    (held : KeepsBorrowed scope s.mem.read actual.read) :
    ∃ memory, LinkedSchedule root rights env tick {s with mem := actual} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → memory.read p = actual.read p) := by
  obtain ⟨mem, steps, cells⟩ := path.scheduled permissions code env tick actual held
  refine ⟨mem, steps, cells, ?_⟩
  intro p shared outside
  have stable := path.linked.keepsReadOnly p (fun w => outside (permissions.write p w))
  exact (cells p (.inl shared)).trans (stable.trans (held p (.inl shared)).symm)

end Crypto.SHA512Update.X86_64
