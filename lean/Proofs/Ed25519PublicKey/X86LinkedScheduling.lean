import Proofs.Ed25519PublicKey.X86LinkedFrame
import Proofs.Ed25519PublicKey.X86LinkedEffects
import Proofs.Ed25519PublicKey.X86LinkedFetch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)

theorem LinkedReplay.scheduled {windows base authority s out events scope}
    (path : LinkedReplay windows base authority s events out) (rights : ScopedAuthority scope authority)
    (code : ∀ routine j, j < (routineExtent (x86Profile windows) routine).2 →
      scope.protected (imageBase windows base routine + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, LinkedSchedule windows base authority env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events routine fetched form granted rest ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have access := linkedAccess_entitled rights granted
    have reads : ReadsAgree data s.mem incoming := fun p hp => before p (access.1 p (.inr hp))
    obtain ⟨effect, _, serial, actual⟩ := form.effects.2 incoming reads
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, replay, retained⟩ := ih (tick + 1) _ after
    have decode := (routineFetch_overlay (routine := routine) before (code routine)).trans fetched
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    refine ⟨final, .step routine decode (form.withMemory incoming) granted safe ?_, retained⟩
    change LinkedSchedule windows base authority env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

end Crypto.Ed25519.PublicKey.X86_64
