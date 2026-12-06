import Proofs.Ed25519PublicKey.X86LinkedEffects
import Proofs.Ed25519PublicKey.X86LinkedFetch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)

private theorem entitled {scope authority s i data}
    (rights : ScopedAuthority scope authority) (granted : PermittedAccesses authority s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
    (fun a seen p h => (granted.2 a seen p h).2)

theorem LinkedReplay.platform {windows base authority s t events}
    (path : LinkedReplay windows base authority s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | step _ _ form _ _ later => exact later.trans form.effects.1

theorem LinkedReplay.borrowed {windows base authority s out events scope}
    (path : LinkedReplay windows base authority s events out) (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ granted _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact entitled rights granted
    · exact ih e later

theorem LinkedReplay.frame {windows base authority s t events}
    (path : LinkedReplay windows base authority s events t) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events routine fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserved : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (footprint p hit))
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans preserved

inductive LinkedSchedule (windows : Bool) (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule windows base authority env tick s [] s
  | step {tick s out i data events} (routine : LinkedRoutine) :
    routineFetch windows base routine {s with mem := env.memory tick s} = some i →
    LinkedForm {s with mem := env.memory tick s} i data →
    PermittedAccesses authority s i data →
    ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
    LinkedSchedule windows base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out →
    LinkedSchedule windows base authority env tick s ((s.rip, i, data) :: events) out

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
    have access := entitled rights granted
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
