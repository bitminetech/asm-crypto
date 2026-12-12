import Proofs.Ed25519Hash.X86Wrapper
import Proofs.SHA512Blocks.X86OrdinaryLinkedAuthority

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)
open Crypto.SHA512Block.X86_64 (LinkedForm MachineSeedReplay seedDecode seedCall seedCallAccess MachineSeedCallView)
open Crypto.SHA512Blocks.X86_64.Caller (Routine routineFetch AuthorityFlows)
open Crypto.Keccak256 (byteLength)

def fetch (profile : LinkProfile) (base : Val) (r : Option Routine) (s : Cpu) : Option Instr :=
  match r with
  | none => Crypto.X86_64.FieldReplay.fetch seedDecode ((image profile).toList) base s
  | some child => routineFetch (base + shaBaseOffset profile) child s

def ownedCode (profile : LinkProfile) (base : Val) (scope : BorrowScope) : Option Routine → Prop
  | none => ∀ j < byteLength ((image profile).toList), scope.protected (base + BitVec.ofNat 64 j)
  | some child => ∀ j < child.width,
      scope.protected (child.address (base + shaBaseOffset profile) + BitVec.ofNat 64 j)

theorem fetch_overlay {profile base r s m scope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ownedCode profile base scope r) :
    fetch profile base r {s with mem := m} = fetch profile base r s := by
  cases r with
  | none => exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned
  | some child =>
    cases child <;> exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned

inductive Replay (profile : LinkProfile) (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay profile base authority s [] s
  | step {s out i data events} (r : Option Routine) :
    fetch profile base r s = some i → LinkedForm s i data → PermittedAccesses authority s i data →
    Replay profile base authority (step i s) events out →
    Replay profile base authority s ((s.rip, i, data) :: events) out

theorem Replay.append {profile base authority s t out first second}
    (front : Replay profile base authority s first t)
    (back : Replay profile base authority t second out) :
    Replay profile base authority s (first ++ second) out := by
  induction front with
  | nil => exact back
  | step r fetched form access tail ih => exact .step r fetched form access (ih back)

theorem Replay.fromLocal {profile base authority s code events out}
    (path : MachineSeedReplay seedDecode ((image profile).toList) base authority s code events out) :
    Replay profile base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live loaded form observed grant tail ih =>
    exact .step none loaded (.scalar live form observed) grant ih

theorem Replay.call {profile base authority s disp}
    (view : MachineSeedCallView seedDecode (image profile).toList base authority s (X86.step (seedCall disp) s) disp) :
    Replay profile base authority s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) :=
  .step none view.fetched (.direct disp view.live) view.grant (.nil _)

theorem Replay.fromSHA {profile base shaAuth authority s events out}
    (path : Crypto.SHA512Blocks.X86_64.Caller.LinkedReplay (base + shaBaseOffset profile) shaAuth s events out)
    (flows : AuthorityFlows shaAuth authority) :
    Replay profile base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step r fetched form grant tail ih => exact .step (some r) fetched form (flows.grants grant) ih

theorem Replay.platform {profile base authority s t events}
    (path : Replay profile base authority s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | step _ _ form _ _ later => exact later.trans form.effects.1

private theorem entitled {scope authority s i data}
    (rights : ScopedAuthority scope authority) (granted : PermittedAccesses authority s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
    (fun a seen p h => (granted.2 a seen p h).2)

theorem Replay.borrowed {profile base authority s out events scope}
    (path : Replay profile base authority s events out) (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ granted _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact entitled rights granted
    · exact ih e later

theorem Replay.frame {profile base authority s t events}
    (path : Replay profile base authority s events t) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events r fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserved : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (footprint p hit))
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans preserved

inductive Schedule (profile : LinkProfile) (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule profile base authority env tick s [] s
  | step {tick s out i data events} (r : Option Routine) :
    fetch profile base r {s with mem := env.memory tick s} = some i →
    LinkedForm {s with mem := env.memory tick s} i data →
    PermittedAccesses authority s i data →
    ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
    Schedule profile base authority env (tick + 1) (step i {s with mem := env.memory tick s}) events out →
    Schedule profile base authority env tick s ((s.rip, i, data) :: events) out

theorem Schedule.widen {profile base a b scope} {env : Environment scope} {tick s events out}
    (path : Schedule profile base a env tick s events out) (flows : AuthorityFlows a b) :
    Schedule profile base b env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | step r fetched form grant noRace tail ih => exact .step r fetched form (flows.grants grant) noRace ih

theorem Replay.scheduled {profile base authority s out events scope}
    (path : Replay profile base authority s events out) (rights : ScopedAuthority scope authority)
    (code : ∀ r, ownedCode profile base scope r)
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, Schedule profile base authority env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events r fetched form granted rest ih =>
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
    have decode := (fetch_overlay before (code r)).trans fetched
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    refine ⟨final, .step r decode (form.withMemory incoming) granted safe ?_, retained⟩
    change Schedule profile base authority env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

end Crypto.Ed25519.Hash.X86_64
