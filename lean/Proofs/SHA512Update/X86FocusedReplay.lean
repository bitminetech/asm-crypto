import Proofs.SHA512Blocks.X86OrdinaryUpdateTrace
import Proofs.SHA512Blocks.X86OrdinaryLinkedAuthority

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (authority snapshot)
open Crypto.SHA512Blocks.X86_64.Caller (Routine routineFetch AuthorityFlows LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.X86_64 (Event Environment ReadsAgree ReportedAccess platformState)
open Crypto.X86_64.FieldReplay (fetch Replay)

inductive UpdateRoutine where
  | update | blocks

def UpdateRoutine.routine : UpdateRoutine → Routine
  | .update => .update
  | .blocks => .blocks

/-- Replay whose fetches are confined to the update entry and its compressor. -/
inductive UpdateReplay (base : Val) (rights : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : UpdateReplay base rights s [] s
  | step {s out i data events} (routine : UpdateRoutine) :
    routineFetch base routine.routine s = some i → LinkedForm s i data →
    PermittedAccesses rights s i data →
    UpdateReplay base rights (X86.step i s) events out →
    UpdateReplay base rights s ((s.rip, i, data) :: events) out

def UpdatePath (base : Val) (rights : Authority) (s out : Cpu) : Prop :=
  ∃ events, UpdateReplay base rights s events out

theorem UpdateReplay.append {base rights s t out first second}
    (front : UpdateReplay base rights s first t) (back : UpdateReplay base rights t second out) :
    UpdateReplay base rights s (first ++ second) out := by
  induction front with
  | nil => exact back
  | step routine fetched form access _ ih => exact .step routine fetched form access (ih back)

theorem UpdatePath.trans {base rights s t out} (front : UpdatePath base rights s t)
    (back : UpdatePath base rights t out) : UpdatePath base rights s out := by
  obtain ⟨a, p⟩ := front
  obtain ⟨b, q⟩ := back
  exact ⟨a ++ b, p.append q⟩

theorem UpdateReplay.linked {base rights s out events}
    (path : UpdateReplay base rights s events out) :
    Crypto.SHA512Blocks.X86_64.Caller.LinkedReplay base rights s events out := by
  induction path with
  | nil => exact .nil _
  | step routine fetched form grant _ ih => exact .step routine.routine fetched form grant ih

theorem UpdateReplay.fromScalar {base rights decoder image address s out code events} {routine : UpdateRoutine}
    (decode : ∀ v, fetch decoder image address v = routineFetch base routine.routine v)
    (path : Replay decoder image address rights s code events out) :
    UpdateReplay base rights s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants _ ih =>
    rw [decode] at found
    exact .step routine found (.scalar live form observed) grants ih

theorem UpdateReplay.widen {base a b s out events}
    (path : UpdateReplay base a s events out) (flow : AuthorityFlows a b) :
    UpdateReplay base b s events out := by
  induction path with
  | nil => exact .nil _
  | step r fetched form grant _ ih => exact .step r fetched form (flow.grants grant) ih

theorem matchedFragment {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {code : List Instr}
    (decode : ∀ v, fetch decoder image address v = routineFetch base .update v)
    (left : MachineSeedAccess decoder image address a s code)
    (right : MachineSeedAccess decoder image address b t code)
    (same : blockObservation code s = blockObservation code t) :
    ∃ events, UpdateReplay base a s events (run code s) ∧
      UpdateReplay base b t events (run code t) ∧ events.length = code.length := by
  obtain ⟨_, p, q⟩ := seedReplay_matched left right same
  exact ⟨_, UpdateReplay.fromScalar (routine := .update) decode p,
    UpdateReplay.fromScalar (routine := .update) decode q, p.event_count⟩

theorem matchedCall {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {off : Nat} {disp : Val}
    (decode : ∀ v, fetch decoder image address v = routineFetch base .update v)
    (left : SeedCallPlacement image address a s off disp) (right : SeedCallPlacement image address b t off disp)
    (fit : off < 2^64)
    (decoded : Crypto.X86_64.FieldReplay.decodeAt decoder image off = some (seedCall disp))
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, UpdateReplay base a s events (step (seedCall disp) s) ∧
      UpdateReplay base b t events (step (seedCall disp) t) ∧ events.length = 1 := by
  have one := machineSeedCall_replays decoder image address a s off disp fit decoded left
  have two := machineSeedCall_replays decoder image address b t off disp fit decoded right
  have eq : (s.rip, seedCall disp, seedCallAccess s) = (t.rip, seedCall disp, seedCallAccess t) := by
    simp only [seedCallAccess, left.site, right.site, stack]
  exact ⟨_, .step .update ((decode s).symm.trans one.fetched) (.direct disp one.live) one.grant (.nil _),
    eq.symm ▸ UpdateReplay.step .update ((decode t).symm.trans two.fetched) (.direct disp two.live) two.grant (.nil _), rfl⟩

theorem linkedCompressor {base : Val} {core out : Cpu} {n : Val} {auth : Authority} {ops : List Instr}
    {events : List Event} (path : BlockReplay core.rip (authority core (snapshot core n)) core ops events out)
    (address : core.rip = base + 784#64) (flows : AuthorityFlows (authority core (snapshot core n)) auth) :
    UpdateReplay base auth core events out :=
  (UpdateReplay.fromScalar (routine := .blocks) (fun _ => congrArg (fun p =>
    fetch decodeChunk blockImage p _) address) path).widen flows

private theorem fetch_overlay {base : Val} {routine : UpdateRoutine} {s : Cpu} {m : Mem} {scope : BorrowScope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < routine.routine.width, scope.protected (routine.routine.address base + BitVec.ofNat 64 j)) :
    routineFetch base routine.routine {s with mem := m} = routineFetch base routine.routine s := by
  cases routine <;> exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned

theorem UpdateReplay.scheduled {base rights s out events scope}
    (path : UpdateReplay base rights s events out) (rightsScoped : ScopedAuthority scope rights)
    (code : ∀ (r : UpdateRoutine) j, j < r.routine.width →
      scope.protected (r.routine.address base + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, LinkedSchedule base rights env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events routine fetched form granted rest ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rightsScoped (fun p h => (granted.1 p h).2)
        (fun a seen p h => (granted.2 a seen p h).2)
    have reads : ReadsAgree data s.mem incoming := fun p hp => before p (access.1 p (.inr hp))
    obtain ⟨effect, _, serial, actual⟩ := form.effects.2 incoming reads
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, replay, retained⟩ := ih (tick + 1) _ after
    have decode := (fetch_overlay (routine := routine) before (code routine)).trans fetched
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    refine ⟨final, .step routine.routine decode (form.withMemory incoming) granted safe ?_, retained⟩
    change LinkedSchedule base rights env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

end Crypto.SHA512Update.X86_64
