import Proofs.Ed25519PublicKey.X86LinkedEffects
import Proofs.SHA512Blocks.X86OrdinaryFinalCompressTrace

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedDecode blockImage decodeChunk seedCall seedCallAccess MachineSeedCallView)
open Crypto.Ed25519.PublicKey.X86_64 (LinkedForm)

inductive Routine where
  | final | blocks

def Routine.offset : Routine → Nat
  | .final => 0
  | .blocks => 288

def Routine.image : Routine → List (Array UInt8)
  | .final => Crypto.SHA512CallerRebindImage.X86_64.final
  | .blocks => blockImage

def Routine.address (base : Val) (routine : Routine) := base + BitVec.ofNat 64 routine.offset

def Routine.width (routine : Routine) := Crypto.Keccak256.byteLength routine.image

def routineFetch (base : Val) (routine : Routine) (s : Cpu) : Option Instr :=
  let ptr := routine.address base
  match routine with
  | .final => Crypto.X86_64.FieldReplay.fetch seedDecode routine.image ptr s
  | .blocks => Crypto.X86_64.FieldReplay.fetch decodeChunk routine.image ptr s

private theorem routineFetch_overlay {base routine s m scope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < routine.width, scope.protected (routine.address base + BitVec.ofNat 64 j)) :
    routineFetch base routine {s with mem := m} = routineFetch base routine s := by
  cases routine <;> simp only [routineFetch]
  all_goals exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned

inductive LinkedReplay (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s out i data events} (routine : Routine) :
    routineFetch base routine s = some i → LinkedForm s i data →
    PermittedAccesses authority s i data →
    LinkedReplay base authority (X86.step i s) events out →
    LinkedReplay base authority s ((s.rip, i, data) :: events) out

theorem LinkedReplay.append {base authority s t out first second}
    (front : LinkedReplay base authority s first t)
    (back : LinkedReplay base authority t second out) :
    LinkedReplay base authority s (first ++ second) out := by
  induction front with
  | nil => exact back
  | step routine fetch form access tail ih => exact .step routine fetch form access (ih back)

theorem LinkedReplay.fromScalar {base authority routine decoder image address s out code events}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (path : Crypto.X86_64.FieldReplay.Replay decoder image address authority s code events out) :
    LinkedReplay base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.scalar live form observed) grants ih

theorem linkedCall {base authority routine decoder image address s disp}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (view : MachineSeedCallView decoder image address authority s (step (seedCall disp) s) disp) :
    LinkedReplay base authority s [(s.rip, seedCall disp, seedCallAccess s)] (step (seedCall disp) s) :=
  .step routine ((fetch s).symm.trans view.fetched) (.direct disp view.live) view.grant (.nil _)

private theorem entitled {scope authority s i data}
    (rights : ScopedAuthority scope authority) (granted : PermittedAccesses authority s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
    (fun a seen p h => (granted.2 a seen p h).2)

theorem LinkedReplay.platform {base authority s t events}
    (path : LinkedReplay base authority s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | step _ _ form _ _ later => exact later.trans form.effects.1

theorem LinkedReplay.borrowed {base authority s out events scope}
    (path : LinkedReplay base authority s events out) (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ granted _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact entitled rights granted
    · exact ih e later

theorem LinkedReplay.frame {base authority s t events}
    (path : LinkedReplay base authority s events t) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events routine fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserved : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (footprint p hit))
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans preserved

theorem LinkedReplay.writesAllowed {base auth s out events}
    (path : LinkedReplay base auth s events out) :
    ∀ e ∈ events, ∀ p, ObservedByte e.2.2 true p → auth.writable p := by
  induction path with
  | nil => simp
  | step _ _ _ grants _ ih =>
    intro e member p written
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨a, present, mode, byte⟩ := written
      have permission := (grants.2 a present p byte).2
      simpa [mode] using permission
    · exact ih e later p written

theorem LinkedReplay.keepsReadOnly {base auth s out events}
    (path : LinkedReplay base auth s events out) (p : Val) (readOnly : ¬ auth.writable p) :
    out.mem.read p = s.mem.read p :=
  path.frame p (fun event present written => readOnly (path.writesAllowed event present p written))

inductive LinkedSchedule (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule base authority env tick s [] s
  | step {tick s out i data events} (routine : Routine) :
    routineFetch base routine {s with mem := env.memory tick s} = some i →
    LinkedForm {s with mem := env.memory tick s} i data →
    PermittedAccesses authority s i data →
    ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
    LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out →
    LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) out

theorem LinkedReplay.scheduled {base authority s out events scope}
    (path : LinkedReplay base authority s events out) (rights : ScopedAuthority scope authority)
    (code : ∀ (routine : Routine) j, j < routine.width →
      scope.protected (routine.address base + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, LinkedSchedule base authority env tick {s with mem := m} events {out with mem := memory} ∧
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
    change LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

open Crypto.SHA512Block.X86_64 (SeedCallPlacement MachineSeedAccess blockObservation seedReplay_matched machineSeedCall_replays)
theorem matchedCall {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {routine : Routine} {off : Nat} {disp : Val}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (left : SeedCallPlacement image address a s off disp) (right : SeedCallPlacement image address b t off disp)
    (fit : off < 2^64)
    (decoded : Crypto.X86_64.FieldReplay.decodeAt decoder image off = some (seedCall disp))
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, LinkedReplay base a s events (step (seedCall disp) s) ∧
      LinkedReplay base b t events (step (seedCall disp) t) ∧ events.length = 1 := by
  have one := machineSeedCall_replays decoder image address a s off disp fit decoded left
  have two := machineSeedCall_replays decoder image address b t off disp fit decoded right
  have eq : (s.rip, seedCall disp, seedCallAccess s) = (t.rip, seedCall disp, seedCallAccess t) := by
    simp only [seedCallAccess, left.site, right.site, stack]
  exact ⟨_, linkedCall fetch one, eq.symm ▸ linkedCall fetch two, rfl⟩

theorem matchedFragment {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {routine : Routine} {code : List Instr}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (left : MachineSeedAccess decoder image address a s code) (right : MachineSeedAccess decoder image address b t code)
    (same : blockObservation code s = blockObservation code t) :
    ∃ events, LinkedReplay base a s events (run code s) ∧
      LinkedReplay base b t events (run code t) ∧ events.length = code.length := by
  obtain ⟨_, p, q⟩ := seedReplay_matched left right same
  exact ⟨_, LinkedReplay.fromScalar fetch p, LinkedReplay.fromScalar fetch q, p.event_count⟩

open Crypto.SHA512Blocks.X86_64.Caller (AuthorityFlows)
open Crypto.SHA512Blocks.X86_64 (authority snapshot)
open Crypto.SHA512Block.X86_64 (BlockReplay)
private theorem linked_widen {base : Val} {child parent : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay base child s events t) (flows : AuthorityFlows child parent) :
    LinkedReplay base parent s events t := by
  induction path with
  | nil => exact .nil _
  | step routine fetch form grant tail ih => exact .step routine fetch form (flows.grants grant) ih

theorem linkedCompressor {base : Val} {core out : Cpu} {n : Val} {auth : Authority} {ops : List Instr}
    {events : List Event} (path : BlockReplay core.rip (authority core (snapshot core n)) core ops events out)
    (address : core.rip = base + 288#64) (flows : AuthorityFlows (authority core (snapshot core n)) auth) :
    LinkedReplay base auth core events out :=
  linked_widen (LinkedReplay.fromScalar (routine := .blocks) (fun _ => congrArg (fun p =>
    Crypto.X86_64.FieldReplay.fetch decodeChunk blockImage p _) address) path) flows


end Crypto.SHA512Final.X86_64
