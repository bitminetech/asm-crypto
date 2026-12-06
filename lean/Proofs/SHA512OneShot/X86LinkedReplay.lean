import Proofs.Ed25519PublicKey.X86LinkedEffects
import Proofs.Ed25519PublicKey.X86LinkedFetch
import Proofs.SHA512OneShot.X86CallerReturn

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedDecode wrapperImage wrapperInitImage updateImage finalImage blockImage
  decodeChunk seedCall seedCallAccess MachineSeedCallView)
open Crypto.Ed25519.PublicKey.X86_64 (LinkedForm)

inductive Routine where
  | wrapper | init | update | final | blocks

def Routine.offset : Routine → Nat
  | .wrapper => 0
  | .init => 80
  | .update => 176
  | .final => 400
  | .blocks => 672

def Routine.image : Routine → List (Array UInt8)
  | .wrapper => wrapperImage
  | .init => wrapperInitImage
  | .update => updateImage
  | .final => finalImage
  | .blocks => blockImage

def Routine.address (base : Val) (routine : Routine) := base + BitVec.ofNat 64 routine.offset

def Routine.width (routine : Routine) := Crypto.Keccak256.byteLength routine.image

def routineFetch (base : Val) (routine : Routine) (s : Cpu) : Option Instr :=
  let generic := fun decode => Crypto.X86_64.FieldReplay.fetch decode routine.image (routine.address base) s
  match routine with
  | .init => Crypto.Poly1305.X86_64.fetch routine.image (routine.address base) s
  | .blocks => generic decodeChunk
  | _ => generic seedDecode

private theorem routineFetch_overlay {base routine s m scope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < routine.width, scope.protected (routine.address base + BitVec.ofNat 64 j)) :
    routineFetch base routine {s with mem := m} = routineFetch base routine s := by
  cases routine <;> simp only [routineFetch]
  all_goals exact Crypto.X86_64.FieldReplay.fetch_agrees agree owned

theorem callerScope_code {base s m extent authority}
    (call : CallerEntry base s m extent authority) (routine : Routine) (j : Nat) (bound : j < routine.width) :
    (callScope base s extent).protected (routine.address base + BitVec.ofNat 64 j) := by
  have fits : ∀ r : Routine, r.offset + r.width ≤ 2512 := by intro r; cases r <;> decide +kernel
  apply Or.inl
  apply Or.inl
  apply Or.inr
  change (callMemory base s extent).image.Contains _
  rw [Routine.address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.memory.imageValid _ (by have := fits routine; change routine.offset + j < 2512; omega)

inductive LinkedReplay (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s out i data events} (routine : Routine) :
    routineFetch base routine s = some i → LinkedForm s i data →
    PermittedAccesses authority s i data →
    LinkedReplay base authority (X86.step i s) events out →
    LinkedReplay base authority s ((s.rip, i, data) :: events) out

def LinkedPath (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  ∃ events, LinkedReplay base authority s events out

theorem LinkedReplay.append {base authority s t out first second}
    (front : LinkedReplay base authority s first t)
    (back : LinkedReplay base authority t second out) :
    LinkedReplay base authority s (first ++ second) out := by
  induction front with
  | nil => exact back
  | step routine fetch form access tail ih => exact .step routine fetch form access (ih back)

theorem LinkedPath.trans {base authority s t out}
    (front : LinkedPath base authority s t) (back : LinkedPath base authority t out) :
    LinkedPath base authority s out := by
  obtain ⟨a, p⟩ := front
  obtain ⟨b, q⟩ := back
  exact ⟨a ++ b, p.append q⟩

theorem LinkedReplay.fromScalar {base authority routine decoder image address s out code events}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (path : Crypto.X86_64.FieldReplay.Replay decoder image address authority s code events out) :
    LinkedReplay base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.scalar live form observed) grants ih

theorem LinkedReplay.fromMultiply {base authority routine image address s out code events}
    (fetch : ∀ v, Crypto.Poly1305.X86_64.fetch image address v = routineFetch base routine v)
    (path : Crypto.Poly1305.X86_64.Replay image address authority s code events out) :
    LinkedReplay base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    rw [fetch] at found
    exact .step routine found (.multiply live form observed) grants ih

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

theorem LinkedReplay.keepsText {base auth s out events} {image : List (Array UInt8)} {address : Val}
    (path : LinkedReplay base auth s events out) (text : loaded image address s)
    (code : CodeAuthority image address auth) : loaded image address out := by
  intro j inside
  let p := address + BitVec.ofNat 64 j
  have preserved := path.frame p (fun e present written =>
    code.separate p (code.code j inside).2 (path.writesAllowed e present p written))
  change UInt8.ofBitVec (out.mem.read p) = _
  rw [preserved]
  exact text j inside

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

end Crypto.SHA512OneShot.X86_64
