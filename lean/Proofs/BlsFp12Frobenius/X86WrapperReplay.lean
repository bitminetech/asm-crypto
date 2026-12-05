import Proofs.BlsFp12Frobenius.X86Forms

namespace Crypto.BlsFp12Frobenius.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ObservedByte ReadsAgree ReportedAccess)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)

inductive Replay (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) (base : Val) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay decoder bytes base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {code : List Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch decoder bytes base s = some i) (form : WrapperForm i)
      (observed : wrapperAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay decoder bytes base authority (X86.step i s) code events out) :
      Replay decoder bytes base authority s (i :: code) ((s.rip, i, data) :: events) out

def observeOps : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s =>
    (s.rip, i, (wrapperAccesses s i).getD []) :: observeOps tail (step i s)

theorem observe_append (first last : List Instr) (s : Cpu) :
    observeOps (first ++ last) s = observeOps first s ++ observeOps last (Crypto.ChaCha20.X86_64.execute first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (s.rip, i, (wrapperAccesses s i).getD []) :: observeOps (tail ++ last) (step i s) = _
    rw [ih]
    rfl

theorem Replay.observed {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val} {authority : Authority}
    {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base authority s ops events t) : events = observeOps ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ observed _ _ ih => simp only [observeOps, observed, Option.getD_some, ih]

theorem Replay.event_count {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay decoder bytes base authority s code events t) :
    events.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

theorem Replay.borrowed_accesses {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay decoder bytes base authority s code events t)
    {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive ScheduledExecution (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledExecution decoder bytes base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch decoder bytes base {s with mem := env.memory tick s} = some i)
      (form : WrapperForm i) (observed : wrapperAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : ScheduledExecution decoder bytes base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledExecution decoder bytes base authority env tick s ((s.rip, i, data) :: events) out

theorem Replay.scheduled {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay decoder bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution decoder bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i tail events data live fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a member p h => (grants.2 a member p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := wrapper_memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : wrapperAccesses current i = some data := by
      rw [wrapperAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution decoder bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.BlsFp12Frobenius.X86_64
