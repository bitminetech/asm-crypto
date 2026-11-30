import Proofs.ChaCha20.X86WrapperLocality
import Proofs.ChaCha20.X86BlockScheduling

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte ObservedByte Environment Event ReportedAccess ReadsAgree)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {tail : List Instr} {events : List Event} {accesses : List DataAccess}
      (live : s.ms = none) (expected : linkedDecode (s.rip - base).toNat = some i)
      (fetched : fetchLinked base s = some i)
      (form : blockForm i.op = true ∨ (wrapperOp i).isSome = true)
      (observe : accessed i s = some accesses) (permitted : PermittedAccesses authority s i accesses)
      (later : LinkedReplay base authority (X86.step i s) tail events out) :
    LinkedReplay base authority s (i :: tail) ((s.rip, i, accesses) :: events) out

private theorem LinkedReplay.initial_live {base : Val} {authority : Authority} {s out : Cpu}
    {code : List Instr} {events : List Event} (path : LinkedReplay base authority s code events out)
    (ready : out.ms = none) : s.ms = none := by
  cases path with
  | nil => exact ready
  | step live _ _ _ _ _ _ => exact live

theorem LinkedReplay.observed {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : LinkedReplay base authority s code events t) :
    observations code s = events := by
  induction run with
  | nil => rfl
  | step _ _ _ _ observe _ _ ih => simp only [observations, observe, Option.getD_some, ih]

theorem LinkedReplay.borrowed_accesses {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (run : LinkedReplay base authority s code events out) {scope : BorrowScope}
    (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ _ permitted _ ih =>
    intro a hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact authorized_event rights (fun p h => (permitted.1 p h).2)
        (fun access member p h => (permitted.2 access member p h).2)
    · exact ih a later

inductive ScheduledLinkedExecution (base : Val) (authority : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledLinkedExecution base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {accesses : List DataAccess}
      (live : s.ms = none)
      (fetched : fetchLinked base {s with mem := env.memory tick s} = some i)
      (observe : accessed i s = some accesses)
      (permits : PermittedAccesses authority s i accesses)
      (later : ScheduledLinkedExecution base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledLinkedExecution base authority env tick s ((s.rip, i, accesses) :: events) out

set_option maxRecDepth 8192 in
private theorem fetch_linked_agrees {scope : BorrowScope} {base : Val} {s : Cpu} {m : Mem} {i : Instr}
    (agreement : KeepsBorrowed scope s.mem.read m.read)
    (decoded : linkedDecode (s.rip - base).toNat = some i)
    (held : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → scope.protected p) :
    fetchLinked base {s with mem := m} = fetchLinked base s := by
  unfold fetchLinked
  change (linkedDecode (s.rip - base).toNat).bind (fun j =>
    decodeChunk (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (m.read p)) s.rip j.len)) =
    (linkedDecode (s.rip - base).toNat).bind (fun j =>
      decodeChunk (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip j.len))
  simp only [decoded, Option.bind_some, Crypto.Keccak256.fetchBytes]
  apply congrArg decodeChunk
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j member
  have atByte := held (s.rip + BitVec.ofNat 64 j) ⟨j, List.mem_range.mp member, rfl⟩
  exact congrArg UInt8.ofBitVec (agreement _ atByte)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem LinkedReplay.schedule {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (path : LinkedReplay base authority s code events out) {scope : BorrowScope}
    (env : Environment scope) (rights : ScopedAuthority scope authority) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) (liveOut : out.ms = none) :
    ∃ final, ScheduledLinkedExecution base authority env tick {s with mem := m} events {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s out i tail events accesses live expected fetched form observe permitted replay ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have right : CallAccess scope (ReportedAccess s.rip i accesses) :=
      authorized_event (event := (s.rip, i, accesses)) rights (fun p h => (permitted.1 p h).2)
        (fun access seen p matchByte => (permitted.2 access seen p matchByte).2)
    have canRead : ReadsAgree accesses s.mem incoming := fun p read => before p (right.1 p (.inr read))
    have held : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → scope.protected p :=
      fun p read => right.1 p (.inl read)
    have localStep : ∃ next, X86.step i {s with mem := incoming} = {X86.step i s with mem := next} ∧
        KeepsBorrowed scope (X86.step i s).mem.read next.read := by
      rcases form with v | scalar
      · have unlocked := live_without_lock i s live (replay.initial_live liveOut)
        exact block_step_locality i s incoming accesses v live unlocked observe before canRead
      · exact wrapper_locality i s incoming accesses scalar live observe before canRead
    obtain ⟨next, comparison, agrees⟩ := localStep
    have actualFetch := (fetch_linked_agrees before expected held).trans fetched
    obtain ⟨final, done, kept⟩ := ih (tick + 1) next agrees liveOut
    have adjusted : X86.step i {current with mem := incoming} = {X86.step i s with mem := next} := comparison
    have permit : PermittedAccesses authority current i accesses := permitted
    have observed : accessed i current = some accesses := (accessed_overlay s m i).trans observe
    refine ⟨final, .step live actualFetch observed permit ?_, kept⟩
    change ScheduledLinkedExecution base authority env (tick + 1)
      (X86.step i {current with mem := incoming}) events {out with mem := final}
    rw [adjusted]
    exact done

end Crypto.ChaCha20.X86_64
