import Proofs.ChaCha20.X86BlockLocality
import Proofs.ChaCha20.X86BlockTrace
import Proofs.HMACSHA256.X86Scheduling

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_reconstruct)
open Crypto.X86_64 (DataByte ObservedByte Environment Event ReportedAccess ReadsAgree)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)

theorem BlockReplay.borrowed_accesses {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (run : BlockReplay base authority s code events out) {scope : BorrowScope}
    (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ permitted _ ih =>
    intro a hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact authorized_event rights (fun p h => (permitted.1 p h).2)
        (fun access member p h => (permitted.2 access member p h).2)
    · exact ih a later

theorem BlockReplay.event_count {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (run : BlockReplay base authority s code events out) : events.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

inductive ScheduledBlockExecution (base : Val) (authority : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledBlockExecution base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {accesses : List DataAccess}
      (live : s.ms = none) (form : blockForm i.op = true)
      (fetched : fetch base {s with mem := env.memory tick s} = some i)
      (observe : accessed i s = some accesses)
      (permits : PermittedAccesses authority s i accesses)
      (later : ScheduledBlockExecution base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledBlockExecution base authority env tick s ((s.rip, i, accesses) :: events) out

private def fetchAt (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (base pc : Val) (memory : Mem) : Option Instr := do
  let expected ← locate (pc - base).toNat
  decode (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (memory.read p)) pc expected.len)

private theorem fetch_at_agrees {scope : BorrowScope} {base pc : Val} {m n : Mem} {span : Nat}
    (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (bound : ∀ off i, locate off = some i → off + i.len ≤ span)
    (agreement : KeepsBorrowed scope m.read n.read)
    (image : ∀ j < span, scope.protected (atByte base j)) :
    fetchAt locate decode base pc n = fetchAt locate decode base pc m := by
  unfold fetchAt
  let off := (pc - base).toNat
  change (locate off).bind _ = (locate off).bind _
  cases decoded : locate off with
  | none => rfl
  | some op =>
    have room := bound off op decoded
    simp only [Option.bind_some, Crypto.Keccak256.fetchBytes]
    apply congrArg decode
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have fits := List.mem_range.mp member
    have atInstruction : atByte base off = pc := address_reconstruct base pc
    have protectedByte : scope.protected (atByte pc j) := by
      rw [← atInstruction, atByte_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (agreement _ protectedByte)

private theorem fetch_agrees {scope : BorrowScope} {base : Val} {s : Cpu} {m : Mem}
    (agreement : KeepsBorrowed scope s.mem.read m.read)
    (image : ∀ j < blockSize, scope.protected (atByte base j)) :
    fetch base {s with mem := m} = fetch base s :=
  fetch_at_agrees decodeAt decodeChunk (fun _ _ => block_decoded_extent) agreement image

theorem BlockReplay.initial_live {base : Val} {authority : Authority} {s out : Cpu}
    {code : List Instr} {events : List Event} (path : BlockReplay base authority s code events out)
    (ready : out.ms = none) : s.ms = none := by
  cases path with
  | nil => exact ready
  | step live _ _ _ _ _ => exact live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem BlockReplay.schedule {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : BlockReplay base authority s code events out) {scope : BorrowScope}
    (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ j < blockSize, scope.protected (atByte base j)) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) (liveOut : out.ms = none) :
    ∃ final, ScheduledBlockExecution base authority env tick {s with mem := m} events {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s out i tail events accesses live fetched form observe permitted replay ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have canRead : ReadsAgree accesses s.mem incoming := by
      intro p read
      have right : CallAccess scope (ReportedAccess s.rip i accesses) :=
        authorized_event (event := (s.rip, i, accesses)) rights (fun p h => (permitted.1 p h).2)
          (fun access seen p matchByte => (permitted.2 access seen p matchByte).2)
      exact before p (right.1 p (.inr read))
    have unlocked := live_without_lock i s live (replay.initial_live liveOut)
    obtain ⟨next, comparison, agrees⟩ := block_step_locality i s incoming accesses form live unlocked observe before canRead
    have actualFetch := (fetch_agrees before image).trans fetched
    obtain ⟨final, done, kept⟩ := ih (tick + 1) next agrees liveOut
    have adjusted : X86.step i {current with mem := incoming} = {X86.step i s with mem := next} := comparison
    have permit : PermittedAccesses authority current i accesses := permitted
    have observed : accessed i current = some accesses := (accessed_overlay s m i).trans observe
    refine ⟨final, .step live form actualFetch observed permit ?_, kept⟩
    change ScheduledBlockExecution base authority env (tick + 1)
      (X86.step i {current with mem := incoming}) events {out with mem := final}
    rw [adjusted]
    exact done

end Crypto.ChaCha20.X86_64
