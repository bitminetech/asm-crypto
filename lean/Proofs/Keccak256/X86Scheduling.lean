import Proofs.Keccak256.X86Native
import Proofs.HMACSHA256.X86Scheduling

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (DataByte ObservedByte ReadsAgree MemoryEffect Event Environment ReportedAccess platformState)
open Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses ScopedAuthority authorized_event localAccesses_overlay)

set_option maxRecDepth 8192

theorem Execution.borrowed_accesses {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr}
    {events : List Event} (run : Execution base authority s code events out) {scope : BorrowScope}
    (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ permitted _ ih =>
    intro a hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact authorized_event rights (fun p h => (permitted.1 p h).2)
        (fun access member p h => (permitted.2 access member p h).2)
    · exact ih a later

inductive ScheduledExecution (base : Val) (authority : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (cpu : Cpu) : ScheduledExecution base authority env tick cpu [] cpu
  | step {tick : Nat} {cpu out : Cpu} {i : Instr} {events : List Event}
      {accesses : List Crypto.ARM64.Imported.DataAccess}
      (live : cpu.ms = none) (known : locallyModeled i = true)
      (fetched : fetch base {cpu with mem := env.memory tick cpu} = some i)
      (observe : localAccesses cpu i = some accesses)
      (permitted : PermittedAccesses authority cpu i accesses)
      (raceFree : ¬DataRace (ReportedAccess cpu.rip i accesses) (env.event tick cpu))
      (tail : ScheduledExecution base authority env (tick + 1)
        (X86.step i {cpu with mem := env.memory tick cpu}) events out) :
      ScheduledExecution base authority env tick cpu ((cpu.rip, i, accesses) :: events) out

private theorem overlay_fetch {base : Val} {s : Cpu} {offset : Nat} {i : Instr}
    (atPC : s.rip = base + BitVec.ofNat 64 offset) (fits : offset < 2^64) (decoded : decodeAt offset = some i)
    (fetched : fetch base s = some i) (memory : Mem)
    (agrees : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → memory.read p = s.mem.read p) :
    fetch base {s with mem := memory} = some i := by
  have relative : (s.rip - base).toNat = offset := by
    rw [atPC, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have equivalent : fetch base {s with mem := memory} = fetch base s := by
    unfold fetch
    change ((decodeAt (s.rip - base).toNat).bind fun code =>
        decodeChunk (fetchBytes (fun p => UInt8.ofBitVec (memory.read p)) s.rip code.len)) =
      ((decodeAt (s.rip - base).toNat).bind fun code =>
        decodeChunk (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip code.len))
    rw [relative, decoded, Option.bind_some, Option.bind_some]
    apply congrArg decodeChunk
    unfold fetchBytes
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    exact congrArg UInt8.ofBitVec (agrees _ ⟨j, List.mem_range.mp member, rfl⟩)
  exact equivalent.trans fetched

theorem AddressPath.schedule {base : Val} {authority : Authority} {s : Cpu} {code : List Instr}
    (path : AddressPath base s code) {events : List Event}
    (run : Execution base authority s code events (runRoundCode code s)) (df : s.flags.df = false)
    {scope : BorrowScope} (env : Environment scope)
    (owned : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (tick : Nat) (memory : Mem) (same : KeepsBorrowed scope s.mem.read memory.read) :
    ∃ final, ScheduledExecution base authority env tick {s with mem := memory} events
      {runRoundCode code s with mem := final} ∧
      KeepsBorrowed scope (runRoundCode code s).mem.read final.read := by
  induction path generalizing events tick memory with
  | nil s =>
    cases run
    exact ⟨memory, .nil _ _, same⟩
  | @step s whereAt inst code pc fits decoded _ ih =>
    cases run with
    | @step _ _ _ _ accesses events live fetched observe rights rest =>
      let current := {s with mem := memory}
      let incoming := env.memory tick current
      have protectedBytes : KeepsBorrowed scope s.mem.read incoming.read :=
        same.trans (env.keeps tick current)
      have access := owned _ List.mem_cons_self
      have read : ReadsAgree accesses s.mem incoming := fun p h => protectedBytes p (access.1 _ (.inr h))
      have ready := overlay_fetch pc fits decoded fetched incoming (fun p h => protectedBytes p (access.1 _ (.inl h)))
      have known := (decoded_supported decoded).1
      obtain ⟨effect, _, writes, exactStep⟩ := modeled_memory_effect inst s incoming accesses known live df observe read
      have agreesAfter : KeepsBorrowed scope (X86.step inst s).mem.read (effect.apply incoming).read := by
        rw [writes]
        exact effect.keeps protectedBytes
      have dfAfter : (X86.step inst s).flags.df = false :=
        (congrArg (fun p => p.2.2.2.2.2) (modeled_platform inst s known live df)).trans df
      obtain ⟨final, tail, kept⟩ := ih rest dfAfter (fun e h => owned e (List.mem_cons_of_mem _ h))
        (tick + 1) (effect.apply incoming) agreesAfter
      have safety := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
      have adapted : X86.step inst {current with mem := incoming} = {X86.step inst s with mem := effect.apply incoming} :=
        exactStep
      refine ⟨final, .step live known ready (by simpa only [localAccesses_overlay] using observe) rights safety ?_, kept⟩
      rw [adapted]
      exact tail

end Crypto.Keccak256.X86_64
