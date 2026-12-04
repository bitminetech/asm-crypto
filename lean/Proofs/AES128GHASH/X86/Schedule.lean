import Proofs.AES128GHASH.X86.RepReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess KeepsBorrowed)
open Crypto.ARM64.Imported (DataAccess address_reconstruct)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.X86_64 (Environment Event ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)

theorem fetch_overlay {scope : BorrowScope} {base : Val} {s : Cpu} {m : Mem}
    (same : KeepsBorrowed scope s.mem.read m.read)
    (image : ∀ j < byteLength imageBytes, scope.protected (base + BitVec.ofNat 64 j)) :
    fetch base {s with mem := m} = fetch base s := by
  unfold fetch
  let off := (s.rip - base).toNat
  change (decodeAt off).bind _ = (decodeAt off).bind _
  cases parsed : decodeAt off with
  | none => rfl
  | some op =>
    obtain ⟨site⟩ := declared_site parsed
    let before := site.before
    let chunk := site.bytes
    let after := site.after
    have partition : imageBytes = before ++ chunk :: after := site.partition
    have position : off = byteLength before := by simpa only [Nat.zero_add] using site.address
    have width : chunk.size = op.len := site.size
    have fits : off + op.len ≤ byteLength imageBytes := by
      rw [partition, position, ← width]
      simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList]
      omega
    simp only [Option.bind_some, fetchBytes]
    apply congrArg x86DecodeGhash
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have within := List.mem_range.mp member
    have head : base + BitVec.ofNat 64 off = s.rip := address_reconstruct base s.rip
    have protectedByte : scope.protected (s.rip + BitVec.ofNat 64 j) := by
      rw [← head, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (same _ protectedByte)

theorem Replay.borrowed_accesses {base : Val} {authority : Authority} {s out : Cpu} {program : List Instr}
    {events : List Event} (path : Replay base authority s program events out)
    {scope : BorrowScope} (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ _ _ grants _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | rest
    · exact authorized_event rights (fun p h => (grants.1 p h).2)
        (fun a present p h => (grants.2 a present p h).2)
    · exact ih event rest

inductive ScheduledExecution (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledExecution base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (direction : s.flags.df = false)
      (fetched : fetch base {s with mem := env.memory tick s} = some i)
      (form : LocalForm i) (observed : accesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : ScheduledExecution base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledExecution base authority env tick s ((s.rip, i, data) :: events) out

theorem Replay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {program : List Instr} {events : List Event} (run : Replay base authority s program events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ j < byteLength imageBytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i program events data live direction fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a member p h => (grants.2 a member p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ :=
      form.memory_effect s incoming data live direction observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_overlay before image).trans fetched
    have observedCurrent : accesses current i = some data := by
      change accesses {s with mem := m} i = some data
      rw [accesses_overlay, observed]
    refine ⟨out, .step live direction atSite form observedCurrent grants ?_, preserved⟩
    change ScheduledExecution base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

#print axioms Replay.scheduled
end AES128GHASH.X86_64
