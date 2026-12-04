import Proofs.BlsFpNeg.X86Forms
import Proofs.Poly1305.X86Replay

namespace Crypto.X86_64.FieldReplay

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses local_memory_effect localAccesses_overlay)
open Crypto.ARM64.Imported (DataAccess address_delta address_reconstruct)
open Crypto.X86_64 (DataByte dataAccesses Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess scalar_memory_effect)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodedBytes instructionAt)

def loaded (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Prop :=
  CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read a)) base bytes

private def decoded (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) : Option (List (Nat × Instr)) :=
  Crypto.Keccak256.decodeSequence decoder Instr.len (byteLength bytes) 0 bytes

def decodeAt (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) (off : Nat) : Option Instr := instructionAt (decoded decoder bytes) off

private def fetchAt (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (base pc : Val) (memory : Mem) : Option Instr := do
  let expected ← locate (pc - base).toNat
  decode (fetchBytes (fun a => UInt8.ofBitVec (memory.read a)) pc expected.len)

def fetch (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Option Instr :=
  fetchAt (decodeAt decoder bytes) decoder base s.rip s.mem

private theorem decoded_bytes {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (found : decodeAt decoder bytes off = some i) : Nonempty (Crypto.Keccak256.DecodedBytes decoder Instr.len bytes 0 off i) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (code : loaded bytes base s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt decoder bytes off = some i) : fetch decoder bytes base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch fetchAt
  rw [relative]
  change (decodeAt decoder bytes off).bind (fun expect =>
    decoder (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip expect.len)) = _
  rw [parsed, Option.bind_some, pc]
  obtain ⟨range⟩ := decoded_bytes parsed
  exact range.fetch_code code

private theorem fetch_at_agrees {scope : BorrowScope} {base pc : Val} {m n : Mem} {span : Nat}
    (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (bound : ∀ off i, locate off = some i → off + i.len ≤ span)
    (agreement : KeepsBorrowed scope m.read n.read)
    (image : ∀ j < span, scope.protected (base + BitVec.ofNat 64 j)) :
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
    have atInstruction : base + BitVec.ofNat 64 off = pc := address_reconstruct base pc
    have protectedByte : scope.protected (pc + BitVec.ofNat 64 j) := by
      rw [← atInstruction, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (agreement _ protectedByte)

private theorem decoded_extent {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (atSite : decodeAt decoder bytes off = some i) : off + i.len ≤ byteLength bytes := by
  obtain ⟨range⟩ := decoded_bytes atSite
  have length := congrArg byteLength range.partition
  have start : off = byteLength range.before := by simpa using range.address
  rw [start, ← range.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_agrees {decoder : Array UInt8 → Option Instr} {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Val} {s : Cpu} {m : Mem}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    fetch decoder bytes base {s with mem := m} = fetch decoder bytes base s :=
  fetch_at_agrees (decodeAt decoder bytes) decoder (fun _ _ => decoded_extent) agree image

inductive Replay (decoder : Array UInt8 → Option Instr) (bytes : List (Array UInt8)) (base : Val) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay decoder bytes base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {code : List Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch decoder bytes base s = some i) (form : LocalForm i)
      (observed : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay decoder bytes base authority (X86.step i s) code events out) :
      Replay decoder bytes base authority s (i :: code) ((s.rip, i, data) :: events) out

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
      (form : LocalForm i) (observed : localAccesses s i = some data)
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
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : localAccesses current i = some data := by
      rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution decoder bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.X86_64.FieldReplay
