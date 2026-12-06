import Proofs.KzgFrMul.X86Replay

namespace Crypto.X86_64.LocalReplay

open X86 Crypto.Baseline
open Crypto.Kzg.FrMul.X86_64 (LocalForm dataAccesses instructionAllowed allowed_form
  memory_effect local_accesses_overlay decodeChunk)
open Crypto.ARM64.Imported (DataAccess address_delta address_reconstruct)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodedBytes decodeSequence instructionAt DecodedBytes)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ReadsAgree ReportedAccess)

private def sitesDecoded (bytes : List (Array UInt8)) : Option (List (Nat × Instr)) :=
  decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes

def decodeAt (bytes : List (Array UInt8)) (off : Nat) : Option Instr := instructionAt (sitesDecoded bytes) off

def loaded (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Prop :=
  CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read a)) base bytes

private def fetchAt (locate : Nat → Option Instr) (decoder : Array UInt8 → Option Instr)
    (base pc : Val) (m : Mem) : Option Instr := do
  let expected ← locate (pc - base).toNat
  decoder (fetchBytes (fun a => UInt8.ofBitVec (m.read a)) pc expected.len)

def fetch (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Option Instr := fetchAt (decodeAt bytes) decodeChunk base s.rip s.mem

private theorem decoded_chunk {bytes : List (Array UInt8)} {off : Nat} {i : Instr} (parsed : decodeAt bytes off = some i) :
    Nonempty (DecodedBytes decodeChunk Instr.len bytes 0 off i) := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, candidate⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp candidate
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  unfold sitesDecoded at scanned
  exact decodedBytes scanned present

private theorem decoded_extent {bytes : List (Array UInt8)} {off : Nat} {i : Instr} (parsed : decodeAt bytes off = some i) :
    off + i.len ≤ byteLength bytes := by
  obtain ⟨range⟩ := decoded_chunk parsed
  have length := congrArg byteLength range.partition
  have start : off = byteLength range.before := by simpa using range.address
  rw [start, ← range.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_loaded {bytes : List (Array UInt8)} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (code : loaded bytes base s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt bytes off = some i) : fetch bytes base s = some i := by
  have pre : (s.rip - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch fetchAt
  rw [pre, parsed]
  change decodeChunk (fetchBytes _ s.rip i.len) = some i
  rw [pc]
  obtain ⟨site⟩ := decoded_chunk parsed
  exact site.fetch_code code

private theorem fetch_at_agrees {scope : BorrowScope} {base pc : Val} {m n : Mem} {span : Nat}
    (locate : Nat → Option Instr) (decoder : Array UInt8 → Option Instr)
    (bound : ∀ off i, locate off = some i → off + i.len ≤ span)
    (agreement : KeepsBorrowed scope m.read n.read)
    (image : ∀ j < span, scope.protected (base + BitVec.ofNat 64 j)) :
    fetchAt locate decoder base pc n = fetchAt locate decoder base pc m := by
  unfold fetchAt
  let off := (pc - base).toNat
  change (locate off).bind _ = (locate off).bind _
  cases sitesDecoded : locate off with
  | none => rfl
  | some op =>
    have room := bound off op sitesDecoded
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decoder
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have fits := List.mem_range.mp member
    have atInstruction : base + BitVec.ofNat 64 off = pc := address_reconstruct base pc
    have protectedByte : scope.protected (pc + BitVec.ofNat 64 j) := by
      rw [← atInstruction, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (agreement _ protectedByte)

private theorem fetch_agrees {bytes : List (Array UInt8)} {scope : BorrowScope} {base : Val} {s : Cpu} {m : Mem}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (image : ∀ off < byteLength bytes, scope.protected (base + BitVec.ofNat 64 off)) :
    fetch bytes base {s with mem := m} = fetch bytes base s :=
  fetch_at_agrees (decodeAt bytes) decodeChunk (fun _ _ => decoded_extent) agree image

inductive Replay (bytes : List (Array UInt8)) (base : Val) (authority : Authority) : Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay bytes base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {code : List Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch bytes base s = some i) (form : LocalForm i)
      (observed : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay bytes base authority (X86.step i s) code events out) :
      Replay bytes base authority s (i :: code) ((s.rip, i, data) :: events) out

abbrev observe := Crypto.Kzg.FrMul.X86_64.observe

theorem observe_append (left right : List Instr) (s : Cpu) :
    observe (left ++ right) s = observe left s ++ observe right (execute left s) :=
  Crypto.Kzg.FrMul.X86_64.observe_append left right s

theorem Replay.observes {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay bytes base access s ops events t) : events = observe ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ read _ _ ih => simp only [observe, Crypto.Kzg.FrMul.X86_64.observe, read, Option.getD_some, ← ih]

theorem Replay.platform {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu} {code : List Instr} {events : List Event}
    (run : Replay bytes base authority s code events t) : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform live)

theorem Replay.event_count {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu} {code : List Instr} {events : List Event}
    (run : Replay bytes base authority s code events t) : events.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

theorem Replay.borrowed_accesses {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu} {code : List Instr} {events : List Event}
    (run : Replay bytes base authority s code events t) {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive ScheduledExecution (bytes : List (Array UInt8)) (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledExecution bytes base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch bytes base {s with mem := env.memory tick s} = some i)
      (form : LocalForm i) (observed : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : ScheduledExecution bytes base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledExecution bytes base authority env tick s ((s.rip, i, data) :: events) out

theorem Replay.scheduled {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu} {code : List Instr} {events : List Event}
    (run : Replay bytes base authority s code events t) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope authority) (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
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
    obtain ⟨effect, _, memory, stepState⟩ := memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : Crypto.Kzg.FrMul.X86_64.dataAccesses current i = some data := by
      rw [local_accesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

abbrev DataGrants := Crypto.Kzg.FrMul.X86_64.DataGrants

theorem data_grants_append (access : Authority) (a b : List Instr) (s : Cpu) :
    DataGrants access (a ++ b) s ↔ DataGrants access a s ∧ DataGrants access b (execute a s) :=
  Crypto.Kzg.FrMul.X86_64.data_grants_append access a b s

def checkFragment : List (Array UInt8) → Nat → List Instr → Bool
  | _, _, [] => true
  | bytes, off, op :: rest =>
    decide (decodeAt bytes off = some op ∧ off + op.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      instructionAllowed op.op && (rest.isEmpty || Crypto.X86_64.linear op) && checkFragment bytes (off + op.len) rest

private theorem code_preserved {bytes : List (Array UInt8)} {base : Val} {access : Authority} {i : Instr} {s : Cpu} {seen : List DataAccess}
    (entry : Crypto.Poly1305.X86_64.CodeAuthority bytes base access) (code : loaded bytes base s)
    (form : LocalForm i) (live : s.ms = none) (observed : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some seen)
    (permitted : PermittedAccesses access s i seen) : loaded bytes base (X86.step i s) := by
  obtain ⟨effect, touch, memory, _⟩ := memory_effect i s s.mem seen form live observed (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have noStore : ¬effect.touches p := by
    intro hit
    obtain ⟨a, present, writes, inAccess⟩ := touch p hit
    have allowed := (permitted.2 a present p inAccess).2
    exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((X86.step i s).mem.read p) = _
  rw [memory, effect.frame _ _ noStore]
  exact code j inside

theorem fragment_replay {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment bytes off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded bytes base s)
    (entry : Crypto.Poly1305.X86_64.CodeAuthority bytes base access)
    (data : DataGrants access ops s) (live : (execute ops s).ms = none) :
    ∃ events, Replay bytes base access s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨sitesDecoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      rintro _ ⟨j, within, rfl⟩
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := Crypto.Poly1305.X86_64.execute_live_before (i :: tail) s live
    have form : LocalForm i := allowed_form shape
    have fetched := fetch_loaded code pc bound sitesDecoded
    cases tail with
    | nil => exact ⟨_, .step current fetched form observed allowed (.nil _)⟩
    | cons j js =>
      have nextLive := Crypto.Poly1305.X86_64.execute_live_before (j :: js) (X86.step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨_, run⟩ := ih rest nextPC (code_preserved entry code form current observed allowed) remaining live
      exact ⟨_, .step current fetched form observed allowed run⟩

end Crypto.X86_64.LocalReplay
