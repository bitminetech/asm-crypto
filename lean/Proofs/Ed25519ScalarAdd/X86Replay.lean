import Proofs.Ed25519ScalarAdd.X86Local
import Proofs.Ed25519ScalarAdd.X86Serial
import Proofs.Poly1305.X86Fragments
import Proofs.Keccak256.InstructionBytes

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_delta address_reconstruct)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess ScalarLeaf)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Poly1305.X86_64 (CodeAuthority execute_live_before scalarShape)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodedBytes decodeSequence instructionAt)

private def decoded (bytes : List (Array UInt8)) : Option (List (Nat × Instr)) :=
  decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes

def loaded (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Prop :=
  CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read a)) base bytes

def decodeAt (bytes : List (Array UInt8)) (off : Nat) : Option Instr := instructionAt (decoded bytes) off

private def fetchAt (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (base pc : Val) (memory : Mem) : Option Instr := do
  let expected ← locate (pc - base).toNat
  decode (fetchBytes (fun a => UInt8.ofBitVec (memory.read a)) pc expected.len)

def fetch (bytes : List (Array UInt8)) (base : Val) (s : Cpu) : Option Instr :=
  fetchAt (decodeAt bytes) decodeChunk base s.rip s.mem

private theorem decoded_bytes {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (found : decodeAt bytes off = some i) : Nonempty (Crypto.Keccak256.DecodedBytes decodeChunk Instr.len bytes 0 off i) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {bytes : List (Array UInt8)} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (code : loaded bytes base s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt bytes off = some i) : fetch bytes base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch fetchAt
  rw [relative]
  change (decodeAt bytes off).bind (fun expect =>
    decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip expect.len)) = _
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

private theorem decoded_extent {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (atSite : decodeAt bytes off = some i) : off + i.len ≤ byteLength bytes := by
  obtain ⟨range⟩ := decoded_bytes atSite
  have length := congrArg byteLength range.partition
  have start : off = byteLength range.before := by simpa using range.address
  rw [start, ← range.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_agrees {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Val} {s : Cpu} {m : Mem}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    fetch bytes base {s with mem := m} = fetch bytes base s :=
  fetch_at_agrees (decodeAt bytes) decodeChunk (fun _ _ => decoded_extent) agree image

private theorem data_accesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    dataAccesses {s with mem := m} i = dataAccesses s i := by
  unfold dataAccesses
  split <;> first | rfl | exact Crypto.X86_64.dataAccesses_replace i s m

def operationChecked (op : Op) : Bool :=
  match op with
  | .cmov _ .q _ (.mem source) => !source.lock
  | .cmov _ .q _ (.reg _ false) => true
  | _ => (scalarShape op).isSome

theorem operation_checked {i : Instr} (check : operationChecked i.op = true) : LocalForm i := by
  obtain ⟨op, len⟩ := i
  change operationChecked op = true at check
  unfold operationChecked at check
  split at check
  · exact .select _ _ _ _ (by simpa using check) rfl
  · exact .selectRegister _ _ _ _ rfl
  · have ⟨⟨form, shape⟩, _⟩ := Option.isSome_iff_exists.mp check
    exact .scalar ⟨form, shape⟩

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scalar known => exact Crypto.X86_64.linear_pc known live after linear
  | selectRegister _ dst source len shape =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip]
  | select _ dst source len unlocked shape =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip]

inductive Replay (bytes : List (Array UInt8)) (base : Val) (authority : Authority) :
    Cpu → List Instr → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay bytes base authority s [] [] s
  | step {s out : Cpu} {i : Instr} {code : List Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch bytes base s = some i) (form : LocalForm i)
      (observed : dataAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay bytes base authority (X86.step i s) code events out) :
      Replay bytes base authority s (i :: code) ((s.rip, i, data) :: events) out

theorem Replay.event_count {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t) :
    events.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

theorem Replay.borrowed_accesses {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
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

inductive ScheduledExecution (bytes : List (Array UInt8)) (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledExecution bytes base authority env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : fetch bytes base {s with mem := env.memory tick s} = some i)
      (form : LocalForm i) (observed : dataAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : ScheduledExecution bytes base authority env (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) events out) :
      ScheduledExecution bytes base authority env tick s ((s.rip, i, data) :: events) out

theorem Replay.scheduled {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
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
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect s incoming i data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : dataAccesses current i = some data := by
      rw [data_accesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

theorem Replay.scheduled_owned {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (accesses : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i tail events data live fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) := accesses _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect s incoming i data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    have rest : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
      intro e hit; exact accesses e (List.mem_cons_of_mem _ hit)
    obtain ⟨out, executed, preserved⟩ := ih rest (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : dataAccesses current i = some data := by
      rw [data_accesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

def DataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, dataAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ DataGrants access tail (step i s)

theorem data_grants_append (access : Authority) (a b : List Instr) (s : Cpu) :
    DataGrants access (a ++ b) s ↔ DataGrants access a s ∧ DataGrants access b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i as ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

def checkFragment (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment bytes (off + i.len) tail

private theorem preserve_code {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {i : Instr} {s : Cpu} {seen : List DataAccess} (entry : CodeAuthority bytes base access)
    (code : loaded bytes base s) (form : LocalForm i) (live : s.ms = none)
    (observed : dataAccesses s i = some seen) (permitted : PermittedAccesses access s i seen) :
    loaded bytes base (step i s) := by
  obtain ⟨effect, touch, memory, _⟩ := local_memory_effect s s.mem i seen form live observed (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have noStore : ¬effect.touches p := by
    intro hit
    obtain ⟨a, present, writes, inAccess⟩ := touch p hit
    have allowed := (permitted.2 a present p inAccess).2
    exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ noStore]
  exact code j inside

theorem fragment_replay {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : checkFragment bytes off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded bytes base s)
    (entry : CodeAuthority bytes base access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, Replay bytes base access s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form : LocalForm i := operation_checked shape
    have fetched := fetch_loaded code pc bound decoded
    cases tail with
    | nil => exact ⟨_, .step current fetched form observed allowed (.nil _)⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay⟩ := ih rest nextPC (preserve_code entry code form current observed allowed) remaining live
      exact ⟨_, .step current fetched form observed allowed replay⟩

theorem Replay.keeps_code {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (replay : Replay bytes base access s ops events t)
    (entry : CodeAuthority bytes base access) (code : loaded bytes base s) : loaded bytes base t := by
  induction replay with
  | nil => exact code
  | step live _ form observed grants _ ih => exact ih (preserve_code entry code form live observed grants)

theorem Replay.append {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t out : Cpu}
    {a b : List Instr} {x y : List Event} (front : Replay bytes base access s a x t)
    (back : Replay bytes base access t b y out) : Replay bytes base access s (a ++ b) (x ++ y) out := by
  induction front with
  | nil => exact back
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih back)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem image_checked : checkFragment instructions 0 code = true := by
  decide +kernel

end Crypto.Ed25519.ScalarAdd.X86_64
