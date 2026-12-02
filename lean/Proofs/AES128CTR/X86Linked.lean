import Proofs.AES128CTR.X86Code
import Proofs.Poly1305.X86Linked
import X86.Effects

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess address_reconstruct address_delta)
open Crypto.X86_64 (DataByte Environment Event ScalarLeaf ScalarForm MemoryEffect ObservedByte ReadsAgree
  ReportedAccess scalar_memory_effect)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)

inductive CtrRoutine
  | wrapper | expand | xor | encrypt | bitslice | sbox | mix
  deriving DecidableEq

def CtrRoutine.offset : CtrRoutine → Nat
  | .wrapper => ctrOffset
  | .expand => expandOffset
  | .xor => ctrXorOffset
  | .encrypt => encrypt4Offset
  | .bitslice => bitsliceOffset
  | .sbox => sboxOffset
  | .mix => mixOffset

def CtrRoutine.bytes : CtrRoutine → List (Array UInt8)
  | .wrapper => ctrInstructions
  | .expand => expandInstructions
  | .xor => ctrXorInstructions
  | .encrypt => encrypt4Instructions
  | .bitslice => bitsliceInstructions
  | .sbox => sboxInstructions
  | .mix => mixInstructions

def CtrRoutine.address (r : CtrRoutine) (base : Val) : Val := base + BitVec.ofNat 64 r.offset

def CtrRoutine.decode (r : CtrRoutine) (off : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength r.bytes) 0 r.bytes) off

private def readCode (m : Mem) (p : Val) : UInt8 := UInt8.ofBitVec (m.read p)

def CtrRoutine.fetch (r : CtrRoutine) (base : Val) (s : Cpu) : Option Instr := do
  let i ← r.decode (s.rip - r.address base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.rip i.len)

def CtrCodeLoaded (base : Val) (s : Cpu) : Prop :=
  ∀ r : CtrRoutine, CodeLoaded (readCode s.mem) (r.address base) r.bytes

abbrev CtrCodeAuthority (base : Val) (authority : Authority) : Prop :=
  ∀ r : CtrRoutine, CodeAuthority r.bytes (r.address base) authority

private theorem CtrRoutine.decoded_bytes {r : CtrRoutine} {off : Nat} {i : Instr}
    (decoded : r.decode off = some i) : Nonempty (DecodedBytes decodeChunk Instr.len r.bytes 0 off i) := by
  unfold decode instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem CtrRoutine.decode_extent {r : CtrRoutine} {off : Nat} {i : Instr} (decoded : r.decode off = some i) :
    off + i.len ≤ byteLength r.bytes := by
  obtain ⟨site⟩ := r.decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem CtrRoutine.fetch_loaded {r : CtrRoutine} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (loaded : CtrCodeLoaded base s) (pc : s.rip = r.address base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : r.decode off = some i) : r.fetch base s = some i := by
  have relative : (s.rip - r.address base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (r.decode (s.rip - r.address base).toNat).bind
    (fun op => decodeChunk (fetchBytes (readCode s.mem) s.rip op.len)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := r.decoded_bytes decoded
  exact site.fetch_code (loaded r)

private theorem fetch_bytes_agree {scope : BorrowScope} {s : Cpu} {m : Mem} {address : Val} {span : Nat}
    (locate : Nat → Option Instr) (decode : Array UInt8 → Option Instr)
    (bound : ∀ off i, locate off = some i → off + i.len ≤ span)
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (code : ∀ i < span, scope.protected (address + BitVec.ofNat 64 i)) :
    let off := (s.rip - address).toNat
    (locate off).bind (fun i => decode (fetchBytes (readCode m) s.rip i.len)) =
      (locate off).bind (fun i => decode (fetchBytes (readCode s.mem) s.rip i.len)) := by
  dsimp only
  let off := (s.rip - address).toNat
  change (locate off).bind _ = (locate off).bind _
  cases atSite : locate off with
  | none => rfl
  | some i =>
    have room := bound _ _ atSite
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decode
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have inside := List.mem_range.mp member
    have pc : address + BitVec.ofNat 64 off = s.rip := address_reconstruct _ _
    have protectedByte : scope.protected (s.rip + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    exact congrArg UInt8.ofBitVec (agree _ protectedByte)

theorem CtrRoutine.fetch_agrees {scope : BorrowScope} {s : Cpu} {m : Mem} (r : CtrRoutine) (base : Val)
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (code : ∀ i < byteLength r.bytes, scope.protected (r.address base + BitVec.ofNat 64 i)) :
    r.fetch base {s with mem := m} = r.fetch base s :=
  fetch_bytes_agree r.decode decodeChunk (fun _ _ => r.decode_extent) agree code

inductive CtrLocalForm (i : Instr) : Prop where
  | scalar (shape : ScalarLeaf i)
  | call (d : Val) (shape : i = ⟨.call (.rel d), 5⟩)
  | select (shape : i = ⟨.cmov .b .q .rcx (.reg .r13), 4⟩)
  | lastRound (shape : i = ⟨.setcc .ne (.reg .rdx), 3⟩)
  | complement (r : GPR) (shape : i = ⟨.un .not .q (.reg r), 3⟩)

def ctrAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .setcc .ne (.reg .rdx false) | .un .not .q (.reg _ false) => some []
  | _ => Crypto.HMACSHA256.X86_64.localAccesses s i

theorem ctr_accesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    ctrAccesses {s with mem := m} i = ctrAccesses s i := by
  unfold ctrAccesses
  split
  all_goals rfl

theorem ctr_scalar_accesses {s : Cpu} {i : Instr} (form : ScalarLeaf i) :
    ctrAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, len⟩ := i
  obtain ⟨shape, eq⟩ := form
  change op = shape.op at eq
  subst op
  cases shape <;> try rfl
  rename_i increment _ _
  cases increment <;> rfl

private theorem CtrLocalForm.memory_effect {i : Instr} (form : CtrLocalForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : ctrAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | scalar known => exact scalar_memory_effect i s m data known (ctr_scalar_accesses known ▸ seen) reads
  | call d shape =>
    subst i
    by_cases canonicalTarget : canonical (s.rip + 5#64 + d) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget, step_call_rel (s := {s with mem := m}) _ live canonicalTarget]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]
  | select shape =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | lastRound shape =>
    subst i
    rw [step_setcc_reg .ne .rdx live, step_setcc_reg .ne .rdx (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | complement r shape =>
    subst i
    rw [step_not_reg .q r live, step_not_reg .q r (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩

inductive CtrNativeRun (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : CtrNativeRun base authority s [] s
  | step {s t : Cpu} {r : CtrRoutine} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : r.fetch base s = some i) (form : CtrLocalForm i)
      (seen : ctrAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (rest : CtrNativeRun base authority (X86.step i s) events t) :
      CtrNativeRun base authority s ((s.rip, i, data) :: events) t

theorem CtrNativeRun.append {base : Val} {authority : Authority} {s t u : Cpu} {a b : List Event}
    (front : CtrNativeRun base authority s a t) (back : CtrNativeRun base authority t b u) :
    CtrNativeRun base authority s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step live fetched form seen grants _ ih => exact .step live fetched form seen grants (ih back)

theorem CtrNativeRun.keeps_unwritable {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events t) (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t r i events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, memory, _⟩ := form.memory_effect s s.mem data live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

theorem CtrNativeRun.keeps_code {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events t) (authorityCode : CtrCodeAuthority base authority)
    (loaded : CtrCodeLoaded base s) : CtrCodeLoaded base t := by
  intro r j inside
  have rights := (authorityCode r).code j inside
  have same := run.keeps_unwritable _ ((authorityCode r).separate _ rights.2)
  exact (congrArg UInt8.ofBitVec same).trans (loaded r j inside)

theorem CtrNativeRun.borrowed_accesses {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events t) {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2) (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive CtrScheduledRun (base : Val) (authority : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : CtrScheduledRun base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : CtrRoutine} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none) (fetched : r.fetch base {s with mem := env.memory tick s} = some i)
      (form : CtrLocalForm i) (seen : ctrAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (raceFree : ¬ DataRace (ReportedAccess s.rip i data) (env.event tick s))
      (rest : CtrScheduledRun base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      CtrScheduledRun base authority env tick s ((s.rip, i, data) :: events) t

theorem CtrNativeRun.scheduled {base : Val} {authority : Authority} {s t : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events t) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope authority)
    (code : ∀ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes → scope.protected (r.address base + BitVec.ofNat 64 i))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ result, CtrScheduledRun base authority env tick {s with mem := m} events {t with mem := result} ∧
      KeepsBorrowed scope t.mem.read result.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form seen grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live seen read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨result, executed, preserved⟩ := ih (tick + 1) (effect.apply incoming) after
    have atSite := (r.fetch_agrees base before (code r)).trans fetched
    have seen' : ctrAccesses current i = some data := by rw [ctr_accesses_overlay, seen]
    have free := borrow_accesses_race_free _ _ _ owned (env.permitted tick current)
    refine ⟨result, .step live atSite form seen' grants free ?_, preserved⟩
    change CtrScheduledRun base authority env (tick + 1) (X86.step i {s with mem := incoming}) events {t with mem := result}
    rw [stepState]
    exact executed

end Crypto.AES128CTR.X86_64
