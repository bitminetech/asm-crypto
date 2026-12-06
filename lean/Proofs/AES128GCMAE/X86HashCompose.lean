import Proofs.AES128GCMAE.X86HashData
import Proofs.AES128GCMAE.X86HashTiming

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (inputRegion message callCode count)
open Crypto.Reference (gcmBlockValue gcmRequired gcmLengths gcmCiphertext gcmCiphertext_size aes128Expand gcmJ0)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (cipher)

def referenceCiphertext {base : Val} (call : Invocation base) :=
  gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes

def hashKey {base : Val} (call : Invocation base) :=
  gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

def accumulator {base : Val} (call : Invocation base) (s : Cpu) :=
  gcmBlockValue (blockAt s.mem (wrapperStack call.cpu + 768#64))

def aadValue {base : Val} (call : Invocation base) := ethUpdate 0 (hashKey call) call.associated.bytes
def textValue {base : Val} (call : Invocation base) := ethUpdate (aadValue call) (hashKey call) (referenceCiphertext call)
def authenticationValue {base : Val} (call : Invocation base) :=
  AES128GHASH.mul (textValue call ^^^ gcmBlockValue (gcmLengths call.associated.bytes.size call.plaintext.bytes.size)) (hashKey call)

def HasCiphertext {base : Val} (call : Invocation base) (s : Cpu) : Prop :=
  ∀ i (fits : i < call.plaintext.bytes.size),
    s.mem.read ((ciphertextPayload call).base + BitVec.ofNat 64 i) =
      ((referenceCiphertext call)[i]'(by rwa [referenceCiphertext, gcmCiphertext_size])).toBitVec

structure HashState {base : Val} (call : Invocation base) (s : Cpu) (value : AES128GHASH.Block) : Prop where
  stack : s.regs.get .rsp = wrapperStack call.cpu
  live : s.ms = none
  work : WorkRegisters call.cpu s
  accum : accumulator call s = value
  key : blockAt s.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  bytes : HasCiphertext call s

theorem HashPhaseResult.update {base : Val} {site : HashSite} {call : Invocation base} {s out : Cpu}
    {value : AES128GHASH.Block} (r : HashPhaseResult site call s out) (before : HashState call s value)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    HashState call out (ethUpdate value (hashKey call) (message s.mem (inputRegion s).base (inputRegion s).bytes)) := by
  refine ⟨r.stack, r.live, r.work, ?_, ?_, ?_, ?_⟩
  · have effect := r.accum
    rw [before.key] at effect
    exact effect.trans (congrArg (fun v => ethUpdate v (hashKey call) _) before.accum)
  · exact (r.keeps_block 704 (by decide)).trans before.key
  · exact (r.keeps_block 720 (by decide)).trans before.mask
  · intro i fits
    have g := ciphertext_payload_geometry call room
    have there := caller_region_contains_offset _ g.1 i fits
    exact (r.keeps_output _ (g.2 _ there)).trans (before.bytes i fits)

theorem HashState.same_memory {base : Val} {call : Invocation base} {s t : Cpu} {value : AES128GHASH.Block}
    (before : HashState call s value) (memory : t.mem = s.mem) (args : HashArguments call t) : HashState call t value := by
  refine ⟨args.stack, args.live, args.work, ?_, ?_, ?_, ?_⟩
  · simpa only [accumulator, memory] using before.accum
  · rw [memory]; exact before.key
  · rw [memory]; exact before.mask
  · unfold HasCiphertext
    rw [memory]
    exact before.bytes

theorem static_length (pc : Val) (code : List Instr) (data : List (List Crypto.ARM64.Imported.DataAccess)) :
    (Crypto.HMACSHA256.X86_64.staticEvents pc code data).length = min code.length data.length := by
  have slots (pc : Val) : (Crypto.HMACSHA256.X86_64.rangeAddresses pc code).length = code.length := by
    induction code generalizing pc with
    | nil => rfl
    | cons h t ih => simp only [Crypto.HMACSHA256.X86_64.rangeAddresses, List.length_cons, ih]
  simp only [Crypto.HMACSHA256.X86_64.staticEvents, List.length_zip, slots, ← Nat.min_assoc, Nat.min_self]

private theorem aad_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s 0)
    (pc : s.rip = wrapperPC base 0x133)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base 0x156 ∧ HashState call out (aadValue call) ∧ AuthTrace call .aad out events ∧
      events.length = 7 + (callCode call.associated.bytes.size).length ∧
      (∀ p, ¬(regionSlice (callStack call.cpu) 1432 16).Contains p →
        ¬(regionSlice (callStack call.cpu) 584 80).Contains p → out.mem.read p = s.mem.read p) := by
  obtain ⟨setup, args, pos, input⟩ := place_aad_hash call start pc before.live before.stack before.work
  obtain ⟨out, localEvents, phase, bound, effect, trace⟩ := hash_phase .aad call (start.append setup) pos args
    (by rw [input]; exact aad_link call)
  have mem : (execute associatedArgs s).mem = s.mem := (place_associated_arguments s before.live).memory
  have next := effect.update (before.same_memory mem args) room
  have encoded := aad_message call (start.append setup)
  rw [input, encoded] at next
  refine ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩, ?_, ?_⟩
  · have length := congrArg Region.bytes input
    change (count (execute associatedArgs s)).toNat = call.associated.bytes.size at length
    rw [List.length_append, bound, length, ← Nat.add_assoc, static_length]
    rw [show associatedArgs.length = 6 by rw [x86_payload_code.2.1]; rfl]
    rfl
  · intro p y stack
    rw [effect.frame p y stack, mem]

private theorem ciphertext_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s (aadValue call))
    (pc : s.rip = wrapperPC base 0x156)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base 0x175 ∧ HashState call out (textValue call) ∧ AuthTrace call .ciphertext out events ∧
      events.length = 6 + (callCode call.plaintext.bytes.size).length ∧
      (∀ p, ¬(regionSlice (callStack call.cpu) 1432 16).Contains p →
        ¬(regionSlice (callStack call.cpu) 584 80).Contains p → out.mem.read p = s.mem.read p) := by
  obtain ⟨setup, args, pos, input⟩ := place_ciphertext_hash call start pc before.live before.stack before.work room
  obtain ⟨out, localEvents, phase, bound, effect, trace⟩ := hash_phase .ciphertext call (start.append setup) pos args
    (by rw [input]; exact ciphertext_link call room)
  have mem : (execute authenticationArgs s).mem = s.mem := (place_authentication_arguments s before.live).memory
  have atHash := before.same_memory mem args
  have next := effect.update atHash room
  have encoded := ciphertext_message call atHash.bytes
  rw [input, encoded] at next
  refine ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩, ?_, ?_⟩
  · have length := congrArg Region.bytes input
    change (count (execute authenticationArgs s)).toNat = call.plaintext.bytes.size at length
    rw [List.length_append, bound, length, ← Nat.add_assoc, static_length]
    rw [show authenticationArgs.length = 5 by rw [x86_payload_code.2.2]; rfl]
    rfl
  · intro p y stack
    rw [effect.frame p y stack, mem]

end Crypto.AES128GCMAE.X86_64

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (inputRegion message callCode count)
open Crypto.Reference (gcmBlockValue gcmRequired gcmLengths)

def lengthPayload {base : Val} (call : Invocation base) : ByteArray :=
  ⟨(gcmLengths call.associated.bytes.size call.plaintext.bytes.size).toArray⟩

theorem length_payload_size {base : Val} (call : Invocation base) : (lengthPayload call).size = 16 :=
  Vector.size_toArray (gcmLengths call.associated.bytes.size call.plaintext.bytes.size)

theorem length_update {base : Val} (call : Invocation base) :
    ethUpdate (textValue call) (hashKey call) (lengthPayload call) = authenticationValue call := by
  unfold ethUpdate authenticationValue
  rw [length_payload_size]
  change AES128GHASH.mul (textValue call ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0) (hashKey call) = _
  congr 2

private theorem length_keeps_outside {base : Val} (call : Invocation base) {s : Cpu}
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (p : Val)
    (outside : ¬(lengthRegion call.cpu).Contains p) :
    (lengthMemory s).read p = s.mem.read p := by
  have away : ¬(workSlot (wrapperStack call.cpu) 784 16).Contains p := by
    rw [workspace_slot_eq]
    exact outside
  unfold lengthMemory
  rw [stack, workspace_store_keep call 784 16 792 .q (by decide) (by decide) (by decide) away,
    workspace_store_keep call 784 16 784 .q (by decide) (by decide) (by decide) away]

private theorem length_keeps_block {base : Val} (call : Invocation base) {s : Cpu}
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (off : Nat) (before : off + 16 ≤ 784) :
    blockAt (lengthMemory s) (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  unfold lengthMemory
  rw [stack, write_outside_block call off 792 .q _ _ (by omega) (by decide) (.inl (by omega)),
    write_outside_block call off 784 .q _ _ (by omega) (by decide) (.inl before)]

private theorem length_message {base : Val} (call : Invocation base) (s : Cpu)
    (input : inputRegion s = lengthRegion call.cpu)
    (payload : blockAt s.mem (wrapperStack call.cpu + 784#64) =
      gcmLengths call.associated.bytes.size call.plaintext.bytes.size) :
    message s.mem (inputRegion s).base (inputRegion s).bytes = lengthPayload call := by
  have regionBase : (lengthRegion call.cpu).base = wrapperStack call.cpu + 784#64 := by
    rw [lengthRegion, regionSlice, workspace_address, BitVec.add_assoc]
    rfl
  rw [input, regionBase]
  apply message_equals _ _ _ _ (length_payload_size call).symm
  intro i inside
  have fits : i < 16 := by rwa [length_payload_size] at inside
  have data := congrArg (fun block : EthLib.Cryptography.Aes.Block => block[i]) payload
  have check := congrArg UInt8.toBitVec data
  simpa only [blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, lengthPayload, Vector.getElem_toArray] using check

end Crypto.AES128GCMAE.X86_64

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH.X86_64 (inputRegion message callCode count)
open Crypto.Reference (gcmRequired)

attribute [local irreducible] execute message Mem.writeSize Mem.readSize

set_option maxRecDepth 11500 in
set_option maxHeartbeats 4000000 in
private theorem length_run {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (before : HashState call s (textValue call))
    (pc : s.rip = wrapperPC base 0x175)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      out.rip = wrapperPC base 0x1c1 ∧ HashState call out (authenticationValue call) ∧ AuthTrace call .lengths out events ∧
      events.length = 14 + (callCode 16).length ∧
      (∀ p, ¬(regionSlice (callStack call.cpu) 1432 16).Contains p → ¬(regionSlice (callStack call.cpu) 584 80).Contains p →
        ¬(lengthRegion call.cpu).Contains p → out.mem.read p = s.mem.read p) := by
  let placed := execute lengthArgs s
  obtain ⟨setup, args, pos, input, payload⟩ := place_length_hash call start pc before.live before.stack before.work
  obtain ⟨out, localEvents, phase, bound, effect, trace⟩ := hash_phase .lengths call (start.append setup) pos args
    (by rw [input]; exact lengths_link call)
  have mem : placed.mem = lengthMemory s := (length_arguments s before.live).memory
  have encoded := length_message call placed input payload
  have placedState : HashState call placed (textValue call) := by
    refine ⟨args.stack, args.live, args.work, ?_, ?_, ?_, ?_⟩
    · unfold accumulator
      rw [mem, length_keeps_block call before.stack 768 (by decide)]
      exact before.accum
    · rw [mem, length_keeps_block call before.stack 704 (by decide)]
      exact before.key
    · rw [mem, length_keeps_block call before.stack 720 (by decide)]
      exact before.mask
    · intro i fits
      rw [mem, length_keeps_outside call before.stack]
      · exact before.bytes i fits
      · intro hit
        have area := ciphertext_payload_geometry call room
        have active := caller_region_contains_offset _ area.1 i fits
        exact call.stackOutput _ ⟨(stack_slot call 1448 16 (by decide)).2 _ hit, area.2 _ active⟩
  have next := effect.update placedState room
  rw [encoded, length_update call] at next
  refine ⟨out, _, setup.append phase, effect.returns, next, ⟨_, _, input, trace, rfl⟩, ?_, ?_⟩
  · have length := congrArg Region.bytes input
    change (count placed).toNat = 16 at length
    rw [List.length_append, bound, length, ← Nat.add_assoc, static_length]
    rw [show lengthArgs.length = 13 by rw [x86_length_code]; rfl]
    rfl
  · intro p y stack away
    rw [effect.frame p y stack, mem]
    exact length_keeps_outside call before.stack p away

def hashBudget {base : Val} (call : Invocation base) :=
  27 + (callCode call.associated.bytes.size).length + (callCode call.plaintext.bytes.size).length + (callCode 16).length

structure AuthenticationTrace {base : Val} (call : Invocation base) (out : Cpu) (events : List Event) : Prop where
  phases : ∃ a b aadEvents ctEvents lenEvents, AuthTrace call .aad a aadEvents ∧ AuthTrace call .ciphertext b ctEvents ∧
    AuthTrace call .lengths out lenEvents ∧ events = (aadEvents ++ ctEvents) ++ lenEvents

theorem AuthenticationTrace.same_observations {base : Val} {a b : Invocation base} {s t : Cpu} {left right : List Event}
    (same : SamePublic a b) (traceA : AuthenticationTrace a s left) (traceB : AuthenticationTrace b t right) : left = right := by
  obtain ⟨_, _, _, _, _, aadA, ctA, lenA, showA⟩ := traceA.phases
  obtain ⟨_, _, _, _, _, aadB, ctB, lenB, showB⟩ := traceB.phases
  rw [showA, showB, aadA.same_observations same aadB, ctA.same_observations same ctB, lenA.same_observations same lenB]

set_option maxRecDepth 11000 in
theorem authenticate {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (initial : HashState call s 0)
    (pc : s.rip = wrapperPC base 0x133)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧ out.rip = wrapperPC base 0x1c1 ∧
      HashState call out (authenticationValue call) ∧ AuthenticationTrace call out events ∧
      events.length ≤ hashBudget call ∧
      (∀ p, ¬(regionSlice (callStack call.cpu) 1432 16).Contains p → ¬(regionSlice (callStack call.cpu) 584 80).Contains p →
        ¬(lengthRegion call.cpu).Contains p → out.mem.read p = s.mem.read p) := by
  obtain ⟨a, ea, aad, pcA, stateA, traceA, countA, memoryA⟩ := aad_run call start initial pc room
  obtain ⟨b, eb, ct, pcB, stateB, traceB, countB, memoryB⟩ := ciphertext_run call (start.append aad) stateA pcA room
  obtain ⟨out, ec, len, pcC, stateC, traceC, countC, memoryC⟩ := length_run call ((start.append aad).append ct) stateB pcB room
  refine ⟨out, _, (aad.append ct).append len, pcC, stateC, ⟨a, b, ea, eb, ec, traceA, traceB, traceC, rfl⟩, ?_, ?_⟩
  · simp only [hashBudget, List.length_append]
    omega
  · intro p y frame n
    exact (memoryC p y frame n).trans ((memoryB p y frame).trans (memoryA p y frame))

end Crypto.AES128GCMAE.X86_64
