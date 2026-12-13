import Proofs.Poly1305.ARM64InitEqual
import Proofs.Poly1305.ARM64MacPrepare
import Proofs.Poly1305.ARM64MacTraceFragments
import Proofs.Poly1305.ARM64LinkedScheduling
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions enteredState frameMem writeWords_outside writeWords_canRead
  writeWords_canWrite read64_eq_of_cells stack_mask)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key)

def macRoutines : List LinkedRoutine := [.authenticate, .initialize, .absorb, .emit]

def linkedRegion (base : Word) (r : LinkedRoutine) : Region :=
  ⟨r.address base, Crypto.Keccak256.byteLength r.bytes⟩

def macKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def macMessageRegion (s : Arm64.State) (message : ByteList) : Region := ⟨s.readReg64 .x1, message.size⟩
def macHeaderRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1 + 8#64, 16⟩
def macPayloadRegion (s : Arm64.State) (message : ByteList) : Region :=
  ⟨s.readReg64 .x1 + BitVec.ofNat 64 message.offset, message.bytes.size⟩
def macTagRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 16⟩
def macStackRegion (s : Arm64.State) : Region := ⟨s.sp - 208#64, 208⟩

def macScope (base : Word) (s : Arm64.State) (message : ByteList) : BorrowScope where
  shared p := (macKeyRegion s).Contains p ∨ (macHeaderRegion s).Contains p ∨
    (macPayloadRegion s message).Contains p ∨ ∃ r ∈ macRoutines, (linkedRegion base r).Contains p
  exclusive p := (macStackRegion s).Contains p ∨ (macTagRegion s).Contains p

structure MacInvocation (base : Word) where
  cpu : Arm64.State
  fpcr : BitVec 32
  pc : cpu.pc = LinkedRoutine.authenticate.address base
  running : cpu.status = .Running
  code : ∀ r ∈ macRoutines, (r.program base).CodeLoaded cpu.mem
  codeExtent : ∀ r ∈ macRoutines, (linkedRegion base r).Valid
  stackAligned : cpu.spAligned = true
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  keyAligned : (macKeyRegion cpu).base.toNat % 8 = 0
  tagAligned : (macTagRegion cpu).base.toNat % 8 = 0
  messageAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  key : Key
  message : ByteList
  keyBytes : readBytes cpu.mem (macKeyRegion cpu).base 32 = key
  layout : message.WellFormed
  encoded : EncodedByteList cpu.mem (macMessageRegion cpu message).base message
  keyExtent : (macKeyRegion cpu).Valid
  tagExtent : (macTagRegion cpu).Valid
  stackExtent : (macStackRegion cpu).Valid
  messageCapacity : Nat
  messageCapacityValid : (⟨cpu.readReg64 .x1, messageCapacity⟩ : Region).Valid
  messageFits : message.size ≤ messageCapacity
  stackKey : (macStackRegion cpu).Disjoint (macKeyRegion cpu)
  stackTag : (macStackRegion cpu).Disjoint (macTagRegion cpu)
  stackCapacity : (macStackRegion cpu).Disjoint ⟨cpu.readReg64 .x1, messageCapacity⟩
  tagCapacity : (macTagRegion cpu).Disjoint ⟨cpu.readReg64 .x1, messageCapacity⟩
  tagKey : (macTagRegion cpu).Disjoint (macKeyRegion cpu)
  stackCode : ∀ r ∈ macRoutines, (macStackRegion cpu).Disjoint (linkedRegion base r)
  tagCode : ∀ r ∈ macRoutines, (macTagRegion cpu).Disjoint (linkedRegion base r)
  keyRead : ∀ p, (macKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  headerRead : ∀ p, (macHeaderRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  payloadRead : ∀ p, (macPayloadRegion cpu message).Contains p → cpu.mem.canRead p 1 = true
  tagWrite : ∀ p, (macTagRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (macStackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (macStackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true

theorem MacInvocation.messageExtent {base : Word} (call : MacInvocation base) :
    (macMessageRegion call.cpu call.message).Valid :=
  Nat.le_trans (Nat.add_le_add_left call.messageFits _) call.messageCapacityValid

private theorem MacInvocation.withinCapacity {base : Word} (call : MacInvocation base) (p : Word)
    (used : (macMessageRegion call.cpu call.message).Contains p) :
    (⟨call.cpu.readReg64 .x1, call.messageCapacity⟩ : Region).Contains p :=
  ⟨used.1, Nat.lt_of_lt_of_le used.2 (Nat.add_le_add_left call.messageFits _)⟩

theorem MacInvocation.stackMessage {base : Word} (call : MacInvocation base) :
    (macStackRegion call.cpu).Disjoint (macMessageRegion call.cpu call.message) :=
  fun p h => call.stackCapacity p ⟨h.1, call.withinCapacity p h.2⟩

theorem MacInvocation.tagMessage {base : Word} (call : MacInvocation base) :
    (macTagRegion call.cpu).Disjoint (macMessageRegion call.cpu call.message) :=
  fun p h => call.tagCapacity p ⟨h.1, call.withinCapacity p h.2⟩

def MacInvocation.traceInput {base : Word} (call : MacInvocation base) : MacTraceInput :=
  ⟨LinkedRoutine.authenticate.address base, call.cpu.sp, call.cpu.readReg64 .lr,
    (macKeyRegion call.cpu).base, (macMessageRegion call.cpu call.message).base, (macTagRegion call.cpu).base,
    call.message.offset, call.message.bytes.size⟩

def MacInvocation.Environment {base : Word} (call : MacInvocation base) :=
  BorrowEnvironment (macScope base call.cpu call.message) (fun _ => True)

def macWorkspace (s : Arm64.State) : Word := s.sp - 192#64

theorem workspace_base (s : Arm64.State) : macWorkspace s = (macStackRegion s).base + 16#64 := by
  simp only [macWorkspace, macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem save_base (s : Arm64.State) : s.sp - 96#64 = (macStackRegion s).base + 112#64 := by
  simp only [macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem MacInvocation.stack_canWrite {base : Word} (call : MacInvocation base) (i w : Nat) (hi : i + w ≤ 208) :
    call.cpu.mem.canWrite ((macStackRegion call.cpu).base + BitVec.ofNat 64 i) w = true :=
  caller_region_write _ _ call.stackExtent call.stackWrite i w hi

theorem MacInvocation.stack_canRead {base : Word} (call : MacInvocation base) (i w : Nat) (hi : i + w ≤ 208) :
    call.cpu.mem.canRead ((macStackRegion call.cpu).base + BitVec.ofNat 64 i) w = true :=
  caller_region_read _ _ call.stackExtent call.stackRead i w hi

private theorem MacInvocation.headerExtent {base : Word} (call : MacInvocation base) : (macHeaderRegion call.cpu).Valid := by
  have extent := call.messageExtent
  obtain ⟨offset, _, size, _⟩ := call.layout
  change (call.cpu.readReg64 .x1 + 8#64).toNat + 16 ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have reduced := Nat.mod_le ((call.cpu.readReg64 .x1).toNat + 8) (2 ^ 64)
  change (call.cpu.readReg64 .x1).toNat + call.message.size ≤ 2 ^ 64 at extent
  omega

theorem MacInvocation.payloadExtent {base : Word} (call : MacInvocation base) :
    (macPayloadRegion call.cpu call.message).Valid := by
  obtain ⟨_, _, offset, count⟩ := call.layout
  have limit := call.messageExtent
  change (call.cpu.readReg64 .x1).toNat + call.message.size ≤ 2 ^ 64 at limit
  change (call.cpu.readReg64 .x1 + BitVec.ofNat 64 call.message.offset).toNat + call.message.bytes.size ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have bits := Nat.mod_le call.message.offset (2 ^ 64)
  have addr := Nat.mod_le ((call.cpu.readReg64 .x1).toNat + call.message.offset % (2 ^ 64)) (2 ^ 64)
  omega

private theorem header_read {base : Word} (call : MacInvocation base) (i : Nat) (low : 8 ≤ i) (hi : i + 8 ≤ 24) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x1 + BitVec.ofNat 64 i) 8 = true := by
  have grant := caller_region_read _ _ call.headerExtent call.headerRead (i - 8) 8 (by change i - 8 + 8 ≤ 16; omega)
  change call.cpu.mem.canRead (call.cpu.readReg64 .x1 + 8#64 + BitVec.ofNat 64 (i - 8)) 8 = true at grant
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at grant
  exact grant

theorem mac_enter_checked : checkStraightLine macImage 0 (callerEnter 96) = true := by decide +kernel
theorem mac_header_checked : checkStraightLine macImage 32 macHeader = true := by decide +kernel

structure MacHeaderState (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  pc : u.pc = LinkedRoutine.authenticate.address base + 60#64
  live : u.status = .Running
  sp : u.sp = macWorkspace call.cpu
  initState : u.readReg64 .x1 = macWorkspace call.cpu
  initKey : u.readReg64 .x0 = (macKeyRegion call.cpu).base
  tag : u.readReg64 .x21 = (macTagRegion call.cpu).base
  source : u.readReg64 .x20 = (macPayloadRegion call.cpu call.message).base
  count : u.readReg64 .x22 = BitVec.ofNat 64 call.message.bytes.size
  memory : u.mem = frameMem call.cpu 96#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem mac_start {base : Word} (call : MacInvocation base) :
    ∃ ready events, LinkedExecution base call.cpu events ready ∧ events.length = 15 ∧ MacHeaderState base call ready ∧ events = startEvents call.traceInput := by
  let s := call.cpu
  have saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64 := by
    have aligned : (s.sp &&& 15#64) = 0#64 := beq_iff_eq.mp call.stackAligned
    have mod : s.sp.toNat % 16 = 0 := by
      have bits := congrArg BitVec.toNat aligned
      rw [BitVec.toNat_and] at bits
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0 at bits
      simpa only [Nat.and_two_pow_sub_one_eq_mod] using bits
    apply stack_mask
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have writes (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [save_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_canWrite (112 + 8 * i.val) 8 (by have := i.isLt; omega)
  let entered := runDecoded (callerEnter 96) s
  have fact : entered = reserveLocals (enteredState s 96#64) 96 := enter_caller _ _ call.stackAligned saveAligned writes
  have entrySP : entered.sp = macWorkspace s := by
    rw [fact]
    simp [reserveLocals, enteredState, macWorkspace, BitVec.sub_sub, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setMem]
  have entryPC : entered.pc = LinkedRoutine.authenticate.address base + 32#64 := by
    rw [fact]
    simp [reserveLocals, enteredState, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, call.pc, s, BitVec.add_assoc]
  have entryMem : entered.mem = frameMem s 96#64 := by rw [fact]; rfl
  have entryLive : entered.status = .Running := by rw [fact]; exact call.running
  have key : entered.readReg64 .x0 = s.readReg64 .x0 := by
    rw [fact]
    simp [reserveLocals, enteredState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]
  have message : entered.readReg64 .x1 = s.readReg64 .x1 := by
    rw [fact]
    simp [reserveLocals, enteredState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]
  have target : entered.readReg64 .x2 = s.readReg64 .x2 := by
    rw [fact]
    simp [reserveLocals, enteredState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]
  have permissions (i : Nat) (low : 8 ≤ i) (hi : i + 8 ≤ 24) :
      entered.mem.canRead (entered.readReg64 .x1 + BitVec.ofNat 64 i) 8 = true := by
    rw [entryMem, message, frameMem]
    exact writeWords_canRead _ _ _ 12 _ _ (header_read call i low hi)
  have word (i : Nat) (hi : i + 8 ≤ 24) :
      entered.mem.read64 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
        s.mem.read64 (s.readReg64 .x1 + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    rw [entryMem, frameMem, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply writeWords_outside
    have holder := caller_region_contains_offset (macMessageRegion s call.message) call.messageExtent
      (i + j.val) (by
        change i + j.val < call.message.size
        obtain ⟨offset, _, size, _⟩ := call.layout
        have := j.isLt
        omega)
    have away : 208 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 (i + j.val) - (macStackRegion s).base).toNat :=
      caller_outside_delta (macStackRegion s) call.stackExtent _ (fun inside => call.stackMessage _ ⟨inside, holder⟩)
    rw [save_base, Crypto.HMACSHA256.copy_offset_distance _ _ 112 (Nat.le_trans (by decide : 112 ≤ 208) away)]
    change 96 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 (i + j.val) - (macStackRegion s).base).toNat - 112
    omega

  have off : entered.mem.read64 (entered.readReg64 .x1 + 8#64) = BitVec.ofNat 64 call.message.offset := by
    rw [message]
    exact (word 8 (by decide)).trans call.encoded.offset
  have len : entered.mem.read64 (entered.readReg64 .x1 + 16#64) = BitVec.ofNat 64 call.message.bytes.size := by
    rw [message]
    exact (word 16 (by decide)).trans call.encoded.count
  have code : (macImage (LinkedRoutine.authenticate.address base)).CodeLoaded s.mem := call.code .authenticate (by simp [macRoutines])
  obtain ⟨first, prologue⟩ := fragment_replay mac_enter_checked (by simpa [s] using call.pc) code entryLive
  obtain ⟨_, output, source, count, state, initKey, stack, memory, moved, live⟩ :=
    mac_header_effect entered (permissions 8 (by decide) (by decide)) (permissions 16 (by decide) (by decide))
  obtain ⟨last, header⟩ := fragment_replay mac_header_checked entryPC
    (prologue.keeps_code (checkStraightLine_permitted mac_enter_checked) code) (live.trans entryLive)
  have front := prologue.linked (routine := .authenticate) (checkStraightLine_permitted mac_enter_checked)
  have back := header.linked (routine := .authenticate) (checkStraightLine_permitted mac_header_checked)
  refine ⟨_, _, front.append back, ?_,
    ⟨?_, live.trans entryLive, stack.trans entrySP, state.trans entrySP, initKey.trans key, output.trans target,
      by rw [source, off, message]; rfl, count.trans len, memory.trans entryMem⟩, ?_⟩
  · rw [List.length_append, prologue.event_count, header.event_count]
    decide +kernel
  · rw [moved, entryPC, BitVec.add_assoc]
    rfl
  · rw [prologue.decoded_events, header.decoded_events, mac_enter_events s call.stackAligned saveAligned writes,
      mac_header_events entered (permissions 8 (by decide) (by decide)) (permissions 16 (by decide) (by decide))]
    rw [macEnterEvents, macHeaderEvents, entryPC, entrySP, message, show s.pc = _ from call.pc]
    simp only [startEvents, MacInvocation.traceInput, MacTraceInput.localSP, macWorkspace, macMessageRegion,
      List.append_assoc, List.cons_append, List.nil_append, BitVec.add_assoc]
    rfl

end Crypto.Poly1305.ARM64
