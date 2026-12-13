import Proofs.Poly1305.RISCV64MacFragments
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width reg_put reg_advance)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Key)

def macRoutines : List CallRoutine := [.authenticate, .initialize, .absorb, .emit]
def linkedRegion (base : Word) (r : CallRoutine) : Region :=
  ⟨routineAddress base r, byteLength (routineInstructions r)⟩

/-- Sail can fetch four bytes even at a compressed return. -/
def macLinkedRegion (base : Word) (r : CallRoutine) : Region :=
  ⟨routineAddress base r, byteLength (routineInstructions r) + 2⟩
def macKeyRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def macMessageRegion (s : CPU) (m : ByteList) : Region := ⟨s.reg 11#5, m.size⟩
def macHeaderRegion (s : CPU) : Region := ⟨s.reg 11#5 + 8#64, 16⟩
def macPayloadRegion (s : CPU) (m : ByteList) : Region :=
  ⟨s.reg 11#5 + BitVec.ofNat 64 m.offset, m.bytes.size⟩
def macTagRegion (s : CPU) : Region := ⟨s.reg 12#5, 16⟩
def macStackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 240#64, 240⟩

def macScope (base : Word) (s : CPU) (m : ByteList) : BorrowScope where
  shared p := (macKeyRegion s).Contains p ∨ (macHeaderRegion s).Contains p ∨
    (macPayloadRegion s m).Contains p ∨ ∃ r ∈ macRoutines, (macLinkedRegion base r).Contains p
  exclusive p := (macStackRegion s).Contains p ∨ (macTagRegion s).Contains p

structure MacInvocation (base : Word) where
  cpu : CPU
  pc : cpu.pc = routineAddress base .authenticate
  code : ∀ r ∈ macRoutines, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ macRoutines, CodeGrants (routineInstructions r) (routineAddress base r) cpu
  codeExtent : ∀ r ∈ macRoutines, (macLinkedRegion base r).Valid
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  messageAlign : (cpu.reg 11#5).toNat % 8 = 0
  tagAlign : (cpu.reg 12#5).toNat % 8 = 0
  key : Key
  message : ByteList
  keyEncoding : readBytes cpu.mem (macKeyRegion cpu).base 32 = key
  layout : message.WellFormed
  encoded : EncodedByteList cpu.mem (macMessageRegion cpu message).base message
  keyExtent : (macKeyRegion cpu).Valid
  messageCapacity : Nat
  messageCapacityValid : (⟨cpu.reg 11#5, messageCapacity⟩ : Region).Valid
  messageFits : message.size ≤ messageCapacity
  stackExtent : (macStackRegion cpu).Valid
  tagExtent : (macTagRegion cpu).Valid
  stackKey : (macStackRegion cpu).Disjoint (macKeyRegion cpu)
  stackCapacity : (macStackRegion cpu).Disjoint ⟨cpu.reg 11#5, messageCapacity⟩
  tagCapacity : (macTagRegion cpu).Disjoint ⟨cpu.reg 11#5, messageCapacity⟩
  stackTag : (macStackRegion cpu).Disjoint (macTagRegion cpu)
  tagKey : (macTagRegion cpu).Disjoint (macKeyRegion cpu)
  stackCode : ∀ r ∈ macRoutines, (macStackRegion cpu).Disjoint (macLinkedRegion base r)
  tagCode : ∀ r ∈ macRoutines, (macTagRegion cpu).Disjoint (macLinkedRegion base r)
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
    (⟨call.cpu.reg 11#5, call.messageCapacity⟩ : Region).Contains p :=
  ⟨used.1, Nat.lt_of_lt_of_le used.2 (Nat.add_le_add_left call.messageFits _)⟩

theorem MacInvocation.stackMessage {base : Word} (call : MacInvocation base) :
    (macStackRegion call.cpu).Disjoint (macMessageRegion call.cpu call.message) :=
  fun p h => call.stackCapacity p ⟨h.1, call.withinCapacity p h.2⟩

theorem MacInvocation.tagMessage {base : Word} (call : MacInvocation base) :
    (macTagRegion call.cpu).Disjoint (macMessageRegion call.cpu call.message) :=
  fun p h => call.tagCapacity p ⟨h.1, call.withinCapacity p h.2⟩

def macWorkspace (s : CPU) : Word := reservedStack s 96
def macFrame (s : CPU) : Arm64.Memory := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem mac_workspace (s : CPU) : macWorkspace s = (macStackRegion s).base + 32#64 := by
  simp only [macWorkspace, reservedStack, macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem mac_saved_base (s : CPU) : savedBase s = (macStackRegion s).base + 128#64 := by
  simp only [savedBase, macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem mac_frame_outside (s : CPU) (p : Word) (outside : 240 ≤ (p - (macStackRegion s).base).toNat) :
    (macFrame s).cells p = s.mem.cells p := by
  rw [macFrame, mac_saved_base]
  exact writeWords_outside _ _ _ 13 p (by
    rw [copy_offset_distance _ _ 128 (by omega)]
    omega)

theorem MacInvocation.frame_header {base : Word} (call : MacInvocation base) :
    EncodedByteList (macFrame call.cpu) (call.cpu.reg 11#5) call.message :=
  call.encoded.preserved call.layout (Nat.le_refl _) call.messageExtent (fun p inside =>
    mac_frame_outside call.cpu p (caller_outside_delta _ call.stackExtent p
      (fun hit => call.stackMessage p ⟨hit, inside⟩)))

theorem MacInvocation.stack_canWrite {base : Word} (call : MacInvocation base) (i w : Nat) (fits : i + w ≤ 240) :
    call.cpu.mem.canWrite ((macStackRegion call.cpu).base + BitVec.ofNat 64 i) w = true :=
  caller_region_write _ _ call.stackExtent call.stackWrite i w fits

theorem MacInvocation.stack_canRead {base : Word} (call : MacInvocation base) (i w : Nat) (fits : i + w ≤ 240) :
    call.cpu.mem.canRead ((macStackRegion call.cpu).base + BitVec.ofNat 64 i) w = true :=
  caller_region_read _ _ call.stackExtent call.stackRead i w fits

theorem MacInvocation.header_canRead {base : Word} (call : MacInvocation base) (i : Nat) (low : 8 ≤ i) (fits : i + 8 ≤ 24) :
    call.cpu.mem.canRead (call.cpu.reg 11#5 + BitVec.ofNat 64 i) 8 = true := by
  have extent := call.messageExtent
  change (call.cpu.reg 11#5).toNat + call.message.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, limit⟩ := call.layout
  have valid : (macHeaderRegion call.cpu).Valid := by
    change (call.cpu.reg 11#5 + 8#64).toNat + 16 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have reduced := Nat.mod_le ((call.cpu.reg 11#5).toNat + 8) (2 ^ 64)
    omega
  have grant := caller_region_read _ _ valid call.headerRead (i - 8) 8 (by change i - 8 + 8 ≤ 16; omega)
  change call.cpu.mem.canRead (call.cpu.reg 11#5 + 8#64 + BitVec.ofNat 64 (i - 8)) 8 = true at grant
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at grant
  exact grant

theorem mac_workspace_aligned {base : Word} (call : MacInvocation base) :
    (macWorkspace call.cpu).toNat % 8 = 0 := by
  have stack := call.stackAlign
  simp only [macWorkspace, reservedStack, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change (2 ^ 64 - 208 + (call.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  omega

private theorem saved_offset_aligned (localBytes : Nat) (align : localBytes % 8 = 0) (slot : FrameSlot) :
    (savedOffset localBytes slot).toNat % 8 = 0 := by
  simp only [savedOffset, BitVec.toNat_ofNat]
  omega

private theorem spill_events (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    dataEvents (slots.map fun slot => scalar (.store .double slot.register 2#5 (savedOffset localBytes slot)) 2) s =
      slots.map (fun slot => .write (frameSlotAddress localBytes s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let store := scalar (.store .double slot.register 2#5 (savedOffset localBytes slot)) 2
    change .write (frameSlotAddress localBytes s slot) .double ::
      dataEvents _ (store.step s) = _
    rw [ih]
    rfl

theorem caller_enter_data (localBytes : Nat) (s : CPU) :
    dataEvents (callerEnter localBytes) s =
      frameSlots.map (fun slot => .write (reservedStack s localBytes + savedOffset localBytes slot) .double) := by
  have sp : ((scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (localBytes + 112))) 2).step s).reg 2#5 =
      reservedStack s localBytes := by
    simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reservedStack, reg_put, BitVec.sub_eq_add_neg]
  change dataEvents _ ((scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (localBytes + 112))) 2).step s) = _
  rw [spill_events]
  simp only [frameSlotAddress, sp]

theorem mac_header_data (s : CPU) :
    dataEvents macHeader s = [.read (s.reg 11#5 + 8#64) .double, .read (s.reg 11#5 + 16#64) .double] := by
  simp (config := {decide := true}) [dataEvents, macHeader, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

theorem LinkedReplay.fragment {base : Word} {routines : List CallRoutine} {s t : CPU}
    {first : List (List Access)} (prior : LinkedReplay routines base s first t) {r : CallRoutine}
    {off : Nat} {ops : List Op} (member : r ∈ routines)
    (checked : checkFragment (routineInstructions r) off ops = true)
    (pc : t.pc = routineAddress base r + BitVec.ofNat 64 off)
    (code : loaded (routineInstructions r) (routineAddress base r) s)
    (grants : CodeGrants (routineInstructions r) (routineAddress base r) s)
    (data : DataGrants ops t) :
    ∃ events, LinkedReplay routines base s (first ++ events) (execute ops t) ∧
      Replay (routineInstructions r) (routineAddress base r) t ops events (execute ops t) := by
  obtain ⟨keep, loaded⟩ := prior.keeps_code grants code
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded keep data
  exact ⟨events, prior.append (run.linked member), run⟩

def callerStartEvents (s : CPU) : List (List Access) :=
  observations (callerEnter 96) s ++ observations macHeader (execute (callerEnter 96) s)

theorem caller_start_values (s : CPU) :
    let entered := execute (callerEnter 96) s
    entered.pc = s.pc + 28#64 ∧ entered.reg 11#5 = s.reg 11#5 := by
  obtain ⟨regs, pc, _⟩ := caller_enter_execution s 96
  have same : (execute (callerEnter 96) s).reg 11#5 = (s.put 2#5 (reservedStack s 96)).reg 11#5 := by
    simp only [Crypto.RISCV64.CPU.reg, regs]
  refine ⟨pc, same.trans ?_⟩
  rw [reg_put, if_neg (by decide : (11#5 : Reg) ≠ 0), if_neg (by decide : (11#5 : Reg) ≠ 2#5)]

structure MacHeaderState (base : Word) (call : MacInvocation base) (out : CPU) : Prop where
  pc : out.pc = callPC base .macInit
  stack : out.reg 2#5 = macWorkspace call.cpu
  key : out.reg 10#5 = (macKeyRegion call.cpu).base
  state : out.reg 11#5 = macWorkspace call.cpu
  target : out.reg 19#5 = (macTagRegion call.cpu).base
  source : out.reg 18#5 = (macPayloadRegion call.cpu call.message).base
  count : out.reg 20#5 = BitVec.ofNat 64 call.message.bytes.size
  memory : out.mem = macFrame call.cpu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem mac_start {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.cpu events out ∧
      events.length = 21 ∧ MacHeaderState base call out ∧ events = callerStartEvents call.cpu := by
  let s := call.cpu
  let entered := execute (callerEnter 96) s
  have geo : ∀ slot ∈ frameSlots, slot.index < 13 := by
    have checked : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
    intro slot hit
    exact of_decide_eq_true (List.all_eq_true.mp checked slot hit)
  have enters : DataGrants (callerEnter 96) s := by
    apply data_grants_of_events
    rw [caller_enter_data]
    intro a ha
    obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp ha
    have aligned := aligned_add (macWorkspace s) (savedOffset 96 slot)
      (mac_workspace_aligned call) (saved_offset_aligned 96 (by decide) slot)
    have allowed : s.mem.canWrite (macWorkspace s + savedOffset 96 slot) 8 = true := by
      rw [mac_workspace, savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_canWrite (32 + (96 + 8 * slot.index)) 8 (by have := geo slot inside; omega)
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    exact ⟨aligned, allowed⟩
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have loaded := call.code .authenticate member
  have code := call.codeGrants .authenticate member
  obtain ⟨front, prologue⟩ := fragment_replay caller_frames_checked.1
    (by simpa only [BitVec.add_zero] using call.pc) loaded code enters
  have start := prologue.linked (r := .authenticate) member
  obtain ⟨regs, pc, memory⟩ := caller_enter_execution s 96
  have sp : entered.reg 2#5 = macWorkspace s := by
    change (execute (callerEnter 96) s).reg 2#5 = _
    have same : (execute (callerEnter 96) s).reg 2#5 = (s.put 2#5 (reservedStack s 96)).reg 2#5 := by
      simp only [Crypto.RISCV64.CPU.reg, regs]
    rw [same, reg_put]
    rfl
  have keeps (r : Reg) (other : r ≠ 2#5) : entered.reg r = s.reg r := by
    change (execute (callerEnter 96) s).reg r = _
    have same : (execute (callerEnter 96) s).reg r = (s.put 2#5 (reservedStack s 96)).reg r := by
      simp only [Crypto.RISCV64.CPU.reg, regs]
    rw [same, reg_put, if_neg other]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have hdr : DataGrants macHeader entered := by
    apply data_grants_of_events
    rw [mac_header_data, keeps 11#5 (by decide)]
    have read (i : Nat) (low : 8 ≤ i) (hi : i + 8 ≤ 24) (aligned : (BitVec.ofNat 64 i).toNat % 8 = 0) :
        (Access.read (s.reg 11#5 + BitVec.ofNat 64 i) .double).permitted entered.mem = true := by
      simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨aligned_add _ _ call.messageAlign aligned, start.read_grant _ _ (call.header_canRead i low hi)⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact read 8 (by decide) (by decide) (by decide)
    · exact read 16 (by decide) (by decide) (by decide)
  have next : entered.pc = routineAddress base .authenticate + 28#64 := pc.trans (congrArg (· + 28#64) call.pc)
  obtain ⟨rear, full, header⟩ := start.fragment member mac_fragments_checked.1 next loaded code hdr
  obtain ⟨mem, moved, stack, src, size, tag, state, key⟩ := mac_header_effect entered
  have eq : entered.mem = macFrame s := memory
  refine ⟨_, _, full, ?_, ⟨?_, stack.trans sp, key.trans (keeps 10#5 (by decide)), state.trans sp,
    tag.trans (keeps 12#5 (by decide)), ?_, ?_, mem.trans eq⟩, ?_⟩
  · rw [List.length_append, prologue.event_count, header.event_count]
    decide +kernel
  · rw [moved, next, BitVec.add_assoc]
    rfl
  · rw [src, keeps 11#5 (by decide), eq, call.frame_header.offset]
    rfl
  · rw [size, keeps 11#5 (by decide), eq, call.frame_header.count]
  · rw [prologue.observations_eq, header.observations_eq]
    rfl

end Crypto.Poly1305.RISCV64
