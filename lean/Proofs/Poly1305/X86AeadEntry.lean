import Proofs.Poly1305.X86MacStart
import Proofs.Poly1305.X86AeadTraceFragment
import Proofs.Poly1305.X86BlocksFrameAccess
import Proofs.Poly1305.X86AeadGates
import Proofs.Poly1305.AeadContract
import Proofs.ChaCha20.X86BlockEqual

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase pushedMemory saveSlots)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)

def aeadRoutine : AeadMode → CallRoutine
  | .seal => .seal
  | .openPacket => .openPacket

def aeadRoutines (mode : AeadMode) : List CallRoutine :=
  [aeadRoutine mode, .initialize, .absorb, .emit, .chaCha20, .chaCha20Xor]

def aeadStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 352#64, 352⟩
def aeadWorkspace (s : Cpu) : Word := callerStack s 168#64
def aeadKey (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def aeadNonce (s : Cpu) : Region := ⟨s.regs.get .rsi, 12⟩
def aeadText (s : Cpu) (text : ByteList) : Region := ⟨s.regs.get .rdx, text.size⟩
def aeadAad (s : Cpu) (aad : ByteList) : Region := ⟨s.regs.get .rcx, aad.size⟩
def aeadOutput (s : Cpu) (capacity : Nat) : Region := ⟨s.regs.get .r8, capacity⟩
def aeadHeader (p : Word) : Region := ⟨p, 24⟩
def aeadPayload (p : Word) (value : ByteList) : Region :=
  ⟨p + BitVec.ofNat 64 value.offset, value.bytes.size⟩

def aeadInputs (s : Cpu) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadText s text, aeadAad s aad]

def aeadReads (s : Cpu) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadHeader (s.regs.get .rdx), aeadHeader (s.regs.get .rcx),
   aeadPayload (s.regs.get .rdx) text, aeadPayload (s.regs.get .rcx) aad, macLinkRegion s]

def aeadCipherLiteral (base : Word) : Region :=
  Crypto.ChaCha20.X86_64.blockLiteralRegion (routineAddress base .chaCha20)

def aeadScope (base : Word) (mode : AeadMode) (s : Cpu) (text aad : ByteList) (capacity : Nat) : BorrowScope where
  shared p := (∃ r ∈ aeadReads s text aad, r.Contains p) ∨
    ((aeadCipherLiteral base).Contains p ∨ ∃ r ∈ aeadRoutines mode, (linkedRegion base r).Contains p)
  exclusive p := (aeadStack s).Contains p ∨ (aeadOutput s capacity).Contains p

structure AeadInvocation (base : Word) (mode : AeadMode) where
  cpu : Cpu
  pc : cpu.rip = routineAddress base (aeadRoutine mode)
  live : cpu.ms = none
  authority : Authority
  code : ∀ r ∈ aeadRoutines mode, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ aeadRoutines mode, CodeAuthority (routineInstructions r) (routineAddress base r) authority
  codeExtent : ∀ r ∈ aeadRoutines mode, (linkedRegion base r).Valid
  constants : cpu.readMem128 (aeadCipherLiteral base).base = Crypto.ChaCha20.X86_64.constantVector
  literalExtent : (aeadCipherLiteral base).Valid
  literalRead : ∀ p, (aeadCipherLiteral base).Contains p → Readable authority p
  literalReadonly : ∀ p, (aeadCipherLiteral base).Contains p → ¬authority.writable p
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  key : Key
  nonce : Nonce
  text : ByteList
  aad : ByteList
  capacity : Nat
  capacityHeader : 8 ≤ capacity
  capacityFits : capacity < 2 ^ 64
  textLayout : text.WellFormed
  aadLayout : aad.WellFormed
  textEncoding : EncodedByteList (byteView cpu.mem) (aeadText cpu text).base text
  aadEncoding : EncodedByteList (byteView cpu.mem) (aeadAad cpu aad).base aad
  keyEncoding : readBytes (byteView cpu.mem) (aeadKey cpu).base 32 = key
  nonceEncoding : readBytes (byteView cpu.mem) (aeadNonce cpu).base 12 = nonce
  capacityEncoding : cpu.mem.readSize .q (aeadOutput cpu capacity).base = BitVec.ofNat 64 capacity
  counter : mode.ciphertextSize text.bytes ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputs cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutput cpu capacity).Valid
  linkExtent : (macLinkRegion cpu).Valid
  stackInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadOutput cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutput cpu capacity)
  stackLink : (aeadStack cpu).Disjoint (macLinkRegion cpu)
  outputLink : (aeadOutput cpu capacity).Disjoint (macLinkRegion cpu)
  stackCode : ∀ r ∈ aeadRoutines mode, (aeadStack cpu).Disjoint (linkedRegion base r)
  outputCode : ∀ r ∈ aeadRoutines mode, (aeadOutput cpu capacity).Disjoint (linkedRegion base r)
  inputRead : ∀ r ∈ aeadReads cpu text aad, ∀ p, r.Contains p → Readable authority p
  capacityRead : ∀ p, (⟨(aeadOutput cpu capacity).base, 8⟩ : Region).Contains p → Readable authority p
  outputWrite : ∀ p, (aeadOutput cpu capacity).Contains p → Writable authority p
  ciphertextRead : mode = .seal → 40 + text.bytes.size ≤ capacity →
    ∀ i < text.bytes.size, Readable authority (cpu.regs.get .r8 + 24#64 + BitVec.ofNat 64 i)
  stackRead : ∀ p, (aeadStack cpu).Contains p → Readable authority p
  stackWrite : ∀ p, (aeadStack cpu).Contains p → Writable authority p
  scopeRights : ScopedAuthority (aeadScope base mode cpu text aad capacity) authority

theorem aead_workspace (s : Cpu) : aeadWorkspace s = (aeadStack s).base + 136#64 := by
  simp only [aeadWorkspace, aeadStack, callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem aead_saved (s : Cpu) : savedBase s = (aeadStack s).base + 304#64 := by
  simp only [aeadStack, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem AeadInvocation.stack_read {base mode} (call : AeadInvocation base mode) (i : Nat) (fit : i < 352) :
    Readable call.authority ((aeadStack call.cpu).base + BitVec.ofNat 64 i) :=
  call.stackRead _ (caller_region_contains_offset _ call.stackExtent i fit)

theorem AeadInvocation.stack_write {base mode} (call : AeadInvocation base mode) (i : Nat) (fit : i < 352) :
    Writable call.authority ((aeadStack call.cpu).base + BitVec.ofNat 64 i) :=
  call.stackWrite _ (caller_region_contains_offset _ call.stackExtent i fit)

def aeadArguments : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx, move .r14 .r8]

theorem aead_entry_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) 0 (callerEnter 168#64 7 ++ aeadArguments) = true := by
  cases mode <;> decide +kernel

set_option maxRecDepth 8192 in
theorem aead_arguments_effect (s : Cpu) (live : s.ms = none) :
    let out := execute aeadArguments s
    out.rip = s.rip + 15#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = ((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)).set
      .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8) := by
  simp only [aeadArguments, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, live, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd,
    true_and, and_true, not_false_eq_true, reduceCtorEq]

private theorem aead_entry_grants {base mode} (call : AeadInvocation base mode) :
    DataGrants call.authority (callerEnter 168#64 7 ++ aeadArguments) call.cpu := by
  rw [data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ call.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have dst : call.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (aeadStack call.cpu).base + BitVec.ofNat 64 (344 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [aeadStack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [dst]
    exact call.stack_write _ (by omega)
  · repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

structure AeadStart {base mode} (call : AeadInvocation base mode) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base (aeadRoutine mode) + 0x20#64
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  key : s.regs.get .rbx = (aeadKey call.cpu).base
  nonce : s.regs.get .rbp = (aeadNonce call.cpu).base
  text : s.regs.get .r12 = (aeadText call.cpu call.text).base
  aad : s.regs.get .r13 = (aeadAad call.cpu call.aad).base
  output : s.regs.get .r14 = (aeadOutput call.cpu call.capacity).base
  memory : s.mem = pushedMemory call.cpu 6

def EntryTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  FragmentTrace (callerEnter 168#64 7 ++ aeadArguments) (routineAddress base (aeadRoutine mode))
    (pushData saveSlots (call.cpu.regs.get .rsp)) events

private theorem aead_entry_data (s : Cpu) (live : s.ms = none) :
    dataEvents (callerEnter 168#64 7 ++ aeadArguments) s =
      some (pushData saveSlots (s.regs.get .rsp)) := by
  rw [dataEvents_append, callerEnter, dataEvents_append, push_observations _ _ live]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem aead_start {base mode} (call : AeadInvocation base mode) :
    ∃ out events, LinkedReplay (aeadRoutines mode) base call.authority call.cpu events out ∧
      events.length = 12 ∧ AeadStart call out ∧ EntryTrace call events := by
  let s := execute (callerEnter 168#64 7) call.cpu
  let out := execute aeadArguments s
  have entered : s = enteredCaller call.cpu 168#64 7 := caller_enter_execution _ _ _ call.live
  obtain ⟨l, pc, regs, mem⟩ := entered_caller_state call.cpu 168#64 7
  have live : s.ms = none := by rw [entered, l]; exact call.live
  obtain ⟨nextPC, nextLive, nextMem, nextRegs⟩ := aead_arguments_effect s live
  have awake : (execute (callerEnter 168#64 7 ++ aeadArguments) call.cpu).ms = none := by
    rw [execute_append]
    exact nextLive
  have r : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  obtain ⟨events, run⟩ := fragment_replay (aead_entry_checked mode)
    (by simpa only [BitVec.add_zero] using call.pc) (call.code _ r) (call.codeGrants _ r) (aead_entry_grants call) awake
  have trace : EntryTrace call events := FragmentTrace.of_replay run call.pc awake (aead_entry_data _ call.live)
  rw [execute_append] at run
  have original (k : GPR) (diff : .rsp ≠ k) : s.regs.get k = call.cpu.regs.get k := by
    rw [entered, regs]
    exact Regs.get_set_ne _ _ _ _ diff
  refine ⟨out, events, run.linked (r := aeadRoutine mode) r, run.event_count.trans (by decide), ⟨?_, nextLive,
    ?_, ?_, ?_, ?_, ?_, ?_, nextMem.trans (by rw [entered, mem])⟩, trace⟩
  · rw [show out.rip = s.rip + 15#64 from nextPC, entered, pc, call.pc, BitVec.add_assoc]
    rfl
  · change (execute aeadArguments s).regs.get .rsp = _
    rw [nextRegs]
    simp (config := {decide := true}) only [Regs.get_set_ne, reduceCtorEq, not_false_eq_true]
    rw [entered, regs, Regs.get_set_same]
    rfl
  all_goals
    change (execute aeadArguments s).regs.get _ = _
    rw [nextRegs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, reduceCtorEq, not_false_eq_true]
    exact original _ (by decide)

end Crypto.Poly1305.X86_64
