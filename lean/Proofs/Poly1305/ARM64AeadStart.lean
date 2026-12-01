import Proofs.Poly1305.AeadContract
import Proofs.Poly1305.ARM64AeadCode
import Proofs.Poly1305.ARM64AeadTraceFragments
import Proofs.Poly1305.ARM64AeadCalls
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions enteredState frameMem stack_mask writeWords_outside read64_eq_of_cells decodedEvents_append)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)

def aeadRoutine : AeadMode → LinkedRoutine
  | .seal => .seal
  | .openPacket => .openPacket

def aeadRoutines (mode : AeadMode) : List LinkedRoutine :=
  [aeadRoutine mode, .initialize, .absorb, .emit, .chaCha20, .chaCha20Xor]

def aeadStack (s : Arm64.State) : Region := ⟨s.sp - 448#64, 448⟩
def aeadWorkspace (s : Arm64.State) : Word := s.sp - 256#64
def aeadKey (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def aeadNonce (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 12⟩
def aeadTextRegion (s : Arm64.State) (text : ByteList) : Region := ⟨s.readReg64 .x2, text.size⟩
def aeadMetadataRegion (base : Word) : Region := ⟨base, 24⟩
def aeadBytesRegion (base : Word) (text : ByteList) : Region :=
  ⟨base + BitVec.ofNat 64 text.offset, text.bytes.size⟩
def aeadAadRegion (s : Arm64.State) (aad : ByteList) : Region := ⟨s.readReg64 .x3, aad.size⟩
def aeadOutputRegion (s : Arm64.State) (capacity : Nat) : Region := ⟨s.readReg64 .x4, capacity⟩
def aeadOutputCapacityRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x4, 8⟩

def aeadCodeRegion (base : Word) (routine : LinkedRoutine) : Region :=
  ⟨routine.address base, Crypto.Keccak256.byteLength routine.bytes⟩

def aeadInputRegions (s : Arm64.State) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadTextRegion s text, aeadAadRegion s aad]

def aeadReadRegions (s : Arm64.State) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadMetadataRegion (s.readReg64 .x2), aeadMetadataRegion (s.readReg64 .x3),
   aeadBytesRegion (s.readReg64 .x2) text, aeadBytesRegion (s.readReg64 .x3) aad]

def aeadScope (base : Word) (mode : AeadMode) (s : Arm64.State) (text aad : ByteList) (capacity : Nat) : BorrowScope where
  shared p := (∃ r ∈ aeadReadRegions s text aad, r.Contains p) ∨
    (∃ r ∈ aeadRoutines mode, (aeadCodeRegion base r).Contains p)
  exclusive p := (aeadStack s).Contains p ∨ (aeadOutputRegion s capacity).Contains p

structure AeadInvocation (base : Word) (mode : AeadMode) where
  cpu : Arm64.State
  pc : cpu.pc = (aeadRoutine mode).address base
  running : cpu.status = .Running
  code : ∀ r ∈ aeadRoutines mode, (r.program base).CodeLoaded cpu.mem
  codeExtent : ∀ r ∈ aeadRoutines mode, (aeadCodeRegion base r).Valid
  stackAlign : cpu.spAligned = true
  returnAlign : (cpu.readReg64 .lr).toNat % 4 = 0
  inputsAlign : ∀ i : Fin 5, (cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))).toNat % 8 = 0
  key : Key
  nonce : Nonce
  text : ByteList
  aad : ByteList
  capacity : Nat
  capacityHeader : 8 ≤ capacity
  capacityFits : capacity < 2 ^ 64
  textLayout : text.WellFormed
  aadLayout : aad.WellFormed
  textEncoding : EncodedByteList cpu.mem (aeadTextRegion cpu text).base text
  aadEncoding : EncodedByteList cpu.mem (aeadAadRegion cpu aad).base aad
  keyEncoding : readBytes cpu.mem (aeadKey cpu).base 32 = key
  nonceEncoding : readBytes cpu.mem (aeadNonce cpu).base 12 = nonce
  capacityEncoding : cpu.mem.read64 (aeadOutputRegion cpu capacity).base = BitVec.ofNat 64 capacity
  counter : mode.ciphertextSize text.bytes ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputRegions cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutputRegion cpu capacity).Valid
  stackInputs : ∀ r ∈ aeadInputRegions cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputRegions cpu text aad, (aeadOutputRegion cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutputRegion cpu capacity)
  stackCode : ∀ r ∈ aeadRoutines mode, (aeadStack cpu).Disjoint (aeadCodeRegion base r)
  outputCode : ∀ r ∈ aeadRoutines mode, (aeadOutputRegion cpu capacity).Disjoint (aeadCodeRegion base r)
  inputRead : ∀ r ∈ aeadReadRegions cpu text aad, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  capacityRead : ∀ p, (aeadOutputCapacityRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (aeadOutputRegion cpu capacity).Contains p → cpu.mem.canWrite p 1 = true
  ciphertextRead : mode = .seal → 40 + text.bytes.size ≤ capacity →
    ∀ i < text.bytes.size, cpu.mem.canRead (cpu.readReg64 .x4 + 24#64 + BitVec.ofNat 64 i) 1 = true
  stackRead : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (aeadScope base mode cpu text aad capacity) cpu.mem

def AeadInvocation.Environment {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :=
  BorrowEnvironment (aeadScope base mode call.cpu call.text call.aad call.capacity) (fun _ => True)

theorem aead_workspace (s : Arm64.State) : aeadWorkspace s = (aeadStack s).base + 192#64 := by
  simp only [aeadWorkspace, aeadStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem aead_saved_base (s : Arm64.State) : s.sp - 96#64 = (aeadStack s).base + 352#64 := by
  simp only [aeadStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem AeadInvocation.stack_canWrite {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    (i n : Nat) (inside : i + n ≤ 448) :
    call.cpu.mem.canWrite ((aeadStack call.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_write _ _ call.stackExtent call.stackWrite i n inside

theorem AeadInvocation.stack_canRead {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    (i n : Nat) (inside : i + n ≤ 448) :
    call.cpu.mem.canRead ((aeadStack call.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_read _ _ call.stackExtent call.stackRead i n inside

theorem aead_frame_untouched (s : Arm64.State) (p : Word) (outside : 448 ≤ (p - (aeadStack s).base).toNat) :
    (frameMem s 96#64).cells p = s.mem.cells p := by
  unfold frameMem
  rw [aead_saved_base]
  apply writeWords_outside
  rw [copy_offset_distance _ _ 352 (by omega)]
  omega

theorem aead_frame_aligned (s : Arm64.State) (sp : s.spAligned = true) (n : Nat)
    (multiple : n % 16 = 0) : (s.sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have bits := congrArg BitVec.toNat (beq_iff_eq.mp sp : s.sp &&& 15#64 = 0#64)
  rw [BitVec.toNat_and] at bits
  change s.sp.toNat &&& (2 ^ 4 - 1) = 0 at bits
  rw [Nat.and_two_pow_sub_one_eq_mod] at bits
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem aead_start_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) 0 (callerEnter 160 ++ aeadArguments) = true := by
  cases mode <;> decide +kernel

structure AeadStart (base : Word) (mode : AeadMode) (initial ready : Arm64.State) : Prop where
  pc : ready.pc = (aeadRoutine mode).address base + 52#64
  sp : ready.sp = aeadWorkspace initial
  running : ready.status = .Running
  key : ready.readReg64 .x19 = initial.readReg64 .x0
  nonce : ready.readReg64 .x20 = initial.readReg64 .x1
  text : ready.readReg64 .x21 = initial.readReg64 .x2
  aad : ready.readReg64 .x22 = initial.readReg64 .x3
  output : ready.readReg64 .x23 = initial.readReg64 .x4
  memory : ready.mem = frameMem initial 96#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem aead_start {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    ∃ out events, AeadReplay base call.cpu events out ∧ events.length = 13 ∧ AeadStart base mode call.cpu out ∧ events = aeadEntryEvents call.cpu.pc call.cpu.sp := by
  let s := call.cpu
  let entered := runDecoded (callerEnter 160) s
  let out := runDecoded aeadArguments entered
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    stack_mask _ (aead_frame_aligned s call.stackAlign 96 (by decide))
  have write (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [aead_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_canWrite (352 + 8 * i.val) 8 (by have := i.isLt; omega)
  have prologue : entered = reserveLocals (enteredState s 96#64) 160 := enter_caller _ _ call.stackAlign frameAligned write
  have savedSP : entered.sp = aeadWorkspace s := by
    rw [prologue]
    simp [reserveLocals, enteredState, aeadWorkspace, BitVec.sub_sub, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.setMem]
  have savedPC : entered.pc = (aeadRoutine mode).address base + 32#64 := by
    rw [prologue]
    simp [reserveLocals, enteredState, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, call.pc, s, BitVec.add_assoc]
  have state : entered.mem = frameMem s 96#64 := by rw [prologue]; rfl
  have awake : entered.status = .Running := by rw [prologue]; exact call.running
  have registers (r : Arm64.Reg) (h : r ≠ .sp) (h' : r ≠ .x29) :
      entered.readReg64 r = s.readReg64 r := by
    rw [prologue]
    cases r with
    | sp => contradiction
    | xzr => rfl
    | gpr i =>
      simp only [Arm64.Reg.x29, Arm64.Reg.gpr.injEq] at h'
      simp [reserveLocals, enteredState, Arm64.Reg.x29, reg_write_gpr, h',
        Arm64.State.setPC, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write]
      split <;> simp_all
  obtain ⟨key, nonce, text, aad, output, memory, sp, next, live⟩ := arguments_effect entered
  have count : (callerEnter 160 ++ aeadArguments).length = 13 := by decide
  obtain ⟨events, run⟩ := fragment_replay (aead_start_checked mode) (by simpa [s] using call.pc)
    (call.code (aeadRoutine mode) (by simp [aeadRoutines]))
    (by rw [run_append]; exact live.trans awake)
  have whole : runDecoded (callerEnter 160 ++ aeadArguments) s = out := run_append _ _ _
  have model := run.decoded_events
  rw [decodedEvents_append, aead_frame_events s call.stackAlign frameAligned write, aead_arguments_events] at model
  have actualPC : entered.pc = s.pc + 32#64 := savedPC.trans (congrArg (· + 32#64) call.pc.symm)
  rw [show (runDecoded (callerEnter 160) s).pc = _ from actualPC,
    show (runDecoded (callerEnter 160) s).sp = s.sp - 256#64 from savedSP] at model
  rw [whole] at run
  refine ⟨out, events, .poly (run.linked (checkStraightLine_permitted (aead_start_checked mode))),
    run.event_count.trans count, ⟨?_, sp.trans savedSP, live.trans awake,
      key.trans (registers _ (by decide) (by decide)), nonce.trans (registers _ (by decide) (by decide)),
      text.trans (registers _ (by decide) (by decide)), aad.trans (registers _ (by decide) (by decide)),
      output.trans (registers _ (by decide) (by decide)), memory.trans state⟩, model⟩
  rw [next, savedPC, BitVec.add_assoc]
  rfl

end Crypto.Poly1305.ARM64
