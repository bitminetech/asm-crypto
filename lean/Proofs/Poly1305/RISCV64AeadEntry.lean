import Proofs.Poly1305.RISCV64AeadTraceFragment
import Proofs.Poly1305.RISCV64MacStart
import Proofs.Poly1305.RISCV64AeadGates
import Proofs.Poly1305.AeadContract

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width reg_put reg_advance)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Reference (ByteList)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)

def aeadRoutine : AeadMode → CallRoutine
  | .seal => .seal
  | .openPacket => .openPacket

def aeadRoutines (mode : AeadMode) : List CallRoutine :=
  [aeadRoutine mode, .initialize, .absorb, .emit, .chaCha20, .chaCha20Xor]

def aeadStack (s : CPU) : Region := ⟨s.reg 2#5 - 544#64, 544⟩
def aeadWorkspace (s : CPU) : Word := reservedStack s 160
def aeadKey (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def aeadNonce (s : CPU) : Region := ⟨s.reg 11#5, 12⟩
def aeadText (s : CPU) (text : ByteList) : Region := ⟨s.reg 12#5, text.size⟩
def aeadAad (s : CPU) (aad : ByteList) : Region := ⟨s.reg 13#5, aad.size⟩
def aeadOutput (s : CPU) (capacity : Nat) : Region := ⟨s.reg 14#5, capacity⟩
def aeadHeader (p : Word) : Region := ⟨p, 24⟩
def aeadPayload (p : Word) (value : ByteList) : Region :=
  ⟨p + BitVec.ofNat 64 value.offset, value.bytes.size⟩

def aeadInputs (s : CPU) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadText s text, aeadAad s aad]

def aeadReads (s : CPU) (text aad : ByteList) : List Region :=
  [aeadKey s, aeadNonce s, aeadHeader (s.reg 12#5), aeadHeader (s.reg 13#5),
   aeadPayload (s.reg 12#5) text, aeadPayload (s.reg 13#5) aad]

def aeadScope (base : Word) (mode : AeadMode) (s : CPU) (text aad : ByteList) (capacity : Nat) : BorrowScope where
  shared p := (∃ r ∈ aeadReads s text aad, r.Contains p) ∨
    ∃ r ∈ aeadRoutines mode, (linkedRegion base r).Contains p
  exclusive p := (aeadStack s).Contains p ∨ (aeadOutput s capacity).Contains p

structure AeadInvocation (base : Word) (mode : AeadMode) where
  cpu : CPU
  pc : cpu.pc = routineAddress base (aeadRoutine mode)
  code : ∀ r ∈ aeadRoutines mode, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ aeadRoutines mode, CodeGrants (routineInstructions r) (routineAddress base r) cpu
  codeExtent : ∀ r ∈ aeadRoutines mode, (linkedRegion base r).Valid
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  keyAlign : (cpu.reg 10#5).toNat % 4 = 0
  nonceAlign : (cpu.reg 11#5).toNat % 4 = 0
  textAlign : (cpu.reg 12#5).toNat % 8 = 0
  aadAlign : (cpu.reg 13#5).toNat % 8 = 0
  outputAlign : (cpu.reg 14#5).toNat % 8 = 0
  key : Key
  nonce : Nonce
  text : ByteList
  aad : ByteList
  capacity : Nat
  capacityHeader : 8 ≤ capacity
  capacityFits : capacity < 2 ^ 64
  textLayout : text.WellFormed
  aadLayout : aad.WellFormed
  textEncoding : EncodedByteList cpu.mem (aeadText cpu text).base text
  aadEncoding : EncodedByteList cpu.mem (aeadAad cpu aad).base aad
  keyEncoding : readBytes cpu.mem (aeadKey cpu).base 32 = key
  nonceEncoding : readBytes cpu.mem (aeadNonce cpu).base 12 = nonce
  capacityEncoding : cpu.mem.read64 (aeadOutput cpu capacity).base = BitVec.ofNat 64 capacity
  counter : mode.ciphertextSize text.bytes ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputs cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutput cpu capacity).Valid
  stackInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadOutput cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutput cpu capacity)
  stackCode : ∀ r ∈ aeadRoutines mode, (aeadStack cpu).Disjoint (linkedRegion base r)
  outputCode : ∀ r ∈ aeadRoutines mode, (aeadOutput cpu capacity).Disjoint (linkedRegion base r)
  inputRead : ∀ r ∈ aeadReads cpu text aad, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  capacityRead : ∀ p, (⟨(aeadOutput cpu capacity).base, 8⟩ : Region).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (aeadOutput cpu capacity).Contains p → cpu.mem.canWrite p 1 = true
  ciphertextRead : mode = .seal → 40 + text.bytes.size ≤ capacity →
    ∀ i < text.bytes.size, cpu.mem.canRead (cpu.reg 14#5 + 24#64 + BitVec.ofNat 64 i) 1 = true
  stackRead : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (aeadScope base mode cpu text aad capacity) cpu.mem

theorem aead_workspace (s : CPU) : aeadWorkspace s = (aeadStack s).base + 272#64 := by
  simp only [aeadWorkspace, aeadStack, reservedStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem aead_saved (s : CPU) : savedBase s = (aeadStack s).base + 432#64 := by
  simp only [aeadStack, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem AeadInvocation.stack_canRead {base mode} (call : AeadInvocation base mode) (i n : Nat) (fit : i + n ≤ 544) :
    call.cpu.mem.canRead ((aeadStack call.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_read _ _ call.stackExtent call.stackRead i n fit

theorem AeadInvocation.stack_canWrite {base mode} (call : AeadInvocation base mode) (i n : Nat) (fit : i + n ≤ 544) :
    call.cpu.mem.canWrite ((aeadStack call.cpu).base + BitVec.ofNat 64 i) n = true :=
  caller_region_write _ _ call.stackExtent call.stackWrite i n fit

def aeadArguments : List Op :=
  [scalar (.add 9#5 0#5 10#5) 2, scalar (.add 18#5 0#5 11#5) 2,
   scalar (.add 19#5 0#5 12#5) 2, scalar (.add 20#5 0#5 13#5) 2, scalar (.add 21#5 0#5 14#5) 2]

set_option maxRecDepth 8192 in
theorem aead_arguments_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) 28 aeadArguments = true := by
  cases mode <;> decide +kernel

theorem aead_frame_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) 0 (callerEnter 160) = true := by
  cases mode
  · exact caller_frames_checked.2.2.1
  · exact caller_frames_checked.2.2.2.2.1

theorem aead_arguments_effect (s : CPU) :
    let out := execute aeadArguments s
    out.pc = s.pc + 10#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 9#5 = s.reg 10#5 ∧ out.reg 18#5 = s.reg 11#5 ∧ out.reg 19#5 = s.reg 12#5 ∧
    out.reg 20#5 = s.reg 13#5 ∧ out.reg 21#5 = s.reg 14#5 := by
  simp (config := {decide := true}) [aeadArguments, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  exact Crypto.RISCV64.reg_zero s

structure AeadStart {base mode} (call : AeadInvocation base mode) (s : CPU) : Prop where
  pc : s.pc = routineAddress base (aeadRoutine mode) + 38#64
  stack : s.reg 2#5 = aeadWorkspace call.cpu
  key : s.reg 9#5 = (aeadKey call.cpu).base
  nonce : s.reg 18#5 = (aeadNonce call.cpu).base
  text : s.reg 19#5 = (aeadText call.cpu call.text).base
  aad : s.reg 20#5 = (aeadAad call.cpu call.aad).base
  output : s.reg 21#5 = (aeadOutput call.cpu call.capacity).base
  memory : s.mem = writeWords call.cpu.mem (savedBase call.cpu) (fun i => call.cpu.reg (frameSlot i).register) 13

theorem aead_workspace_aligned {base mode} (call : AeadInvocation base mode) :
    (aeadWorkspace call.cpu).toNat % 8 = 0 := by
  have aligned := call.stackAlign
  simp only [aeadWorkspace, reservedStack, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change (2 ^ 64 - 272 + (call.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem aead_start {base mode} (call : AeadInvocation base mode) :
    ∃ out events, LinkedReplay (aeadRoutines mode) base call.cpu events out ∧
      events.length = 19 ∧ AeadStart call out ∧
      FragmentTrace (callerEnter 160 ++ aeadArguments) (routineAddress base (aeadRoutine mode))
        [(2#5, call.cpu.reg 2#5)] events := by
  let s := call.cpu
  let entered := execute (callerEnter 160) s
  have geo : ∀ slot ∈ frameSlots, slot.index < 13 := by
    have checked : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
    intro slot hit
    exact of_decide_eq_true (List.all_eq_true.mp checked slot hit)
  have grants : DataGrants (callerEnter 160) s := by
    apply data_grants_of_events
    rw [caller_enter_data]
    intro a member
    obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
    have offset : (savedOffset 160 slot).toNat % 8 = 0 := by
      simp only [savedOffset, BitVec.toNat_ofNat]
      omega
    have aligned := aligned_add (aeadWorkspace s) (savedOffset 160 slot) (aead_workspace_aligned call) offset
    have allowed : s.mem.canWrite (aeadWorkspace s + savedOffset 160 slot) 8 = true := by
      rw [aead_workspace, savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_canWrite (272 + (160 + 8 * slot.index)) 8 (by have := geo slot inside; omega)
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    exact ⟨aligned, allowed⟩
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have image := call.code _ active
  have code := call.codeGrants _ active
  obtain ⟨front, prologue⟩ := fragment_replay (aead_frame_checked mode)
    (by simpa only [BitVec.add_zero] using call.pc) image code grants
  have prior := prologue.linked (r := aeadRoutine mode) active
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 160
  have register (r : Reg) : entered.reg r = (s.put 2#5 (aeadWorkspace s)).reg r := by
    simp only [Crypto.RISCV64.CPU.reg, entered, regs, aeadWorkspace]
  have sp : entered.reg 2#5 = aeadWorkspace s := by rw [register, reg_put]; rfl
  have keep (r : Reg) (diff : r ≠ 2#5) (nz : r ≠ 0#5) : entered.reg r = s.reg r := by
    rw [register, reg_put, if_neg diff]
    split
    · rename_i zero
      exact (nz zero).elim
    · rfl
  have next : entered.pc = routineAddress base (aeadRoutine mode) + 28#64 := pc.trans (congrArg (· + 28#64) call.pc)
  have data : DataGrants aeadArguments entered := by
    repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨back, run, args⟩ := prior.fragment active (aead_arguments_checked mode) next image code data
  obtain ⟨moved, memory, stack, key, nonce, text, aad, output⟩ := aead_arguments_effect entered
  refine ⟨_, _, run, ?_, ⟨?_, stack.trans sp, key.trans (keep _ (by decide) (by decide)),
    nonce.trans (keep _ (by decide) (by decide)), text.trans (keep _ (by decide) (by decide)),
    aad.trans (keep _ (by decide) (by decide)), output.trans (keep _ (by decide) (by decide)), memory.trans mem⟩, ?_⟩
  · rw [List.length_append, prologue.event_count, args.event_count]
    decide +kernel
  · rw [moved, next, BitVec.add_assoc]
    rfl
  · refine ⟨s, ?_, call.pc, ?_⟩
    · rw [prologue.observations_eq, args.observations_eq, observations_append]
    · intro pair member
      obtain rfl := List.mem_singleton.mp member
      rfl

end Crypto.Poly1305.RISCV64
