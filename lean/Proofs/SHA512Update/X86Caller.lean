import Proofs.SHA512Update.X86Short
import Proofs.HMACSHA256.X86Scheduling

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess skipRefill skipBlocks)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants fragmentDataGrants_fromObservations callerEnter_granted)
open Crypto.Poly1305.X86_64 (CodeAuthority enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView byteView_read64 DataByte)
open Crypto.X86_64.FieldReplay (loaded)

def contextRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 200⟩
def descriptorRegion (s : Cpu) (extent : Nat) : Region := ⟨s.regs.get .rsi, extent⟩
def frameRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 768#64, 768⟩
def saveRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, 2384⟩

def updateScope (base : Val) (s : Cpu) (extent : Nat) : BorrowScope where
  shared p := (descriptorRegion s extent).Contains p ∨ (linkRegion s).Contains p ∨ (codeRegion base).Contains p
  exclusive p := (contextRegion s).Contains p ∨ (frameRegion s).Contains p

structure CallerGrants (base : Val) (rights : Authority) (s : Cpu) (message : ByteList) (extent : Nat) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackABI : (s.regs.get .rsp + 8#64).toNat % 16 = 0
  stackSpace : 768 ≤ (s.regs.get .rsp).toNat
  contextAligned : (s.regs.get .rdi).toNat % 8 = 0
  descriptorAligned : (s.regs.get .rsi).toNat % 8 = 0
  frameValid : (frameRegion s).Valid
  contextValid : (contextRegion s).Valid
  descriptorValid : (descriptorRegion s extent).Valid
  linkValid : (linkRegion s).Valid
  extentFits : extent < 2^64
  codeValid : (codeRegion base).Valid
  messageFits : message.size ≤ extent
  layout : message.WellFormed
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rsi) message
  contextFrame : (contextRegion s).Disjoint (frameRegion s)
  contextDescriptor : (contextRegion s).Disjoint (descriptorRegion s extent)
  contextLink : (contextRegion s).Disjoint (linkRegion s)
  contextCode : (contextRegion s).Disjoint (codeRegion base)
  frameDescriptor : (frameRegion s).Disjoint (descriptorRegion s extent)
  frameLink : (frameRegion s).Disjoint (linkRegion s)
  frameCode : (frameRegion s).Disjoint (codeRegion base)
  canonicalRegion : ∀ p, (updateScope base s extent).protected p → canonical p = true
  contextRead : ∀ p, (contextRegion s).Contains p → rights.readable p
  contextWrite : ∀ p, (contextRegion s).Contains p → rights.writable p
  frameRead : ∀ p, (frameRegion s).Contains p → rights.readable p
  frameWrite : ∀ p, (frameRegion s).Contains p → rights.writable p
  descriptorRead : ∀ p, (descriptorRegion s extent).Contains p → rights.readable p
  linkRead : ∀ p, (linkRegion s).Contains p → rights.readable p
  imageRead : ∀ p, (codeRegion base).Contains p → rights.readable p
  updateExec : ∀ p, (regionSlice (codeRegion base) 0 305).Contains p → rights.executable p
  blocksExec : ∀ p, (regionSlice (codeRegion base) 608 1135).Contains p → rights.executable p
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  updateCode : loaded update base s
  blockCode : loaded blockImage (base + 608#64) s
  table : ∀ i : Fin 80, s.mem.readSize .q (base + 1744#64 + wordOffset i.val) = roundConstant i

structure CallerMemory (base : Val) (rights : Authority) (s : Cpu) (message : ByteList) (extent : Nat)
    extends CallerGrants base rights s message extent : Prop where
  execWithin : ∀ p, rights.executable p → (codeRegion base).Contains p
  scopeRights : ScopedAuthority (updateScope base s extent) rights

def scopedAuthority (base : Val) (s : Cpu) (extent : Nat) (rights : Authority) : Authority where
  readable p := rights.readable p ∧ (updateScope base s extent).protected p
  writable p := rights.writable p ∧ (updateScope base s extent).exclusive p
  executable p := rights.executable p ∧ (codeRegion base).Contains p

theorem CallerGrants.scoped {base rights s message extent} (entry : CallerGrants base rights s message extent) :
    CallerMemory base (scopedAuthority base s extent rights) s message extent where
  toCallerGrants :=
    { entry with
      contextRead := fun p h => ⟨entry.contextRead p h, .inr (.inl h)⟩
      contextWrite := fun p h => ⟨entry.contextWrite p h, .inl h⟩
      frameRead := fun p h => ⟨entry.frameRead p h, .inr (.inr h)⟩
      frameWrite := fun p h => ⟨entry.frameWrite p h, .inr h⟩
      descriptorRead := fun p h => ⟨entry.descriptorRead p h, .inl (.inl h)⟩
      linkRead := fun p h => ⟨entry.linkRead p h, .inl (.inr (.inl h))⟩
      imageRead := fun p h => ⟨entry.imageRead p h, .inl (.inr (.inr h))⟩
      updateExec := fun p h => ⟨entry.updateExec p h, regionSlice_inside _ _ _ entry.codeValid (by change 0 + 305 ≤ 2384; decide) p h⟩
      blocksExec := fun p h => ⟨entry.blocksExec p h, regionSlice_inside _ _ _ entry.codeValid (by change 608 + 1135 ≤ 2384; decide) p h⟩ }
  execWithin := fun _ h => h.2
  scopeRights := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inr (.inr h.2))⟩

theorem save_slice (s : Cpu) : saveRegion s = regionSlice (frameRegion s) 720 48 := by
  have address : s.regs.get .rsp - 48#64 = s.regs.get .rsp - 768#64 + 720#64 := by bv_omega
  exact congrArg (fun p => (⟨p, 48⟩ : Region)) address

theorem CallerMemory.image_authority {base rights s message extent}
    (caller : CallerMemory base rights s message extent) : CodeAuthority update base rights := by
  constructor
  · intro i h
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    rw [width] at h
    have inCode := caller_region_contains_offset (codeRegion base) caller.codeValid i (by change i < 2384; omega)
    have text := caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.codeValid
      (show 0 + 305 ≤ (codeRegion base).bytes by change 0 + 305 ≤ 2384; decide)) i h
    simp only [regionSlice, codeRegion, BitVec.add_zero] at text
    exact ⟨caller.canonicalRegion _ (.inl (.inr (.inr inCode))), caller.updateExec _ (by
      simpa only [regionSlice, codeRegion, BitVec.add_zero] using text)⟩
  · intro p executable writable
    have held := caller.execWithin p executable
    exact (caller.scopeRights.write p writable).elim (fun h => caller.contextCode p ⟨h, held⟩)
      (fun h => caller.frameCode p ⟨h, held⟩)

theorem CallerMemory.image_unwritable {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (p : Val)
    (held : (codeRegion base).Contains p) : ¬ rights.writable p := by
  intro writable
  exact (caller.scopeRights.write p writable).elim (fun h => caller.contextCode p ⟨h, held⟩)
    (fun h => caller.frameCode p ⟨h, held⟩)

theorem CallerMemory.offsetWord {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    updateOffsetWord s = BitVec.ofNat 64 message.offset := by
  rw [updateOffsetWord, byteView_read64]
  exact caller.encoded.offset

theorem CallerMemory.lengthWord {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    updateLengthWord s = BitVec.ofNat 64 message.bytes.size := by
  rw [updateLengthWord, byteView_read64]
  exact caller.encoded.count

theorem CallerMemory.payload_count {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    (updateLengthWord s).toNat = message.bytes.size := by
  have bound : message.bytes.size < 2^64 := by
    have := caller.layout.2.2.2
    have := caller.messageFits
    have := caller.extentFits
    omega
  rw [caller.lengthWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem pushOffset (p : Val) (i j : Nat) (high : i < 6) :
    p - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      p - 768#64 + BitVec.ofNat 64 (768 - 8 * (i + 1) + j) := by
  have sum : 8 * (i + 1) + (768 - 8 * (i + 1)) = 768 := by omega
  rw [BitVec.ofNat_add]
  have a := congrArg (BitVec.ofNat 64) sum
  rw [BitVec.ofNat_add] at a
  change _ = 768#64 at a
  rw [← a]
  bv_omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem CallerMemory.opening {base rights s message extent}
    (caller : CallerMemory base rights s message extent) : Opening base rights s := by
  let out := updateSaved s
  have reached : out = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 caller.live
  have shape := entered_caller_state s 8#64 4
  have alive : out.ms = none := by rw [reached, shape.1]; exact caller.live
  have pc : out.rip = base + 14#64 := by rw [reached, shape.2.1, caller.pc]; rfl
  have regs (r : GPR) (different : r ≠ .rsp) : out.regs.get r = s.regs.get r := by
    rw [reached, shape.2.2.1, Regs.get_set_ne _ _ _ _ different.symm]
  have pushed (i : Nat) (fit : i < 6) (p : Val)
      (hit : DataByte ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ rights.writable p := by
    obtain ⟨j, small, address⟩ := hit
    change j < 8 at small
    subst p
    rw [pushOffset _ _ _ fit]
    have h := caller_region_contains_offset _ caller.frameValid _
      (by change 768 - 8 * (i + 1) + j < 768; omega)
    exact ⟨caller.canonicalRegion _ (.inr (.inr h)), caller.frameWrite _ h⟩
  have save : RepairedUpdateAccess base rights s updateSaveCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 0 updateSaveCode = true by decide +kernel)
      (by simpa only [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] using caller.pc)
      caller.updateCode caller.image_authority (callerEnter_granted 8#64 4 caller.live pushed) alive
  have description (j : Nat) (fit : j < 16) :
      canonical (out.regs.get .rsi + 8#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (out.regs.get .rsi + 8#64 + BitVec.ofNat 64 j) := by
    rw [regs .rsi (by decide), BitVec.add_assoc, ← show (BitVec.ofNat 64 8 : Val) = 8#64 from rfl,
      ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ caller.descriptorValid (8 + j)
      (by change 8 + j < extent; have := caller.layout.1; have := caller.layout.2.2.1; have := caller.messageFits; omega)
    exact ⟨caller.canonicalRegion _ (.inl (.inl inside)), caller.descriptorRead _ inside⟩
  have count (j : Nat) (fit : j < 8) :
      canonical (out.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (out.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) ∧
        rights.writable (out.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) := by
    rw [regs .rdi (by decide), BitVec.add_assoc, ← show (BitVec.ofNat 64 64 : Val) = 64#64 from rfl,
      ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ caller.contextValid (64 + j)
      (by change 64 + j < 200; omega)
    exact ⟨caller.canonicalRegion _ (.inr (.inl inside)), caller.contextRead _ inside, caller.contextWrite _ inside⟩
  have accesses : observedDataGrants rights updateDescriptorCode out := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [updateDescriptorCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro e present a access p byte
      have listed : a ∈ (blockObservation updateDescriptorCode out).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨e, present, access⟩
      rw [updateDescriptor_dataEvents out alive] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      rcases byte with ⟨j, hj, addr⟩
      subst p
      rcases listed with rfl | rfl | rfl | rfl
      · exact description j (by change j < 8 at hj; omega)
      · have pos : out.regs.get .rsi + 16#64 + BitVec.ofNat 64 j =
            out.regs.get .rsi + 8#64 + BitVec.ofNat 64 (8 + j) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (out.regs.get .rsi) 8#64 8#64]
          rfl
        change canonical (out.regs.get .rsi + 16#64 + BitVec.ofNat 64 j) = true ∧ rights.readable _
        rw [pos]
        exact description (8 + j) (by change j < 8 at hj; omega)
      · exact ⟨(count j hj).1, (count j hj).2.1⟩
      · exact ⟨(count j hj).1, (count j hj).2.2⟩
  have placed : RepairedUpdateAccess base rights out updateDescriptorCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 14 updateDescriptorCode = true by decide +kernel)
      pc (fragment_keepsOtherText save caller.image_authority caller.updateCode) caller.image_authority accesses
      (updateDescriptor_effect out alive).live
  have sf : 720 + 48 ≤ (frameRegion s).bytes := by change 768 ≤ 768; decide
  have sv : (saveRegion s).Valid := save_slice s ▸ regionSlice_valid _ _ _ caller.frameValid sf
  have away (p : Val) (notFrame : ¬ (frameRegion s).Contains p) : 48 ≤ (p - savedBase s).toNat :=
    caller_outside_delta _ sv p (fun h => notFrame (regionSlice_inside _ _ _ caller.frameValid sf p (save_slice s ▸ h)))
  have inHeader (j : Nat) (fit : j < extent) : (descriptorRegion s extent).Contains
      (s.regs.get .rsi + BitVec.ofNat 64 j) := caller_region_contains_offset _ caller.descriptorValid _ fit
  refine ⟨caller.pc, caller.live, save, placed, ?_, ?_, ?_⟩
  · intro i
    apply away
    intro h
    apply caller.frameDescriptor _ ⟨h, ?_⟩
    rw [BitVec.add_assoc, ← show (BitVec.ofNat 64 8 : Val) = 8#64 from rfl, ← BitVec.ofNat_add]
    exact inHeader _ (by have := i.isLt; have := caller.layout.1; have := caller.layout.2.2.1; have := caller.messageFits; omega)
  · intro i
    apply away
    intro h
    apply caller.frameDescriptor _ ⟨h, ?_⟩
    rw [BitVec.add_assoc, ← show (BitVec.ofNat 64 16 : Val) = 16#64 from rfl, ← BitVec.ofNat_add]
    exact inHeader _ (by have := i.isLt; have := caller.layout.1; have := caller.layout.2.2.1; have := caller.messageFits; omega)
  · intro i
    apply away
    intro h
    apply caller.contextFrame _ ⟨?_, h⟩
    rw [BitVec.add_assoc, ← show (BitVec.ofNat 64 64 : Val) = 64#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.contextValid _
      (by change 64 + i.val < 200; have := i.isLt; omega)

theorem CallerMemory.canonicalCode {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (i : Nat) (fits : i < 2384) :
    canonical (base + BitVec.ofNat 64 i) = true :=
  caller.canonicalRegion _ (.inl (.inr (.inr (caller_region_contains_offset _ caller.codeValid i fits))))

theorem CallerMemory.skip_refill {base rights s message extent}
    (caller : CallerMemory base rights s message extent) :
    RepairedUpdateAccess base rights (described s) skipRefill ∧
    (afterSkip s).rip = base + (if updateCountWord s &&& 127#64 = 0#64 then 141#64 else 52#64) ∧
    (afterSkip s).ms = none ∧ (afterSkip s).regs = (described s).regs ∧
    (afterSkip s).mem = (described s).mem := by
  have opening := caller.opening
  have view := (described_replays opening).2
  have text := fragment_keepsOtherText opening.descriptor caller.image_authority
    (fragment_keepsOtherText opening.save caller.image_authority caller.updateCode)
  have target : canonical ((described s).rip + 94#64) = true := by
    rw [view.pc, BitVec.add_assoc]
    exact caller.canonicalCode 141 (by decide)
  have branch := refill_branch (described s) view.live target
  have grants : observedDataGrants rights skipRefill (described s) := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have frag := fragmentPlacement_fromText (show checkedFragment seedDecode update 47 skipRefill = true by decide +kernel)
    view.pc text caller.image_authority grants branch.2.1
  refine ⟨frag, ?_, branch.2.1, branch.2.2.1, branch.2.2.2⟩
  unfold afterSkip
  rw [branch.1, view.pc, view.count, BitVec.add_assoc]
  split <;> rfl

theorem CallerMemory.fresh_gate {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (empty : updateCountWord s &&& 127#64 = 0#64) :
    FreshGate base rights s := by
  have opening := caller.opening
  have branch := caller.skip_refill
  have pc : (afterSkip s).rip = base + 141#64 := by rw [branch.2.1, if_pos empty]
  have afterText := fragment_keepsOtherText branch.1 caller.image_authority
    (fragment_keepsOtherText opening.descriptor caller.image_authority
      (fragment_keepsOtherText opening.save caller.image_authority caller.updateCode))
  have target : canonical ((afterSkip s).rip + 37#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact caller.canonicalCode 178 (by decide)
  have step := block_gate_effect (afterSkip s) branch.2.2.1 target
  have grants : observedDataGrants rights skipBlocks (afterSkip s) := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have placed := fragmentPlacement_fromText
    (show checkedFragment seedDecode update 141 skipBlocks = true by decide +kernel) pc afterText
      caller.image_authority grants step.2.1
  exact ⟨opening, empty, branch.1, placed, caller.canonicalCode 141 (by decide),
    caller.canonicalCode 178 (by decide)⟩

end Crypto.SHA512Update.X86_64
