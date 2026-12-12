import Proofs.Ed25519Hash.RISCV64Matched

namespace Crypto.Ed25519.Hash.RISCV64

set_option maxRecDepth 8192

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Update.RISCV64 (codeRegion)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.SHA512SeedImage.RISCV64 (init)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read
  restricted_write restricted_exec restricted_read8 restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference (ByteList)

structure NativeCall (base : Addr) where
  cpu : CPU
  words : Nat
  prefixBytes : ByteArray
  message : ByteList
  extent : Nat
  pc : cpu.pc = base
  codeAligned : base.toNat % 8 = 0
  wrapper : WrapperText base cpu
  initText : CallerText init (initBase base) 82 cpu
  finalText : CallerText final (finalBase base) (byteLength final + 2) cpu
  updateText : UpdateText base cpu
  shaRAM : RAMWindow (shaBase base) 3032
  shaRead : ∀ p, (shaRegion base).Contains p → cpu.mem.canRead p 1 = true
  ivBytes : ∀ j : Fin 64, cpu.mem.read8 (ivBase base + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackRAM : RAMWindow (fullFrame cpu).base 1280
  stackRead : ∀ p, (fullFrame cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (fullFrame cpu).Contains p → cpu.mem.canWrite p 1 = true
  prefixRAM : RAMWindow (cpu.reg 10#5) (8 * words)
  prefixAligned : (cpu.reg 10#5).toNat % 8 = 0
  prefixRead : ∀ j < words, cpu.mem.canRead (cpu.reg 10#5 + BitVec.ofNat 64 (8 * j)) 8 = true
  prefixWidth : prefixBytes.size = 8 * words
  prefixValue : ∀ i : Fin prefixBytes.size,
    cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec
  width : words = 4 ∨ words = 8
  lengthRAM : RAMWindow (cpu.reg 11#5) 8
  lengthAligned : (cpu.reg 11#5).toNat % 8 = 0
  lengthRead : cpu.mem.canRead (cpu.reg 11#5) 8 = true
  lengthValue : cpu.mem.read64 (cpu.reg 11#5) = BitVec.ofNat 64 (8 * words)
  messageRAM : RAMWindow (cpu.reg 12#5) extent
  messageAligned : (cpu.reg 12#5).toNat % 8 = 0
  messageLayout : message.WellFormed
  messageFits : message.size ≤ extent
  messageValue : EncodedByteList cpu.mem (cpu.reg 12#5) message
  messageRead : ∀ p, (messageRegion cpu extent).Contains p → cpu.mem.canRead p 1 = true
  outputRAM : RAMWindow (cpu.reg 13#5) 64
  outputWrite : ∀ p, (digestRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputFrame : (digestRegion cpu).Disjoint (fullFrame cpu)
  framePrefix : (fullFrame cpu).Disjoint (prefixRegion cpu words)
  frameLength : (fullFrame cpu).Disjoint (lengthRegion cpu)
  frameMessage : (fullFrame cpu).Disjoint (messageRegion cpu extent)
  frameWrapper : (fullFrame cpu).Disjoint (wrapperRegion base)
  frameSHA : (fullFrame cpu).Disjoint (shaRegion base)
  outputPrefix : (digestRegion cpu).Disjoint (prefixRegion cpu words)
  outputLength : (digestRegion cpu).Disjoint (lengthRegion cpu)
  outputMessage : (digestRegion cpu).Disjoint (messageRegion cpu extent)
  outputWrapper : (digestRegion cpu).Disjoint (wrapperRegion base)
  outputSHA : (digestRegion cpu).Disjoint (shaRegion base)
  totalFits : prefixBytes.size + message.bytes.size < 2^64
  returnEven : (cpu.reg 1#5).toNat % 2 = 0

def NativeCall.scope {base : Addr} (c : NativeCall base) : BorrowScope where
  shared p := (prefixRegion c.cpu c.words).Contains p ∨ (lengthRegion c.cpu).Contains p ∨
    (messageRegion c.cpu c.extent).Contains p ∨ (wrapperRegion base).Contains p ∨ (shaRegion base).Contains p
  exclusive p := (fullFrame c.cpu).Contains p ∨ (digestRegion c.cpu).Contains p

theorem NativeCall.separated {base : Addr} (c : NativeCall base) (p : Addr) (shared : c.scope.shared p) :
    ¬c.scope.exclusive p := by
  rintro (frame | output)
  · rcases shared with pr | len | msg | wrap | sha
    · exact c.framePrefix p ⟨frame, pr⟩
    · exact c.frameLength p ⟨frame, len⟩
    · exact c.frameMessage p ⟨frame, msg⟩
    · exact c.frameWrapper p ⟨frame, wrap⟩
    · exact c.frameSHA p ⟨frame, sha⟩
  · rcases shared with pr | len | msg | wrap | sha
    · exact c.outputPrefix p ⟨output, pr⟩
    · exact c.outputLength p ⟨output, len⟩
    · exact c.outputMessage p ⟨output, msg⟩
    · exact c.outputWrapper p ⟨output, wrap⟩
    · exact c.outputSHA p ⟨output, sha⟩

noncomputable def NativeCall.bounded {base : Addr} (c : NativeCall base) : CPU := view c.scope c.cpu

private theorem fixed {base : Addr} (c : NativeCall base) (p : Addr) (held : c.scope.shared p) :
    ((c.bounded.mem.perm p).w && !(c.bounded.mem.perm p).x) = false := by
  cases g : ((c.bounded.mem.perm p).w && !(c.bounded.mem.perm p).x)
  · rfl
  · exact (c.separated p held ((restricted_scope c.scope c.cpu.mem).write p g)).elim

private theorem rootRead {base : Addr} (c : NativeCall base) (p : Addr) (held : c.scope.protected p) :
    c.bounded.mem.canRead p 1 = c.cpu.mem.canRead p 1 :=
  restricted_read (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held)

private theorem rootWrite {base : Addr} (c : NativeCall base) (p : Addr) (held : c.scope.exclusive p) :
    c.bounded.mem.canWrite p 1 = c.cpu.mem.canWrite p 1 :=
  restricted_write (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held)

private theorem shaAt {base : Addr} (c : NativeCall base) {off j : Nat} (fit : off + j < 3032) :
    (shaRegion base).Contains (shaBase base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (shaRegion base) c.shaRAM.noWrap (off + j) fit

private theorem shaText {base : Addr} (c : NativeCall base) {image : List (Array UInt8)} {off n : Nat}
    (text : CallerText image (shaBase base + BitVec.ofNat 64 off) n c.cpu) (fit : off + n ≤ 3032) :
    CallerText image (shaBase base + BitVec.ofNat 64 off) n c.bounded := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro i hi
    exact congrArg UInt8.ofBitVec (restricted_read8 c.scope c.cpu.mem _)
      |>.trans (text.loaded i hi)
  · exact (restricted_exec (scope := c.scope) (fun j hj =>
      .inl (.inr (.inr (.inr (.inr (shaAt c (by omega : off + j < 3032)))))))).trans text.exec

private theorem updateInSHA {base : Addr} (c : NativeCall base) :
    ∀ p, (codeRegion (updateBase base)).Contains p → (shaRegion base).Contains p :=
  regionSlice_inside (shaRegion base) 176 2792 c.shaRAM.noWrap (by change 176 + 2792 ≤ 3032; decide)

private theorem rootOpening {base : Addr} (c : NativeCall base) : OpeningMemory c.bounded c.words := by
  let frame := fullFrame c.cpu
  let pr := prefixRegion c.cpu c.words
  let len := lengthRegion c.cpu
  have frameRAM : RAMWindow (frameBase c.bounded) 416 := by
    change RAMWindow (frameBase c.cpu) 416
    rw [frameBase_eq]
    exact c.stackRAM.offset (k := 864) (by decide) (by decide)
  have frameWrite : c.bounded.mem.canWrite (frameBase c.bounded) 416 = true := by
    change c.bounded.mem.canWrite (frameBase c.cpu) 416 = true
    rw [frameBase_eq]
    exact caller_region_write c.bounded.mem frame c.stackRAM.noWrap
      (fun p h => (rootWrite c p (.inl h)).trans (c.stackWrite p h)) 864 416 (by change 864 + 416 ≤ 1280; decide)
  refine ⟨⟨c.stackAligned, frameRAM, frameWrite⟩, c.width,
    (restricted_read64 c.scope c.cpu.mem _).trans c.lengthValue, c.lengthAligned, ?_, c.lengthRAM,
    ?_, c.prefixAligned, ?_, c.prefixRAM, ?_⟩
  · refine (restricted_read (scope := c.scope) (fun j hj => .inl (.inr (.inl ?_)))).trans c.lengthRead
    exact caller_region_contains_offset len c.lengthRAM.noWrap j hj
  · intro j hj
    exact fixed c _ (.inr (.inl (caller_region_contains_offset len c.lengthRAM.noWrap j hj)))
  · intro i hi
    refine (restricted_read (scope := c.scope) (fun j hj => .inl (.inl ?_))).trans (c.prefixRead i hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset pr c.prefixRAM.noWrap _ (by change 8 * i + j < 8 * c.words; omega)
  · intro p h
    apply c.framePrefix p
    refine ⟨?_, h.2⟩
    apply regionSlice_inside frame 1096 (8 * c.words) c.stackRAM.noWrap
      (by change 1096 + 8 * c.words ≤ 1280; rcases c.width with hw | hw <;> rw [hw] <;> decide) p
    have whereCopied : copiedRegion c.bounded c.words = regionSlice frame 1096 (8 * c.words) := by
      change copiedRegion c.cpu c.words = _
      rw [copiedRegion, frameBase_eq, regionSlice, BitVec.add_assoc]
      rfl
    exact whereCopied ▸ h.1

private theorem rootInit {base : Addr} (c : NativeCall base) : InitLink base c.bounded := by
  have iv : RAMWindow (ivBase base) 64 := c.shaRAM.offset (k := 2968) (by decide) (by decide)
  refine ⟨c.codeAligned, shaText (off := 96) c c.initText (by decide), iv, ?_,
    fun j => (restricted_read8 c.scope c.cpu.mem _).trans (c.ivBytes j), ?_, ?_⟩
  · intro i hi
    have inside := shaAt c (off := 2968) (j := i) (by omega)
    exact (rootRead c _ (.inl (.inr (.inr (.inr (.inr inside)))))).trans (c.shaRead _ inside)
  · intro i hi
    exact fixed c _ (.inr (.inr (.inr (.inr (shaAt c (off := 2968) (j := i) (by omega))))))
  · intro p hit
    apply c.frameSHA p
    refine ⟨?_, regionSlice_inside (shaRegion base) 2968 64 c.shaRAM.noWrap (by change 2968 + 64 ≤ 3032; decide) p hit.2⟩
    apply regionSlice_inside (fullFrame c.cpu) 864 72 c.stackRAM.noWrap (by change 864 + 72 ≤ 1280; decide) p
    have frame : (Region.mk (frameBase c.cpu) 72).Contains p := hit.1
    rw [frameBase_eq] at frame
    exact frame

private theorem rootUpdate {base : Addr} (c : NativeCall base) : UpdateLink base c.bounded := by
  have code := shaText (off := 176) c c.updateText.code (by decide +kernel)
  have block := c.updateText.blocks
  have position : updateBase base + 608#64 = shaBase base + BitVec.ofNat 64 784 := by
    rw [updateBase, BitVec.add_assoc]
    rfl
  rw [position] at block
  have kept := shaText (off := 784) c block (by decide)
  rw [← position] at kept
  have suffix := c.updateText.suffix
  have suffixRead : c.bounded.mem.read16 (updateBase base + BitVec.ofNat 64 (byteLength
      Crypto.SHA512CallerRebindImage.RISCV64.update)) =
        Crypto.SHA512CallerRebindImage.RISCV64.updateFetchSuffix := by
    change (restrictMem c.scope c.cpu.mem).read16 _ = _
    simpa only [Arm64.Memory.read16, restricted_read8] using suffix
  refine ⟨c.stackAligned, c.stackRAM, fun p h => (rootRead c p (.inr (.inl h))).trans (c.stackRead p h),
    fun p h => (rootWrite c p (.inl h)).trans (c.stackWrite p h), ?_,
    fun p h => fixed c p (.inr (.inr (.inr (.inr (updateInSHA c p h))))),
    fun p h => (rootRead c p (.inl (.inr (.inr (.inr (.inr (updateInSHA c p h))))))).trans
      (c.shaRead p (updateInSHA c p h)), ?_⟩
  · intro p h
    exact c.frameSHA p ⟨h.1, updateInSHA c p h.2⟩
  · exact ⟨c.updateText.aligned, c.updateText.ram, code, suffixRead, kept,
      fun i => (restricted_read64 c.scope c.cpu.mem _).trans (c.updateText.table i)⟩

private theorem rootWrapper {base : Addr} (c : NativeCall base) : WrapperText base c.bounded := by
  refine ⟨⟨c.wrapper.placement.window, ?_, c.wrapper.placement.packed⟩, ?_, c.wrapper.even⟩
  · refine (restricted_exec (scope := c.scope) (fun i hi => .inl (.inr (.inr (.inr (.inl ?_)))))).trans
      c.wrapper.placement.executable
    exact caller_region_contains_offset (wrapperRegion base) c.wrapper.placement.window.noWrap i hi
  · intro i hi
    exact (congrArg UInt8.ofBitVec (restricted_read8 c.scope c.cpu.mem _)).trans (c.wrapper.loaded i hi)

noncomputable def NativeCall.closeCall {base : Addr} (c : NativeCall base) : ClosingCall base := by
  have descriptor : EncodedByteList c.bounded.mem (c.cpu.reg 12#5) c.message :=
    ⟨(restricted_read64 c.scope c.cpu.mem _).trans c.messageValue.size,
      (restricted_read64 c.scope c.cpu.mem _).trans c.messageValue.offset,
      (restricted_read64 c.scope c.cpu.mem _).trans c.messageValue.count,
      fun i => (restricted_read8 c.scope c.cpu.mem _).trans (c.messageValue.bytes i)⟩
  refine ⟨⟨c.bounded, c.words, c.prefixBytes, c.message, c.extent, c.pc, rootWrapper c,
    rootOpening c, rootInit c, rootUpdate c, c.shaRAM, c.prefixWidth,
    fun i => (restricted_read8 c.scope c.cpu.mem _).trans (c.prefixValue i),
    fun i => fixed c _ (.inl (caller_region_contains_offset (prefixRegion c.cpu c.words)
      c.prefixRAM.noWrap i.val (by change i.val < 8 * c.words; rw [← c.prefixWidth]; exact i.isLt))),
    c.messageRAM, c.messageAligned, c.messageLayout, c.messageFits, descriptor,
    fun p h => (rootRead c p (.inl (.inr (.inr (.inl h))))).trans (c.messageRead p h),
    fun p h => fixed c p (.inr (.inr (.inl h))), c.frameMessage, c.totalFits⟩,
    shaText (off := 464) c c.finalText (by decide +kernel), c.outputRAM,
    fun p h => (rootWrite c p (.inr h)).trans (c.outputWrite p h),
    c.outputFrame, c.outputSHA, c.returnEven⟩

theorem NativeCall.rights {base : Addr} (c : NativeCall base) :
    ScopedPermissions c.closeCall.scope c.closeCall.cpu.mem := restricted_scope _ _

end Crypto.Ed25519.Hash.RISCV64
