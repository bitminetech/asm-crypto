import Proofs.HKDFSHA256.ARM64ExpandCalls

namespace Crypto.HKDFSHA256.ARM64

set_option maxRecDepth 8192

open Crypto.Reference Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid frame_base_end stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (Addr FinishResources KeyResources finishInput finishKey finishMac finishWorkspace
  keyInput keyOutput keyWorkspace savedRegister shaAddress routineAddress programAt key finish linkedCode LinkedExecution)

def expandBuffers (s : Arm64.State) (prkExtent infoExtent scratchCapacity outputCapacity : Nat) : ExpandBuffers :=
  ⟨⟨s.readReg64 .x0, prkExtent⟩, ⟨s.readReg64 .x1, infoExtent⟩, s.readReg64 .x2,
    ⟨s.readReg64 .x3, scratchCapacity⟩, ⟨s.readReg64 .x4, outputCapacity⟩, stackRegion s.sp 832⟩

def expandImage (base : Addr) : Region := ⟨routineAddress base expand, expand.image.size⟩

def expandCode (base p : Addr) : Prop := linkedCode base p ∨ (expandImage base).Contains p

def localStack (s : Arm64.State) : Addr := s.sp - 192#64

def savedFrame (s : Arm64.State) : Region := ⟨localStack s, 96⟩

structure ExpandCall (base : Addr) (s : Arm64.State) (b : ExpandBuffers) (prk info : ByteList) (length : Nat) : Prop where
  buffers : b = expandBuffers s b.prk.bytes b.info.bytes b.scratch.bytes b.output.bytes
  data : ExpandData b s.mem prk info length
  valid : b.Valid (expandCode base)
  stackAvailable : 832 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  prkAligned : b.prk.base.toNat % 8 = 0
  infoAligned : b.info.base.toNat % 8 = 0
  lengthAligned : b.length.toNat % 8 = 0
  scratchAligned : b.scratch.base.toNat % 8 = 0
  outputAligned : b.output.base.toNat % 8 = 0
  pc : s.pc = routineAddress base expand
  live : s.status = .Running
  executable : (expandProgram base).CodeLoaded s.mem
  keyCode : (programAt key (routineAddress base key)).CodeLoaded s.mem
  finishCode : (programAt finish (routineAddress base finish)).CodeLoaded s.mem
  shaCode : (program (shaAddress base)).CodeLoaded s.mem
  shaValid : (callerImage (shaAddress base)).Valid
  prkRead : ∀ p, b.prk.Contains p → s.mem.canRead p 1 = true
  infoRead : ∀ p, b.info.Contains p → s.mem.canRead p 1 = true
  lengthRead : ∀ p, b.lengthRegion.Contains p → s.mem.canRead p 1 = true
  scratchRead : ∀ p, b.scratch.Contains p → s.mem.canRead p 1 = true
  scratchWrite : ∀ p, b.scratch.Contains p → s.mem.canWrite p 1 = true
  outputHeaderRead : s.mem.canRead b.output.base 8 = true
  outputWrite : ∀ p, b.output.Contains p → s.mem.canWrite p 1 = true
  stackRead : ∀ p, b.stack.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, b.stack.Contains p → s.mem.canWrite p 1 = true

def expandScratchWritten (b : ExpandBuffers) (info : ByteList) : Region :=
  regionSlice b.scratch 8 (121 + info.bytes.size)

def expandOutputWritten (b : ExpandBuffers) (length : Nat) : Region :=
  regionSlice b.output 8 (16 + length)

/-- The full reference result includes the output encoding, the capacity
guard's memory guarantees and the native calling convention. -/
structure ExpandResult (b : ExpandBuffers) (s out : Arm64.State) (prk info : ByteList) (length : Nat)
    (protectedCells : Addr → Prop) : Prop where
  status : out.readReg64 .x0 = BitVec.ofNat 64 (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status
  sp : out.sp = s.sp
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  failure : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status ≠ 0 →
    ∀ p, protectedCells p → ¬ (savedFrame s).Contains p → out.mem.cells p = s.mem.cells p
  success : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
    EncodedByteList out.mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩
  frame : ∀ p, protectedCells p → ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → out.mem.cells p = s.mem.cells p
  scratchSize : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
    out.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  scratchInfo : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
    ∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
      info.bytes[i.val]!.toBitVec
  scratchInner : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
    ∀ prev, hkdfBlockCount length = prev + 1 →
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  zeroFrame : length = 0 → (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0 →
    ∀ p, protectedCells p → ¬ b.stack.Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 8 8).Contains p →
      ¬ (Crypto.HMACSHA256.regionSlice b.scratch 128 info.bytes.size).Contains p →
      ¬ (expandOutputWritten b length).Contains p → out.mem.cells p = s.mem.cells p


theorem ExpandCall.stack_eq {base s b prk info length} (c : ExpandCall base s b prk info length) :
    b.stack = stackRegion s.sp 832 := congrArg ExpandBuffers.stack c.buffers

theorem ExpandCall.stack_bytes {base s b prk info length} (c : ExpandCall base s b prk info length) :
    b.stack.bytes = 832 := congrArg Region.bytes c.stack_eq

theorem ExpandCall.local_alignment {base s b prk info length} (c : ExpandCall base s b prk info length) :
    (localStack s).toNat % 16 = 0 :=
  stackRegion_aligned _ _ c.stackAligned (by decide) (Nat.le_trans (by decide : 192 ≤ 832) c.stackAvailable)

theorem ExpandCall.local_address {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off : Nat) : b.stack.base + BitVec.ofNat 64 (640 + off) = localStack s + BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  apply congrArg (· + BitVec.ofNat 64 off)
  rw [c.stack_eq]
  change (regionSlice (stackRegion s.sp 832) 640 0).base = _
  rw [stackRegion_slice s.sp 832 640 0 (by decide)]
  rfl

theorem ExpandCall.local_read {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off n : Nat) (fits : off + n ≤ 192) : s.mem.canRead (localStack s + BitVec.ofNat 64 off) n = true := by
  rw [← c.local_address]
  exact caller_region_read _ b.stack c.valid.stack c.stackRead _ _ (by rw [c.stack_bytes]; omega)

theorem ExpandCall.local_write {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off n : Nat) (fits : off + n ≤ 192) : s.mem.canWrite (localStack s + BitVec.ofNat 64 off) n = true := by
  rw [← c.local_address]
  exact caller_region_write _ b.stack c.valid.stack c.stackWrite _ _ (by rw [c.stack_bytes]; omega)

theorem ExpandCall.local_region {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off n : Nat) :
    regionSlice b.stack (640 + off) n = ⟨localStack s + BitVec.ofNat 64 off, n⟩ := by
  change (⟨b.stack.base + BitVec.ofNat 64 (640 + off), n⟩ : Region) = _
  rw [c.local_address]

theorem ExpandCall.stack_below {base s b prk info length} (c : ExpandCall base s b prk info length) :
    640 ≤ (localStack s).toNat := by
  have endFrame := frame_base_end s.sp 192 (Nat.le_trans (by decide : 192 ≤ 832) c.stackAvailable)
  have room := c.stackAvailable
  change (localStack s).toNat + 192 = s.sp.toNat at endFrame
  omega

theorem ExpandCall.stack_sha_disjoint {base s b prk info length} (c : ExpandCall base s b prk info length) :
    b.stack.Disjoint (callerImage (shaAddress base)) :=
  fun p h => c.valid.codeReadOnly p (.inl (.inl h.2)) (.inr (.inr h.1))

theorem ExpandCall.stack_slice_inside {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off n : Nat) (fits : off + n ≤ 832) (p : Addr) (h : (regionSlice b.stack off n).Contains p) :
    b.stack.Contains p :=
  regionSlice_inside _ _ _ c.valid.stack (c.stack_bytes.symm ▸ fits) p h

theorem ExpandCall.key_resources {base s b prk info length} (c : ExpandCall base s b prk info length)
    {t : Arm64.State} {events : List InstructionObservation} (through : LinkedExecution base s events t)
    (stack : t.sp = localStack s) (input : t.readReg64 .x0 = b.prk.base)
    (output : t.readReg64 .x1 = localStack s + 96#64) :
    KeyResources base t b.prk.bytes := by
  let nested := regionSlice b.stack 128 512
  let keyBlock := regionSlice b.stack 736 64
  have workEq : keyWorkspace t = nested := by
    change stackRegion t.sp 512 = _
    change stackRegion t.sp 512 = regionSlice b.stack 128 512
    rw [stack, c.stack_eq, stackRegion_slice s.sp 832 128 512 (by decide)]
    unfold stackRegion localStack
    rw [BitVec.sub_sub]
    rfl
  have outputEq : keyOutput t = keyBlock := by
    unfold keyOutput
    rw [output]
    exact (c.local_region 96 64).symm
  have inputEq : keyInput t b.prk.bytes = b.prk := by
    unfold keyInput
    rw [input]
  have keyAligned : (t.readReg64 .x1).toNat % 8 = 0 := by
    rw [output, BitVec.toNat_add]
    have aligned := c.local_alignment
    change (((localStack s).toNat + 96) % 2 ^ 64) % 8 = 0
    omega
  have inWork (p : Addr) (h : (keyWorkspace t).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 128 512 (by decide) p (show nested.Contains p from workEq ▸ h)
  have inKey (p : Addr) (h : (keyOutput t).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 736 64 (by decide) p (show keyBlock.Contains p from outputEq ▸ h)
  have separation : nested.Disjoint keyBlock :=
    regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 736 + 64 ≤ 832))
  exact {
    available := stack.symm ▸ Nat.le_trans (by decide : 512 ≤ 640) c.stack_below
    aligned := stack.symm ▸ c.local_alignment
    inputAligned := input.symm ▸ c.prkAligned
    outputAligned := keyAligned
    inputValid := inputEq.symm ▸ c.valid.prk
    outputValid := outputEq.symm ▸ regionSlice_valid _ _ _ c.valid.stack
      (c.stack_bytes.symm ▸ (by decide : 736 + 64 ≤ 832))
    imageValid := c.shaValid
    stackInput := fun p h => c.valid.stackInput.1 p ⟨inWork p h.1, inputEq ▸ h.2⟩
    stackOutput := fun p h => separation p ⟨workEq ▸ h.1, outputEq ▸ h.2⟩
    stackImage := fun p h => c.stack_sha_disjoint p ⟨inWork p h.1, h.2⟩
    outputInput := fun p h => c.valid.stackInput.1 p ⟨inKey p h.1, inputEq ▸ h.2⟩
    outputImage := fun p h => c.stack_sha_disjoint p ⟨inKey p h.1, h.2⟩
    inputRead := fun p h => through.grants.read _ _ (c.prkRead p (inputEq ▸ h))
    outputWrite := fun p h => (through.grants.write _ _).trans (c.stackWrite p (inKey p h))
    stackRead := fun p h => through.grants.read _ _ (c.stackRead p (inWork p h))
    stackWrite := fun p h => (through.grants.write _ _).trans (c.stackWrite p (inWork p h))
  }

theorem ExpandCall.finish_resources {base s b prk info length} (c : ExpandCall base s b prk info length)
    {t : Arm64.State} {events : List InstructionObservation} (through : LinkedExecution base s events t)
    (stack : t.sp = localStack s) (input : t.readReg64 .x0 = b.scratch.base + 8#64)
    (keyPtr : t.readReg64 .x1 = localStack s + 96#64) (output : t.readReg64 .x2 = localStack s + 160#64) :
    FinishResources base t (b.scratch.bytes - 8) := by
  let inner := regionSlice b.scratch 8 (b.scratch.bytes - 8)
  let nested := regionSlice b.stack 0 640
  let keyBlock := regionSlice b.stack 736 64
  let digest := regionSlice b.stack 800 32
  have within : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by have := c.data.scratchMin; omega
  have workEq : finishWorkspace t = nested := by
    change stackRegion t.sp 640 = regionSlice b.stack 0 640
    rw [stack, c.stack_eq, stackRegion_slice s.sp 832 0 640 (by decide)]
    unfold stackRegion localStack
    rw [BitVec.sub_sub]
    rfl
  have inputEq : finishInput t (b.scratch.bytes - 8) = inner := by
    unfold finishInput
    rw [input]
    rfl
  have keyEq : finishKey t = keyBlock := by
    unfold finishKey
    rw [keyPtr]
    exact (c.local_region 96 64).symm
  have digestEq : finishMac t = digest := by
    unfold finishMac
    rw [output]
    exact (c.local_region 160 32).symm
  have inputAligned : (t.readReg64 .x0).toNat % 8 = 0 := by
    rw [input, BitVec.toNat_add]
    have aligned := c.scratchAligned
    change ((b.scratch.base.toNat + 8) % 2 ^ 64) % 8 = 0
    omega
  have digestAligned : (t.readReg64 .x2).toNat % 8 = 0 := by
    rw [output, BitVec.toNat_add]
    have aligned := c.local_alignment
    change (((localStack s).toNat + 160) % 2 ^ 64) % 8 = 0
    omega
  have inInner (p : Addr) (h : (finishInput t (b.scratch.bytes - 8)).Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch within p (show inner.Contains p from inputEq ▸ h)
  have inWork (p : Addr) (h : (finishWorkspace t).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 0 640 (by decide) p (show nested.Contains p from workEq ▸ h)
  have inKey (p : Addr) (h : (finishKey t).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 736 64 (by decide) p (show keyBlock.Contains p from keyEq ▸ h)
  have inDigest (p : Addr) (h : (finishMac t).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 800 32 (by decide) p (show digest.Contains p from digestEq ▸ h)
  have keyAfter : nested.Disjoint keyBlock :=
    regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 736 + 64 ≤ 832))
  have digestAfter : nested.Disjoint digest :=
    regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 800 + 32 ≤ 832))
  have digestKey : keyBlock.Disjoint digest :=
    regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 800 + 32 ≤ 832))
  exact {
    available := stack.symm ▸ c.stack_below
    aligned := stack.symm ▸ c.local_alignment
    inputAligned := inputAligned
    outputAligned := digestAligned
    inputValid := inputEq.symm ▸ regionSlice_valid _ _ _ c.valid.scratch within
    keyValid := keyEq.symm ▸ regionSlice_valid _ _ _ c.valid.stack (c.stack_bytes.symm ▸ (by decide : 736 + 64 ≤ 832))
    macValid := digestEq.symm ▸ regionSlice_valid _ _ _ c.valid.stack (c.stack_bytes.symm ▸ (by decide : 800 + 32 ≤ 832))
    imageValid := c.shaValid
    stackInput := fun p h => c.valid.stackScratch p ⟨inWork p h.1, inInner p h.2⟩
    stackKey := fun p h => keyAfter p ⟨workEq ▸ h.1, keyEq ▸ h.2⟩
    stackMac := fun p h => digestAfter p ⟨workEq ▸ h.1, digestEq ▸ h.2⟩
    stackImage := fun p h => c.stack_sha_disjoint p ⟨inWork p h.1, h.2⟩
    macInput := fun p h => c.valid.stackScratch p ⟨inDigest p h.1, inInner p h.2⟩
    macKey := fun p h => digestKey p ⟨keyEq ▸ h.2, digestEq ▸ h.1⟩
    macImage := fun p h => c.stack_sha_disjoint p ⟨inDigest p h.1, h.2⟩
    inputRead := fun p h => through.grants.read _ _ (c.scratchRead p (inInner p h))
    keyRead := fun p h => through.grants.read _ _ (c.stackRead p (inKey p h))
    macWrite := fun p h => (through.grants.write _ _).trans (c.stackWrite p (inDigest p h))
    stackRead := fun p h => through.grants.read _ _ (c.stackRead p (inWork p h))
    stackWrite := fun p h => (through.grants.write _ _).trans (c.stackWrite p (inWork p h))
  }

end Crypto.HKDFSHA256.ARM64
