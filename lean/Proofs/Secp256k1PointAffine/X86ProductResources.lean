import Proofs.Secp256k1PointAffine.X86ProductLinked
import Proofs.Secp256k1PointAffine.X86PowerBounds

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (DataByte byteView byteView_read byteView_write64 byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModMul.X86_64 (stackRegion scratchRegion leftRegion rightRegion tableRegion resultRegion
  CallGrants call_grants pushed_byte readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable checked_access)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.P256.PointLoad.X86_64 (fieldRead fieldMemory mul_inputs field_read_view)

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] entered performed

def outputOperand : Operand → Prop
  | .outputX | .outputY | .decoded => True
  | _ => False

instance (op : Operand) : Decidable (outputOperand op) := by cases op <;> simp [outputOperand] <;> infer_instance

def slotRegion (s : Cpu) (op : Operand) : Region := ⟨slotAddress s op, 32⟩
def callFrame (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 56⟩
def callScratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 48⟩
def callLink (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩
def modulusRegion (s : Cpu) : Region := ⟨s.regs.get .r15, 40⟩
def value (s : Cpu) (op : Operand) : Nat := (readLimbs s.mem (slotAddress s op)).value

private theorem product_is_output (i : ProductIndex) : outputOperand (product i).output :=
  (by decide +kernel : ∀ j : ProductIndex, outputOperand (product j).output) i

structure Registers (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  table : t.regs.get .r15 = s.regs.get .r15
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

theorem Registers.address {s t : Cpu} (h : Registers s t) (op : Operand) :
    slotAddress t op = slotAddress s op := by cases op <;> simp only [slotAddress, h.stack, h.input, h.output]

theorem Registers.slot {s t : Cpu} (h : Registers s t) (op : Operand) :
    slotRegion t op = slotRegion s op := by unfold slotRegion; rw [h.address]

structure Resources (base : Val) (a : Authority) (s : Cpu) : Prop where
  slotReads : ∀ op, Readable (slotRegion s op) a
  slotWrites : ∀ op, outputOperand op → Writable (slotRegion s op) a
  frameRead : Readable (callFrame s) a
  frameWrite : Writable (callFrame s) a
  tableRead : Readable (modulusRegion s) a
  frameSeparate : ∀ op, (callFrame s).Disjoint (slotRegion s op)
  frameTable : (callFrame s).Disjoint (modulusRegion s)
  outputTable : ∀ op, outputOperand op → (slotRegion s op).Disjoint (modulusRegion s)
  modulus : (readLimbs s.mem (s.regs.get .r15)).value = prime
  inverse : (s.mem.readSize .q (s.regs.get .r15 + 32#64)).toNat = 0xd838091dd2253531
  images : ∀ r : Image, loaded r.bytes (r.address base) s
  access : ∀ r : Image, CodeAuthority r.bytes (r.address base) a
  live : s.ms = none

private theorem stack_areas (s : Cpu) :
    callScratch s = Crypto.HMACSHA256.regionSlice (callFrame s) 0 48 ∧
    callLink s = Crypto.HMACSHA256.regionSlice (callFrame s) 48 8 := by
  constructor
  · simp [callScratch, callFrame, Crypto.HMACSHA256.regionSlice]
  · unfold callLink callFrame Crypto.HMACSHA256.regionSlice
    congr 1
    bv_omega

theorem call_preserves_outside {base : Val} {i : ProductIndex} {s : Cpu}
    (entry : Entered base i s (entered i s)) {a : Authority} (r : Resources base a s)
    {p : Val} (outside : ¬(callFrame s).Contains p) :
    (entered i s).mem.read p = s.mem.read p := by
  have layout := (stack_areas s).2
  have valid : (callLink s).Valid := layout.symm ▸ regionSlice_valid _ _ _ r.frameRead.extent (by change 48 + 8 ≤ 56; decide)
  have apart : ¬(callLink s).Contains p := by
    rw [layout]
    exact fun hit => outside (regionSlice_inside _ _ _ r.frameRead.extent (by change 48 + 8 ≤ 56; decide) _ hit)
  have far := caller_outside_delta _ valid p apart
  change 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat at far
  rw [entry.memory, ← byteView_read, byteView_write64, read8_of_cell p (write64_cells_outside _ _ p _ far),
    byteView_read]

private theorem arithmetic_targets (i : ProductIndex) :
    linkOffset i < Crypto.Keccak256.byteLength image := by
  exact (by decide +kernel : ∀ j : ProductIndex, linkOffset j < Crypto.Keccak256.byteLength image) i

structure ProductResult (base : Val) (i : ProductIndex) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (linkOffset i)
  registers : Registers s t
  status : t.regs.get .rax = 0
  live : t.ms = none
  child : Crypto.P256.ModMul.X86_64.InputValues (reordered (entered i s))
  value : value t (product i).output = Crypto.P256.ModMul.referenceValue prime (value s (product i).left) (value s (product i).right)
  outside : ∀ p, ¬(callFrame s).Contains p → ¬(slotRegion s (product i).output).Contains p →
    t.mem.read p = s.mem.read p

theorem execute_product {base : Val} {a : Authority} {s : Cpu} (i : ProductIndex)
    (pc : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base a s)
    (rightReduced : value s (product i).right < prime) :
    LinkedReplay (family base) a s (productEvents i s) (performed i s) ∧ ProductResult base i s (performed i s) := by
  have target : canonical (multiplyBase base) = true := by
    have first := (r.access (.leaf .multiply)).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← linked_multiplier] using first.1
  have returned : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true :=
    ((r.access .parent).code _ (arithmetic_targets i)).1
  let t := reordered (entered i s)
  have entry := entered_effect base i s r.live pc target
  have e : Normalized base i s t := entry.normalized
  have rsp : Crypto.HMACSHA256.X86_64.savedBase t = (callFrame s).base := by
    unfold Crypto.HMACSHA256.X86_64.savedBase callFrame
    rw [e.stack, BitVec.sub_sub]
    rfl
  have frame : stackRegion t = callFrame s := by unfold stackRegion callFrame; rw [rsp]; rfl
  have scratch : scratchRegion t = callScratch s := by unfold scratchRegion callScratch; rw [rsp]; rfl
  have dest : resultRegion t = slotRegion s (product i).output := by
    unfold resultRegion slotRegion
    rw [e.output]
  have lhs : leftRegion t = slotRegion s (product i).left := by
    unfold leftRegion slotRegion
    rw [e.left]
  have rhs : rightRegion t = slotRegion s (product i).right := by
    unfold rightRegion slotRegion
    rw [e.right]
  have pool : tableRegion t = modulusRegion s := by
    unfold tableRegion modulusRegion
    rw [e.modulus]
  have leftSafe := r.slotReads (product i).left
  have rightSafe := r.slotReads (product i).right
  have outSafe := r.slotWrites (product i).output (product_is_output i)
  have scratchFit : (callScratch s).Valid := (stack_areas s).1.symm ▸
    regionSlice_valid _ _ _ r.frameRead.extent (by change 0 + 48 ≤ 56; decide)
  have scratchWithin : ∀ p, (callScratch s).Contains p → (callFrame s).Contains p := by
    rw [(stack_areas s).1]
    exact regionSlice_inside _ _ _ r.frameRead.extent (by change 0 + 48 ≤ 56; decide)
  have linkFit : (callLink s).Valid := (stack_areas s).2.symm ▸
    regionSlice_valid _ _ _ r.frameRead.extent (by change 48 + 8 ≤ 56; decide)
  have linkWithin : ∀ p, (callLink s).Contains p → (callFrame s).Contains p := by
    rw [(stack_areas s).2]
    exact regionSlice_inside _ _ _ r.frameRead.extent (by change 48 + 8 ≤ 56; decide)
  have regs : Crypto.P256.PointLoad.X86_64.MulFootprints t :=
    ⟨frame.symm ▸ r.frameRead.extent, scratch.symm ▸ scratchFit, dest.symm ▸ outSafe.extent,
      lhs.symm ▸ leftSafe.extent, rhs.symm ▸ rightSafe.extent, pool.symm ▸ r.tableRead.extent,
      frame.symm ▸ dest.symm ▸ r.frameSeparate _,
      scratch.symm ▸ lhs.symm ▸ (fun p h => r.frameSeparate _ p ⟨scratchWithin p h.1, h.2⟩),
      scratch.symm ▸ rhs.symm ▸ (fun p h => r.frameSeparate _ p ⟨scratchWithin p h.1, h.2⟩),
      scratch.symm ▸ pool.symm ▸ (fun p h => r.frameTable p ⟨scratchWithin p h.1, h.2⟩)⟩
  have rights : CallGrants a t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, (leftRegion t).base + _, width⟩
      rw [lhs]; exact checked_access false leftSafe.extent leftSafe.read
    · change ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, (rightRegion t).base + _, width⟩
      rw [rhs]; exact checked_access false rightSafe.extent rightSafe.read
    · change ∀ off width, off + width ≤ 40 → DataPermitted a ⟨false, (tableRegion t).base + _, width⟩
      rw [pool]; exact checked_access false r.tableRead.extent r.tableRead.read
    · change ∀ off width, off + width ≤ 32 → DataPermitted a ⟨true, (resultRegion t).base + _, width⟩
      rw [dest]; exact checked_access true outSafe.extent outSafe.write
    · intro off fits; rw [rsp]; exact checked_access false scratchFit (fun p hit => r.frameRead.read p (scratchWithin p hit)) off 8 fits
    · intro off fits; rw [rsp]; exact checked_access true scratchFit (fun p hit => r.frameWrite.write p (scratchWithin p hit)) off 8 fits
    · rw [e.stack]
      have area := checked_access false linkFit (fun p hit => r.frameRead.read p (linkWithin p hit)) 0 8
        (by change 0 + 8 ≤ 8; decide)
      simpa [callLink] using area
  have linkWrite : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
    have area := checked_access true linkFit (fun p hit => r.frameWrite.write p (linkWithin p hit)) 0 8
      (by change 0 + 8 ≤ 8; decide)
    simpa [callLink] using area
  have preserved (op : Operand) : readLimbs t.mem (slotAddress s op) = readLimbs s.mem (slotAddress s op) := by
    have eq := read_limbs_agree (r.slotReads op).extent (fun p hit =>
      call_preserves_outside entry r (fun inFrame => r.frameSeparate op p ⟨inFrame, hit⟩)) 0
      (by change 0 + 32 ≤ 32; decide)
    simpa [slotRegion] using eq
  have tableSame (p : Val) (hit : (modulusRegion s).Contains p) : t.mem.read p = s.mem.read p :=
    call_preserves_outside entry r (fun inFrame => r.frameTable _ ⟨inFrame, hit⟩)
  have modulus : (fieldRead t .rcx).value = prime := by
    have eq := read_limbs_agree r.tableRead.extent tableSame 0 (by change 0 + 32 ≤ 40; decide)
    rw [fieldRead, e.modulus, ← r.modulus]
    exact congrArg _ (by simpa [modulusRegion, field_read_view, native_read_view] using eq)
  have inverse : (t.mem.readSize .q (t.regs.get .rcx + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [e.modulus, ← r.inverse]
    exact congrArg BitVec.toNat (read_word_agree r.tableRead.extent tableSame 32 (by change 32 + 8 ≤ 40; decide))
  have left : (fieldRead t .rsi).value = value s (product i).left := by
    rw [fieldRead, e.left, value]
    simpa only [field_read_view, native_read_view] using (congrArg Crypto.P256.ModAdd.Words.value (preserved (product i).left))
  have right : (fieldRead t .rdx).value = value s (product i).right := by
    rw [fieldRead, e.right, value]
    simpa only [field_read_view, native_read_view] using (congrArg Crypto.P256.ModAdd.Words.value (preserved (product i).right))
  have modulo : Crypto.P256.ModMul.Modulus (fieldRead t .rcx).value (t.mem.readSize .q (t.regs.get .rcx + 32#64)).toNat := by
    rw [modulus, inverse]
    constructor <;> decide +kernel
  have reduce : (fieldRead t .rdx).value < (fieldRead t .rcx).value := by rwa [right, modulus]
  have childInput := mul_inputs t regs e.live modulo reduce
  have checked := Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants (entered i s) a entry.live childInput rights
  obtain ⟨words, run, effect, ret⟩ := linked_product i pc r.live target returned
    (r.images .parent) (r.access .parent) (r.images (.leaf .multiply)) (r.access (.leaf .multiply))
    linkWrite checked ⟨regs, reduce, modulo⟩
  have saved : Registers s (performed i s) := by
    refine ⟨?_, effect.input.trans e.parentInput, effect.output.trans e.parentOutput, effect.constants.trans e.parentModulus,
      effect.r12.trans e.r12,
      effect.r13.trans e.r13,
      effect.r14.trans e.r14⟩
    rw [effect.stack, e.stack, BitVec.sub_add_cancel]
  refine ⟨run, ret, saved, effect.status, effect.live, childInput, ?_, ?_⟩
  · unfold value
    rw [saved.address, native_read_view (performed i s).mem, effect.memory, e.output]
    have written : Crypto.P256.ModAdd.ARM64.readLimbs
        (Crypto.P256.ModAdd.X86_64.writeLimbs (fieldMemory .mul t) (slotAddress s (product i).output) words)
        (slotAddress s (product i).output) = words := read_written_limbs _ _ _
    rw [written, effect.value]
    change Crypto.P256.ModMul.referenceValue (fieldRead t .rcx).value (fieldRead t .rsi).value (fieldRead t .rdx).value = _
    rw [modulus, left, right]
    rfl
  · intro p outsideFrame outsideDest
    have scratchFar := caller_outside_delta _ scratchFit p (fun inside => outsideFrame (scratchWithin _ inside))
    have destFar := caller_outside_delta _ outSafe.extent p outsideDest
    change 48 ≤ (p - (callScratch s).base).toNat at scratchFar
    have scratchBase : (callScratch s).base = Crypto.HMACSHA256.X86_64.savedBase t := rsp.symm
    rw [scratchBase] at scratchFar
    rw [← byteView_read, effect.memory, e.output]
    have cell : (Crypto.P256.ModAdd.X86_64.writeLimbs (fieldMemory .mul t)
        (slotAddress s (product i).output) words).cells p = (fieldMemory .mul t).cells p :=
      writeWords_outside _ _ _ 4 _ destFar
    rw [read8_of_cell p cell]
    change Arm64.Memory.read8 (byteView (Crypto.HMACSHA256.X86_64.pushedMemory t 6)) p = _
    rw [byteView_read, pushed_byte t p scratchFar]
    exact call_preserves_outside entry r outsideFrame

theorem product_keeps {base : Val} {a : Authority} {i : ProductIndex} {s t : Cpu}
    (h : ProductResult base i s t) (r : Resources base a s) (op : Operand)
    (apart : (slotRegion s (product i).output).Disjoint (slotRegion s op)) :
    value t op = value s op := by
  unfold value
  rw [h.registers.address]
  have before (p : Val) (hit : (slotRegion s op).Contains p) : t.mem.read p = s.mem.read p :=
    h.outside p (fun stack => r.frameSeparate op p ⟨stack, hit⟩) (fun dst => apart p ⟨dst, hit⟩)
  have equal := read_limbs_agree (r.slotReads op).extent before 0 (by change 0 + 32 ≤ 32; decide)
  exact congrArg Crypto.P256.ModAdd.Words.value (by simpa [slotRegion] using equal)

theorem next_resources {base : Val} {a : Authority} {i : ProductIndex} {s t : Cpu} {trace}
    (r : Resources base a s) (run : LinkedReplay (family base) a s trace t)
    (h : ProductResult base i s t) : Resources base a t := by
  have stack : callFrame t = callFrame s := by unfold callFrame; rw [h.registers.stack]
  have table : modulusRegion t = modulusRegion s := by unfold modulusRegion; rw [h.registers.table]
  have same (p : Val) (hit : (modulusRegion s).Contains p) : t.mem.read p = s.mem.read p :=
    h.outside p (fun inFrame => r.frameTable _ ⟨inFrame, hit⟩)
      (fun inOut => r.outputTable _ (product_is_output i) _ ⟨inOut, hit⟩)
  refine ⟨fun op => (h.registers.slot op).symm ▸ r.slotReads op,
    fun op dst => (h.registers.slot op).symm ▸ r.slotWrites op dst,
    stack.symm ▸ r.frameRead, stack.symm ▸ r.frameWrite, table.symm ▸ r.tableRead,
    fun op => stack.symm ▸ (h.registers.slot op).symm ▸ r.frameSeparate op,
    stack.symm ▸ table.symm ▸ r.frameTable,
    fun op dst => (h.registers.slot op).symm ▸ table.symm ▸ r.outputTable op dst, ?_, ?_,
    fun rgn => run.keeps_code (r.access rgn) (r.images rgn), r.access, h.live⟩
  · rw [h.registers.table, ← r.modulus]
    have x := read_limbs_agree r.tableRead.extent same 0 (by change 0 + 32 ≤ 40; decide)
    exact congrArg _ (by simpa [modulusRegion] using x)
  · rw [h.registers.table, ← r.inverse]
    exact congrArg BitVec.toNat (read_word_agree r.tableRead.extent same 32 (by change 32 + 8 ≤ 40; decide))

theorem execute_ready_product {base : Val} {a : Authority} {i : ProductIndex} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base a s)
    (rhs : value s (product i).right < prime) :
    LinkedReplay (family base) a s (productEvents i s) (performed i s) ∧
      ProductResult base i s (performed i s) ∧ Resources base a (performed i s) := by
  obtain ⟨run, result⟩ := execute_product i pc r rhs
  exact ⟨run, result, next_resources r run result⟩

end Crypto.Secp256k1.PointAffine.X86_64
