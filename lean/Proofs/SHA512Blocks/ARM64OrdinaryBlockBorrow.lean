import Proofs.SHA512Blocks.ARM64OrdinaryBlockPrelude

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (codeLoaded_of_cells caller_outside_delta caller_region_contains_offset
  canRead_write64 canWrite_write8 read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def Invocation.updateGateState {base : Word} (call : Invocation base) := updateGate (updateEntry call.view)

private theorem blockLocations {base : Word} (call : Invocation base) (site : OrdinaryBlockSite base call) :
    fullFrame call.updateGateState = rootBlockFrame call ∧
      fullCode (base + 160#64) = rootBlockCode call ∧
      fullConstants (base + 160#64) = rootBlockConstants call ∧
      fullLink (base + 160#64) = rootBlockLink call := by
  have stack : call.updateGateState.sp - 640#64 = call.memory.frame.base := by
    rw [show call.updateGateState.sp = _ from site.stack]
    change call.view.sp - 416#64 - 640#64 = call.view.sp - 1056#64
    bv_omega
  constructor
  · simp only [fullFrame, rootBlockFrame, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, stack]
  · simp only [fullCode, fullConstants, fullLink, rootBlockCode, rootBlockConstants, rootBlockLink,
      regionSlice, show call.memory.image.base = base from rfl, BitVec.add_assoc]
    exact ⟨rfl, rfl, rfl⟩

private theorem countWrite_permission (m : Arm64.Memory) (base value p : Word) (n : Nat) :
    (m.write64 base value).canWrite p n = m.canWrite p n := by
  unfold Arm64.Memory.write64
  simp only [canWrite_write8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryDispatchGrants {base : Word} (call : Invocation base) :
    BlockDispatchGrants (base + 160#64) (updateEntry call.view) := by
  let t := call.updateGateState
  let a := rootBlockAddresses call
  let stack := call.memory.frame
  let image := call.memory.image
  let mem := call.caller.memory
  have site := ordinaryBlockSite call
  have addr : fullAddresses t = a := site.addresses
  have count : t.readReg64 .x2 = rootBlockCount call := site.count
  obtain ⟨frame, code, table, link⟩ := blockLocations call site
  have stackGrants := rootBlockGeometry call
  obtain ⟨_, atGate⟩ := site.reached
  have readStack (off : Nat) (fits : off + 8 ≤ 1056) :
      t.mem.canRead (stack.base + BitVec.ofNat 64 off) 8 = true :=
    atGate.keepsReadable _ 8 (call.spanRead stack mem.frameValid (fun _ h => .inr (.inr h)) off 8 fits)
  have writeStack (off : Nat) (fits : off + 8 ≤ 1056) :
      t.mem.canWrite (stack.base + BitVec.ofNat 64 off) 8 = true :=
    atGate.keepsWritable _ 8 (call.spanWrite stack mem.frameValid (fun _ h => .inr h) off 8 fits)
  have storedRead (p : Word) (n : Nat) (right : t.mem.canRead p n = true) : (countStored t).canRead p n = true :=
    canRead_write64 _ _ _ p n right
  have storedWrite (p : Word) (n : Nat) (right : t.mem.canWrite p n = true) : (countStored t).canWrite p n = true :=
    (countWrite_permission _ _ _ p n).trans right
  have fetched := call.codeSlice (blockProgram (base + 704#64)) 704 rfl (by
    change 704 + (blockProgram 0#64).code.length ≤ 2352
    decide +kernel) call.caller.image.blocks
  have bound : (blockProgram 0#64).code.length = 932 := by decide +kernel
  have stable (p : Word) (outside : ¬a.countRegion.Contains p) :
      (countStored t).cells p = t.mem.cells p := by
    apply write64_cells_outside
    rw [addr]
    exact caller_outside_delta a.countRegion stackGrants.countValid p outside
  have stableImage (p : Word) (inside : image.Contains p) : (countStored t).cells p = call.view.mem.cells p := by
    have outside : ¬stack.Contains p := fun overlap => mem.frameImage p ⟨overlap, inside⟩
    have away : ¬a.countRegion.Contains p := fun hit =>
      outside (regionSlice_inside stack 736 8 mem.frameValid (by change 736+8 ≤ 1056; decide) p hit)
    exact (stable p away).trans (atGate.frame_outside_exclusive call.scoped p (by
      rintro (out | frame)
      · exact mem.digestImage p ⟨out, inside⟩
      · exact outside frame))
  refine ⟨site.aligned, ?_, ?_⟩
  · change t.mem.canWrite (fullAddresses t).count 8 = true
    rw [addr]
    exact writeStack 736 (by decide)
  · change FullBorrow (base + 160#64) t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [addr, count, frame, code, table, link]
      exact stackGrants
    · apply storedRead
      rw [addr]
      exact readStack 736 (by decide)
    · intro i
      apply storedRead
      rw [frame]
      simpa only [rootBlockFrame, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, wordOffset] using
        readStack (8 * i.val) (by have := i.isLt; omega)
    · intro i
      apply storedWrite
      rw [frame]
      simpa only [rootBlockFrame, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, wordOffset] using
        writeStack (8 * i.val) (by have := i.isLt; omega)
    · intro i
      apply storedRead
      rw [addr]
      change t.mem.canRead (stack.base + BitVec.ofNat 64 752 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readStack _ (by have := i.isLt; omega)
    · intro i
      apply storedWrite
      rw [addr]
      change t.mem.canWrite (stack.base + BitVec.ofNat 64 752 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact writeStack _ (by have := i.isLt; omega)
    · intro j fit
      apply storedRead
      rw [addr]
      have within : j + 8 ≤ call.message.bytes.size := by
        rw [count] at fit
        have countBound : call.message.bytes.size / 128 < 2^64 := by have := mem.countFits; omega
        unfold rootBlockCount at fit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound] at fit
        have blocks := Nat.div_mul_le_self call.message.bytes.size 128
        omega
      exact atGate.keepsReadable _ 8 (call.spanRead _ mem.payload_valid (fun _ hit => .inr (.inl hit)) j 8 within)
    · intro i
      apply storedRead
      rw [table]
      change t.mem.canRead (image.base + BitVec.ofNat 64 1640 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact atGate.keepsReadable _ 8 (call.spanImageRead (1640 + 8 * i.val) 8 (by omega) (by have := i.isLt; omega))
    · intro i
      rw [table]
      have preserved : (countStored t).read64 (base + 1640#64 + wordOffset i.val) =
          call.view.mem.read64 (base + 1640#64 + wordOffset i.val) := by
        apply read64_eq_of_cells
        intro j
        change (countStored t).cells (image.base + 1640#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
          call.view.mem.cells (image.base + 1640#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 1640 = 1640#64 from rfl,
          ← BitVec.ofNat_add]
        exact stableImage _ (caller_region_contains_offset image mem.imageValid _
          (by change 1640 + (8 * i.val + j.val) < 2352; have := i.isLt; have := j.isLt; omega))
      exact preserved.trans ((call.read64 _).trans
        (call.caller.image.constants i))
    · rw [code]
      apply codeLoaded_of_cells fetched
      intro i hi
      have fit : i < 932 := by
        change i < (blockProgram 0#64).code.length at hi
        rwa [bound] at hi
      change (countStored t).cells (image.base + 704#64 + BitVec.ofNat 64 i) =
        call.view.mem.cells (image.base + 704#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 704 = 704#64 from rfl, ← BitVec.ofNat_add]
      exact stableImage _ (caller_region_contains_offset image mem.imageValid _
        (by change 704 + i < 2352; omega))

end Crypto.SHA512Blocks.ARM64.Caller
