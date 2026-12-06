import Proofs.SHA512OneShot.ARM64CallerCompressorSite
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.ARM64 (updateFrontDone wrapperUpdateEntry blockProgram)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (codeLoaded_of_cells perm_write8)
open Crypto.ARM64.Imported (read8_of_cell canRead_write64 canWrite_write64 write64_cells_outside
  caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (logical_read64)

structure CompressorMemory {base : Word} (call : Invocation base) (m : Arm64.Memory) : Prop where
  frameRead : ∀ offset, offset + 8 ≤ 1040 → m.canRead (call.memory.frame.base + BitVec.ofNat 64 offset) 8 = true
  frameWrite : ∀ offset, offset + 8 ≤ 1040 → m.canWrite (call.memory.frame.base + BitVec.ofNat 64 offset) 8 = true
  payloadRead : ∀ offset, offset + 8 ≤ call.message.bytes.size →
    m.canRead ((call.memory.payload call.message).base + BitVec.ofNat 64 offset) 8 = true
  tableRead : ∀ i : Fin 80, m.canRead (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  constants : ∀ i : Fin 80, m.read64 (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) = roundConstant i
  permissions : ScopedPermissions call.memory.scope m
  text : (blockProgram (base + 624#64)).CodeLoaded m
  payloadBytes : Crypto.SHA512OneShot.RISCV64.MessageBytes m (call.memory.payload call.message).base call.message.bytes.data

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerCompressorMemory {base : Word} (call : Invocation base) :
    CompressorMemory call call.blockFront.mem := by
  let s := call.view
  let up := wrapperUpdateEntry s
  have ready := callerUpdateFront call
  have effect := updateFront_effect _ _ ready.ready
  let openState := Crypto.SHA512Block.ARM64.updateSaved up
  obtain ⟨_, native⟩ := ready.path
  let target := s.sp - 304#64 + 64#64
  let length := BitVec.ofNat 64 call.message.bytes.size
  have write : call.blockFront.mem = openState.mem.write64 target length := by
    exact effect.memory.trans (by rw [ready.context])
  have location : target = call.memory.frame.base + BitVec.ofNat 64 800 := by
    change s.sp - 304#64 + 64#64 = s.sp - 1040#64 + 800#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have outside (p : Word) (shared : call.memory.scope.shared p) :
      call.blockFront.mem.cells p = s.mem.cells p := by
    have delta := call.caller.memory.frame_outside (p := p) (by
      rcases shared with input | image
      · exact .inl input
      · exact .inr (.inr image))
    have separate : 8 ≤ (p - target).toNat := by
      rw [location]
      exact Crypto.SHA512OneShot.frameOffset _ _ 800 1040 8 (by decide) (by decide) delta
    rw [write]
    exact (write64_cells_outside _ _ _ _ separate).trans (native.frame_outside_exclusive call.scoped p (by
      rintro (digest | frame)
      rcases shared with input | image
      · exact call.caller.memory.digestInput p ⟨digest, input⟩
      · exact call.caller.memory.digestImage p ⟨digest, image⟩
      rcases shared with input | image
      · exact call.caller.memory.frameInput p ⟨frame, input⟩
      · exact call.caller.memory.frameImage p ⟨frame, image⟩))
  constructor
  · intro off within
    rw [write]
    exact canRead_write64 _ _ _ _ _ (native.keepsReadable _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) off 8 within))
  · intro off within
    rw [write, canWrite_write64]
    exact native.keepsWritable _ _ (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) off 8 within)
  · intro off within
    rw [write]
    exact canRead_write64 _ _ _ _ _ (native.keepsReadable _ _ (call.spanRead _ call.caller.memory.payload_valid
      (fun _ h => .inr (.inl h)) off 8 within))
  · intro i
    rw [write, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add]
    exact canRead_write64 _ _ _ _ _ (native.keepsReadable _ _ (call.spanRead _ call.caller.memory.imageValid
      (fun _ h => .inr (.inr (.inr h))) (1552 + 8 * i.val) 8
      (by change 1552 + 8 * i.val + 8 ≤ 2256; have := i.isLt; omega)))
  · intro i
    rw [← call.caller.image.constants i, ← logical_read64 call.memory call.message call.state.mem]
    apply read64_eq_of_cells
    intro j
    apply outside
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact .inr (caller_region_contains_offset _ call.caller.memory.imageValid _
      (by change 1552 + (8 * i.val + j.val) < 2256; have := i.isLt; have := j.isLt; omega))
  · apply call.scoped.transport
    intro p
    rw [write]
    simp only [Arm64.Memory.write64, perm_write8]
    exact native.keepsPermissions p
  · let program := blockProgram (base + 624#64)
    have size : program.code.length = 924 := by
      change (blockProgram 0#64).code.length = 924
      decide +kernel
    have code : program.CodeLoaded s.mem :=
      call.codeSlice program 624 rfl (by rw [size]; decide) call.caller.image.blocks
    apply codeLoaded_of_cells code
    intro i hi
    apply outside
    right
    change call.memory.image.Contains (base + 624#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 624 = 624#64 from rfl, ← BitVec.ofNat_add]
    rw [size] at hi
    exact caller_region_contains_offset _ call.caller.memory.imageValid _
      (by change 624 + i < 2256; omega)
  · intro i hi
    have loc := caller_region_contains_offset _ call.caller.memory.payload_valid i hi
    have kept := read8_of_cell _ (outside _ (.inl (call.caller.memory.payload_inside loc)))
    rw [kept]
    change UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 i)) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, call.encoded.bytes ⟨i, hi⟩]
    change call.message.bytes[i]! = _
    exact getElem!_pos call.message.bytes i hi

end Crypto.SHA512OneShot.ARM64
