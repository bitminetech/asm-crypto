import Proofs.SHA512Blocks.ARM64OrdinaryFinalPad

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)

def paddingBlocksAddresses {base : Word} (call : Invocation base) : Addresses :=
  ⟨call.memory.frame.base + 752#64, call.memory.frame.base + 824#64, base + 2344#64⟩

def paddingBlocksFrame {base : Word} (call : Invocation base) : Region := regionSlice call.memory.frame 16 640

structure OrdinaryPaddingCall {base : Word} (call : Invocation base) (s : Arm64.State) : Prop where
  path : LinkedPath call.view s
  live : s.status = .Running
  pc : s.pc = base + 704#64
  stack : s.sp = call.view.sp - 400#64
  context : s.readReg64 .x0 = call.view.sp - 304#64
  data : s.readReg64 .x1 = call.view.sp - 304#64 + 72#64
  count : s.readReg64 .x2 = base + 2344#64

set_option maxRecDepth 8192 in
private theorem ordinaryPadGeometry {base : Word} (call : Invocation base) (ret : Word) :
    EntryRanges (paddingBlocksAddresses call) 1#64 (paddingBlocksFrame call) (rootBlockCode call)
      (rootBlockConstants call) ⟨ret, 0⟩ := by
  let a := paddingBlocksAddresses call
  let stack := call.memory.frame
  let image := call.memory.image
  let mem := call.caller.memory
  have hash : a.hashRegion = regionSlice stack 752 64 := rfl
  have data : a.dataRegion 1#64 = regionSlice stack 824 128 := rfl
  have pointer : a.countRegion = regionSlice image 2344 8 := rfl
  have apart : a.hashRegion.Disjoint (paddingBlocksFrame call) := by
    rw [hash]
    intro p ⟨h, f⟩
    exact regionSlices_disjoint stack 16 640 752 64 mem.frameValid (by decide) (by change 752 + 64 ≤ 1056; decide) p ⟨f, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, apart, ?_⟩
  · rw [hash]
    exact regionSlice_valid stack 752 64 mem.frameValid (by change 752 + 64 ≤ 1056; decide)
  · rw [pointer]
    exact regionSlice_valid image 2344 8 mem.imageValid (by change 2344 + 8 ≤ 2352; decide)
  · rw [data]
    exact regionSlice_valid stack 824 128 mem.frameValid (by change 824 + 128 ≤ 1056; decide)
  · exact regionSlice_valid stack 16 640 mem.frameValid (by change 16 + 640 ≤ 1056; decide)
  · exact regionSlice_valid image 704 932 mem.imageValid (by change 704 + 932 ≤ 2352; decide)
  · exact regionSlice_valid image 1640 640 mem.imageValid (by change 1640 + 640 ≤ 2352; decide)
  · exact Nat.le_of_lt ret.isLt
  · intro p h w
    have touched : stack.Contains p := by
      rcases w with hashCell | frameCell
      · exact regionSlice_inside stack 752 64 mem.frameValid (by change 752 + 64 ≤ 1056; decide) p (hash ▸ hashCell)
      · exact regionSlice_inside stack 16 640 mem.frameValid (by change 16 + 640 ≤ 1056; decide) p frameCell
    rcases h with bytes | ptr | code | table | link
    · have inside : (regionSlice stack 824 128).Contains p := data ▸ bytes
      rcases w with hashCell | frameCell
      · exact regionSlices_disjoint stack 752 64 824 128 mem.frameValid (by decide)
          (by change 824 + 128 ≤ 1056; decide) p ⟨hash ▸ hashCell, inside⟩
      · exact regionSlices_disjoint stack 16 640 824 128 mem.frameValid (by decide)
          (by change 824 + 128 ≤ 1056; decide) p ⟨frameCell, inside⟩
    · exact mem.frameImage p ⟨touched, regionSlice_inside image 2344 8 mem.imageValid
        (by change 2344 + 8 ≤ 2352; decide) p (pointer ▸ ptr)⟩
    · exact mem.frameImage p ⟨touched, regionSlice_inside image 704 932 mem.imageValid
        (by change 704 + 932 ≤ 2352; decide) p code⟩
    · exact mem.frameImage p ⟨touched, regionSlice_inside image 1640 640 mem.imageValid
        (by change 1640 + 640 ≤ 2352; decide) p table⟩
    · exact (Nat.not_lt_of_ge link.1) link.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryPaddingBorrow {base : Word} (call : Invocation base)
    {s : Arm64.State} (native : OrdinaryPaddingCall call s) : Subcall s 1#64 := by
  let stack := call.memory.frame
  let image := call.memory.image
  have geometry := ordinaryPadGeometry call (s.readReg64 .lr)
  have address : addresses s = paddingBlocksAddresses call := by
    change Addresses.mk (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) = _
    rw [native.context, native.data, native.count, frameAddress call.view 304 (by decide), BitVec.add_assoc]
    rfl
  have frameShape : frame s = paddingBlocksFrame call := by
    unfold frame paddingBlocksFrame regionSlice
    rw [native.stack, BitVec.sub_sub, show (400#64 + 640#64 : Word) = 1040#64 from rfl, frameAddress call.view 1040 (by decide)]
    rfl
  have codeShape : ARM64.code s = rootBlockCode call := by unfold ARM64.code rootBlockCode regionSlice; rw [native.pc]; rfl
  have tableShape : constants s = rootBlockConstants call := by
    unfold constants rootBlockConstants regionSlice
    rw [native.pc, BitVec.add_assoc]
    rfl
  have lead := call.codeSlice (blockProgram (base + 704#64)) 704 rfl (by
    change 704 + (blockProgram 0#64).code.length ≤ 2352
    decide +kernel) call.caller.image.blocks
  obtain ⟨_, path⟩ := native.path
  have readStack (off span : Nat) (fits : off + span ≤ 1056) :
      s.mem.canRead (stack.base + BitVec.ofNat 64 off) span = true :=
    path.keepsReadable _ span (call.spanRead stack call.caller.memory.frameValid (fun _ h => .inr (.inr h)) off span fits)
  have writeStack (off span : Nat) (fits : off + span ≤ 1056) :
      s.mem.canWrite (stack.base + BitVec.ofNat 64 off) span = true :=
    path.keepsWritable _ span (call.spanWrite stack call.caller.memory.frameValid (fun _ h => .inr h) off span fits)
  have readImage (off span : Nat) (first : 1640 ≤ off) (fits : off + span ≤ 2352) :
      s.mem.canRead (base + BitVec.ofNat 64 off) span = true :=
    path.keepsReadable _ span (call.spanImageRead off span first fits)
  have imageValue (off : Nat) (fits : off + 8 ≤ 2352) :
      s.mem.read64 (base + BitVec.ofNat 64 off) = call.state.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply Eq.trans _ (call.read64 _)
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside : image.Contains (base + BitVec.ofNat 64 (off + j.val)) :=
      caller_region_contains_offset image call.caller.memory.imageValid _
        (by change off + j.val < 2352; have := j.isLt; omega)
    exact path.frame_outside_exclusive call.scoped _ (by
      rintro (out | frame)
      · exact call.caller.memory.digestImage _ ⟨out, inside⟩
      · exact call.caller.memory.frameImage _ ⟨frame, inside⟩)
  refine ⟨?_, ?_, ?_, ?_, native.pc.symm ▸ path.keepsCode lead, native.live⟩
  · rw [address, frameShape, codeShape, tableShape]
    exact geometry
  · constructor
    · intro i
      rw [frameShape]
      change s.mem.canRead (stack.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readStack _ 8 (by have := i.isLt; omega)
    · intro i
      rw [frameShape]
      change s.mem.canWrite (stack.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact writeStack _ 8 (by have := i.isLt; omega)
    · intro i
      rw [address]
      change s.mem.canRead (stack.base + BitVec.ofNat 64 752 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readStack _ 8 (by have := i.isLt; omega)
    · intro i
      rw [address]
      change s.mem.canWrite (stack.base + BitVec.ofNat 64 752 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact writeStack _ 8 (by have := i.isLt; omega)
    · intro j fit
      rw [address]
      change s.mem.canRead (stack.base + BitVec.ofNat 64 824 + BitVec.ofNat 64 j) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readStack _ 8 (by change j + 8 ≤ 128 at fit; omega)
    · intro i
      rw [tableShape]
      change s.mem.canRead (base + BitVec.ofNat 64 1640 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readImage _ 8 (by omega) (by have := i.isLt; omega)
    · intro i
      rw [tableShape]
      change s.mem.read64 (base + BitVec.ofNat 64 1640 + BitVec.ofNat 64 (8 * i.val)) = _
      have read := imageValue (1640 + 8 * i.val) (by have := i.isLt; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at read
      exact read.trans (call.caller.image.constants i)
    · intro i
      exact (snapshot_data _ _ i).symm
  · rw [native.count]
    exact readImage 2344 8 (by decide) (by decide)
  · unfold countValue
    rw [native.count]
    exact (imageValue 2344 (by decide)).trans call.caller.image.singleBlock

end Crypto.SHA512Blocks.ARM64.Caller
