import Proofs.SHA512OneShot.ARM64CallerFinalData
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word Block roundConstant)
open Crypto.SHA512Block.ARM64 (OneBlockInput CompressionInput oneBlockEntry oneBlockEntry_effect hashAddress
  initialBlock inputWords)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct address_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.Baseline (Region)

structure FinalCompressionSite {base : Word} (call : Invocation base) (s : Arm64.State) (block : Block) : Prop where
  pc : s.pc = base + 624#64
  stack : s.sp = call.view.sp - 400#64
  hash : hashAddress s = call.view.sp - 304#64
  source : s.readReg64 .x1 = call.view.sp - 304#64 + 72#64
  count : s.readReg64 .x2 = 1#64
  frameRead : ∀ off, off + 8 ≤ 1040 → s.mem.canRead (call.memory.frame.base + BitVec.ofNat 64 off) 8 = true
  frameWrite : ∀ off, off + 8 ≤ 1040 → s.mem.canWrite (call.memory.frame.base + BitVec.ofNat 64 off) 8 = true
  tableRead : ∀ i : Fin 80, s.mem.canRead (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  constants : ∀ i : Fin 80, s.mem.read64 (base + 1552#64 + BitVec.ofNat 64 (8 * i.val)) = roundConstant i
  bytes : blockFromBytes s.mem (s.readReg64 .x1) = block

private theorem hits (r : Region) (valid : r.Valid) (p : Word)
    (relative : (p - r.base).toNat < r.bytes) : r.Contains p := by
  have found := caller_region_contains_offset r valid _ relative
  rw [address_reconstruct] at found
  exact found

set_option maxRecDepth 8192 in
theorem finalCompressor_admission {base : Word} {call : Invocation base} {s : Arm64.State} {block : Block}
    (place : FinalCompressionSite call s block) : OneBlockInput s ∧ initialBlock s = block := by
  let t := oneBlockEntry s
  let root := call.memory.frame
  let schedule := regionSlice root 0 640
  let state := regionSlice root 736 64
  let table := regionSlice call.memory.image 1552 640
  have geometry := oneBlockEntry_effect s place.count
  have start : t.sp = root.base := by
    rw [show t.sp = _ from geometry.stack, place.stack, BitVec.sub_sub]
    rfl
  have buffer : t.readReg64 .x1 = root.base + BitVec.ofNat 64 808 := by
    rw [show t.readReg64 .x1 = _ from geometry.source, place.source]
    change call.view.sp - 304#64 + 72#64 = call.view.sp - 1040#64 + 808#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hash : hashAddress t = state.base := by
    rw [show hashAddress t = _ from geometry.hash, place.hash]
    change call.view.sp - 304#64 = call.view.sp - 1040#64 + 736#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have tableAddr : t.pc + 912#64 = table.base := by
    rw [show t.pc = _ from geometry.pc, place.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have validSched : schedule.Valid :=
    regionSlice_valid root 0 640 call.caller.memory.frameValid (by change 0 + 640 ≤ 1040; decide)
  have validHash : state.Valid :=
    regionSlice_valid root 736 64 call.caller.memory.frameValid (by change 736 + 64 ≤ 1040; decide)
  have validTable : table.Valid :=
    regionSlice_valid _ 1552 640 call.caller.memory.imageValid (by change 1552 + 640 ≤ 2256; decide)
  have mem : t.mem = s.mem := geometry.memory
  have scheduleWrite (i : Fin 80) : t.mem.canWrite (t.sp + wordOffset i.val) 8 = true := by
    rw [mem, start]
    exact place.frameWrite _ (by have := i.isLt; omega)
  refine ⟨⟨place.count, ⟨⟨geometry.inputCount, ?_, ?_, ?_⟩, geometry.scheduleBase, ?_, scheduleWrite,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩, place.bytes⟩
  · intro i
    rw [mem, buffer, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.frameRead _ (by have := i.isLt; omega)
  · intro i
    rw [geometry.scheduleBase]
    exact scheduleWrite ⟨i.val, by have := i.isLt; omega⟩
  · intro i j
    rw [buffer, geometry.scheduleBase, start, BitVec.add_assoc, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  · intro i
    rw [mem, show (oneBlockEntry s).sp = _ from start]
    exact place.frameRead _ (by have := i.isLt; omega)
  · intro i
    rw [mem, show hashAddress (oneBlockEntry s) = _ from hash]
    change s.mem.canRead (root.base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.frameRead _ (by have := i.isLt; omega)
  · intro i
    rw [mem, show hashAddress (oneBlockEntry s) = _ from hash]
    change s.mem.canWrite (root.base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact place.frameWrite _ (by have := i.isLt; omega)
  · intro i
    rw [mem, show (oneBlockEntry s).pc + 912#64 = _ from tableAddr]
    exact place.tableRead i
  · intro i
    rw [mem, show (oneBlockEntry s).pc + 912#64 = _ from tableAddr]
    exact place.constants i
  · intro p hp
    rw [hash] at hp
    have far := caller_outside_delta schedule validSched p (fun near =>
      regionSlices_disjoint root 0 640 736 64 call.caller.memory.frameValid (by decide)
        (by change 736 + 64 ≤ 1040; decide) p ⟨near, hits state validHash p hp⟩)
    rw [show (oneBlockEntry s).sp = _ from start]
    simpa only [schedule, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using far
  · intro p hp
    rw [tableAddr] at hp
    have far := caller_outside_delta schedule validSched p (fun near => call.caller.memory.frameImage p
      ⟨regionSlice_inside root 0 640 call.caller.memory.frameValid (by change 0 + 640 ≤ 1040; decide) p near,
       regionSlice_inside _ 1552 640 call.caller.memory.imageValid (by change 1552 + 640 ≤ 2256; decide) p
         (hits table validTable p hp)⟩)
    rw [show (oneBlockEntry s).sp = _ from start]
    simpa only [schedule, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using far

theorem finalCompressor_loopAdmission {base : Word} {call : Invocation base} {s : Arm64.State} {block : Block}
    (place : FinalCompressionSite call s block) : LoopInputs [block] (prepared s) := by
  have ready := finalCompressor_admission place
  have front := oneBlockEntry_effect s place.count
  have message : initialBlock (oneBlockEntry s) = block := by
    simp only [initialBlock, inputWords, front.memory, front.source]
    exact ready.2
  exact ⟨⟨ready.1.prepared, message⟩, True.intro⟩

end Crypto.SHA512OneShot.ARM64
