import Proofs.SHA512Blocks.ARM64CompressionTrace
import Proofs.SHA512Blocks.MemoryEncoding
import Proofs.SHA512OneShot.RISCV64MessageCodec
import Proofs.SHA512OneShot.MemoryOctets
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.SHA512Blocks.ARM64

open Crypto.Reference.SHA512Block (Word Block roundConstant)
open Crypto.Reference.SHA512Blocks (readBlocks readBlocks_length)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta address_reconstruct)
open Crypto.SHA512Block.ARM64 (CompressionInput hashAddress initialBlock inputWords)
open Crypto.SHA512Block.RISCV64 (wordOffset messageWord)
open Crypto.SHA512OneShot (inputOctets)
open Crypto.SHA512OneShot.ARM64 (BlockOperand blockSetup blockSetup_effect)
open Crypto.SHA512OneShot.RISCV64 (blockWords)

def addresses (s : Arm64.State) : Addresses :=
  ⟨hashAddress s, s.readReg64 .x1, s.readReg64 .x2⟩

def frame (s : Arm64.State) : Region := ⟨s.sp - 640#64, 640⟩
def code (s : Arm64.State) : Region := ⟨s.pc, 932⟩
def constants (s : Arm64.State) : Region := ⟨s.pc + 936#64, 640⟩
def link (s : Arm64.State) : Region := ⟨s.readReg64 .lr, 0⟩

def argumentBlocks (args : Arguments) : List Block := readBlocks args.data.toArray args.count.toNat

theorem length_args (args : Arguments) : (argumentBlocks args).length = args.count.toNat :=
  readBlocks_length _ _

structure EntryRanges (addresses : Addresses) (count : Word) (frame code constants link : Region) : Prop where
  hashValid : addresses.hashRegion.Valid
  countValid : addresses.countRegion.Valid
  dataValid : (addresses.dataRegion count).Valid
  frameValid : frame.Valid
  codeValid : code.Valid
  constantsValid : constants.Valid
  linkValid : link.Valid
  hashStack : addresses.hashRegion.Disjoint frame
  immutable : ∀ p, (scope addresses count frame code constants link).shared p →
    ¬ (scope addresses count frame code constants link).exclusive p
theorem EntryRanges.ofAligned {a : Addresses} {count : Word} {frame code constants link : Region}
    (geometry : EntryMemory a count frame code constants link) : EntryRanges a count frame code constants link :=
  ⟨geometry.hashValid, geometry.countValid, geometry.dataValid, geometry.frameValid, geometry.codeValid,
    geometry.constantsValid, geometry.linkValid, geometry.hashStack, geometry.immutable⟩

structure BlockMemory (initial : Arm64.State) (args : Arguments) (mem : Arm64.Memory) : Prop where
  frameRead : ∀ i : Fin 80, mem.canRead ((frame initial).base + wordOffset i.val) 8 = true
  frameWrite : ∀ i : Fin 80, mem.canWrite ((frame initial).base + wordOffset i.val) 8 = true
  hashRead : ∀ i : Fin 8, mem.canRead ((addresses initial).hash + wordOffset i.val) 8 = true
  hashWrite : ∀ i : Fin 8, mem.canWrite ((addresses initial).hash + wordOffset i.val) 8 = true
  dataRead : ∀ j, j + 8 ≤ 128 * args.count.toNat →
    mem.canRead ((addresses initial).data + BitVec.ofNat 64 j) 8 = true
  tableRead : ∀ i : Fin 80, mem.canRead ((constants initial).base + wordOffset i.val) 8 = true
  tableBytes : ∀ i : Fin 80, mem.read64 ((constants initial).base + wordOffset i.val) = roundConstant i
  dataBytes : ∀ i : Fin (128 * args.count.toNat),
    mem.read8 ((addresses initial).data + BitVec.ofNat 64 i.val) = args.data[i].toBitVec

structure BlockSite (initial s : Arm64.State) (args : Arguments) (i : Nat) : Prop where
  pc : s.pc = initial.pc + 12#64
  stack : s.sp = (frame initial).base
  hash : hashAddress s = (addresses initial).hash
  source : s.readReg64 .x1 = (addresses initial).data + BitVec.ofNat 64 (128 * i)
  memory : BlockMemory initial args s.mem

private theorem hits (r : Region) (valid : r.Valid) (p : Word) (relative : (p - r.base).toNat < r.bytes) :
    r.Contains p := by
  have found := caller_region_contains_offset r valid _ relative
  rw [address_reconstruct] at found
  exact found

set_option maxRecDepth 8192 in
theorem firstOperand_fromRanges {initial s : Arm64.State} {args : Arguments}
    (geometry : EntryRanges (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial))
    {i : Fin (argumentBlocks args).length} (site : BlockSite initial s args i.val) :
    BlockOperand s ((argumentBlocks args).get i) := by
  let t := runDecoded blockSetup s
  have setup := blockSetup_effect s
  have shape : t = _ := setup
  have stack : t.sp = (frame initial).base := site.stack
  have hp : hashAddress t = (addresses initial).hash := by
    rw [shape]
    exact site.hash
  have tp : t.pc + 916#64 = (constants initial).base := by
    have pos : t.pc = s.pc + 8#64 := by rw [shape]; rfl
    rw [pos, site.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have src : t.readReg64 .x1 = (addresses initial).data + BitVec.ofNat 64 (128 * i.val) := by
    rw [shape]
    exact site.source
  have mem : t.mem = s.mem := by rw [shape]; rfl
  have baseReg : t.readReg64 .x4 = t.sp := by rw [shape]; rfl
  have counter : t.readReg64 .x15 = 16#64 := by rw [shape]; rfl
  have validIndex : i.val < args.count.toNat := by simpa only [length_args] using i.isLt
  have capacity : 128 * i.val + 128 ≤ 128 * args.count.toNat := by omega
  have scheduleR (j : Fin 80) : t.mem.canRead (t.sp + wordOffset j.val) 8 = true := by
    rw [mem, stack]
    exact site.memory.frameRead j
  have scheduleW (j : Fin 80) : t.mem.canWrite (t.sp + wordOffset j.val) 8 = true := by
    rw [mem, stack]
    exact site.memory.frameWrite j
  refine ⟨⟨⟨counter, ?_, ?_, ?_⟩, baseReg, scheduleR, scheduleW, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [src, mem, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact site.memory.dataRead _ (by have := j.isLt; omega)
  · intro j
    rw [baseReg]
    exact scheduleW ⟨j.val, by have := j.isLt; omega⟩
  · intro j k
    rw [src, baseReg, stack, BitVec.add_assoc, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply Nat.le_trans (by decide : 128 ≤ 640)
    apply caller_outside_delta (frame initial) geometry.frameValid
    intro inside
    let offset := 128 * i.val + (8 * j.val + k.val)
    have fits : offset < 128 * args.count.toNat := by
      dsimp [offset]
      have := j.isLt
      have := k.isLt
      omega
    have data := caller_region_contains_offset _ geometry.dataValid offset fits
    exact geometry.immutable _ (.inl data) (.inr inside)
  · intro j
    rw [hp, mem]
    exact site.memory.hashRead j
  · intro j
    rw [hp, mem]
    exact site.memory.hashWrite j
  · intro j
    rw [tp, mem]
    exact site.memory.tableRead j
  · intro j
    rw [tp, mem]
    exact site.memory.tableBytes j
  · intro p nearby
    rw [stack]
    apply caller_outside_delta (frame initial) geometry.frameValid
    intro work
    rw [hp] at nearby
    exact geometry.hashStack p ⟨hits _ geometry.hashValid p nearby, work⟩
  · intro p nearby
    rw [stack]
    apply caller_outside_delta (frame initial) geometry.frameValid
    intro work
    rw [tp] at nearby
    exact geometry.immutable p (.inr (.inr (.inr (.inl (hits _ geometry.constantsValid p nearby))))) (.inr work)
  · have block : (argumentBlocks args).get i =
        Crypto.Reference.SHA512Digest.blockAt args.data.toArray (128 * i.val) := by
      simp [argumentBlocks, readBlocks, List.get_eq_getElem]
    rw [block]
    apply Vector.ext
    intro j bound
    change (Vector.ofFn (fun k : Fin 16 => inputWords t k.val))[j] = _
    rw [Vector.getElem_ofFn, inputWords, src, mem, Crypto.SHA512Block.wellOrderedBytes, ← inputOctets]
    apply blockWords
    · simpa using capacity
    · intro k within
      let byte : Fin (128 * args.count.toNat) := ⟨128 * i.val + k, by omega⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, site.memory.dataBytes byte, UInt8.ofBitVec_toBitVec]
      symm
      exact getElem!_pos args.data.toArray byte.val (by simpa using byte.isLt)

theorem firstOperand {initial s : Arm64.State} {args : Arguments}
    (geometry : EntryMemory (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial))
    {i : Fin (argumentBlocks args).length} (site : BlockSite initial s args i.val) :
    BlockOperand s ((argumentBlocks args).get i) :=
  firstOperand_fromRanges (EntryRanges.ofAligned geometry) site

end Crypto.SHA512Blocks.ARM64
