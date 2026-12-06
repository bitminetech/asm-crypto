import Proofs.SHA512OneShot.ARM64CallerCompressorMemory
import Proofs.SHA512OneShot.MemoryOctets

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta address_reconstruct)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.SHA512Block.ARM64 (CompressionInput hashAddress initialBlock inputWords)
open Crypto.SHA512Block.RISCV64 (wordOffset inputBytes messageWord)

abbrev Invocation.scheduleRegion {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.frame 0 640

abbrev Invocation.hashRegion {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.frame 736 64

abbrev Invocation.tableRegion {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.image 1552 640

private theorem hits (r : Region) (valid : r.Valid) (p : Word)
    (relative : (p - r.base).toNat < r.bytes) : r.Contains p := by
  have found := caller_region_contains_offset r valid _ relative
  rw [address_reconstruct] at found
  exact found

private theorem scheduleApart {base : Word} {call : Invocation base} (p : Word)
    (outside : ¬call.scheduleRegion.Contains p) :
    640 ≤ (p - call.memory.frame.base).toNat := by
  have result := caller_outside_delta call.scheduleRegion
    (regionSlice_valid _ 0 640 call.caller.memory.frameValid (by change 0 + 640 ≤ 1040; decide)) p outside
  simpa only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using result

private theorem payloadApart {base : Word} (call : Invocation base) (offset : Nat)
    (hi : offset < call.message.bytes.size) :
    640 ≤ (((call.memory.payload call.message).base + BitVec.ofNat 64 offset) - call.memory.frame.base).toNat := by
  have input := call.caller.memory.payload_inside
    (caller_region_contains_offset _ call.caller.memory.payload_valid offset hi)
  exact scheduleApart _ (fun stack => call.caller.memory.frameInput _ ⟨
    regionSlice_inside _ 0 640 call.caller.memory.frameValid (by change 0 + 640 ≤ 1040; decide) _ stack, input⟩)

structure BlockSiteAt {base : Word} (call : Invocation base) (i : Fin (messageBlocks call.message.bytes.data).length)
    (s : Arm64.State) : Prop where
  pc : s.pc = base + 632#64
  stack : s.sp = call.memory.frame.base
  hash : hashAddress s = call.hashRegion.base
  source : s.readReg64 .x1 = (call.memory.payload call.message).base + BitVec.ofNat 64 (128 * i.val)
  memory : CompressorMemory call s.mem

set_option maxRecDepth 8192 in
theorem blockOperandFromSite {base : Word} {call : Invocation base}
    {i : Fin (messageBlocks call.message.bytes.data).length} {s : Arm64.State}
    (site : BlockSiteAt call i s) :
    BlockOperand s ((messageBlocks call.message.bytes.data).get i) := by
  let t := runDecoded blockSetup s
  have setup := blockSetup_effect s
  have stack : t.sp = call.memory.frame.base := site.stack
  have hp : hashAddress t = call.hashRegion.base := by
    have same : hashAddress t = hashAddress s := by rw [show t = _ from setup]; rfl
    exact same.trans site.hash
  have tp : t.pc + 912#64 = call.tableRegion.base := by
    have pos : t.pc = s.pc + 8#64 := by rw [show t = _ from setup]; rfl
    rw [pos, site.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have src : t.readReg64 .x1 = (call.memory.payload call.message).base + BitVec.ofNat 64 (128 * i.val) := by
    have same : t.readReg64 .x1 = s.readReg64 .x1 := by rw [show t = _ from setup]; rfl
    exact same.trans site.source
  have mem : t.mem = s.mem := by rw [show t = _ from setup]; rfl
  have baseReg : t.readReg64 .x4 = t.sp := by rw [show t = _ from setup]; rfl
  have counter : t.readReg64 .x15 = 16#64 := by rw [show t = _ from setup]; rfl
  have capacity : 128 * i.val + 128 ≤ call.message.bytes.size := by
    have incl : i.val < call.message.bytes.size / 128 := by
      simpa only [messageBlocks_length] using i.isLt
    omega
  have scheduleR (j : Fin 80) : t.mem.canRead (t.sp + wordOffset j.val) 8 = true := by
    rw [mem, stack]
    exact site.memory.frameRead _ (by have := j.isLt; omega)
  have scheduleW (j : Fin 80) : t.mem.canWrite (t.sp + wordOffset j.val) 8 = true := by
    rw [mem, stack]
    exact site.memory.frameWrite _ (by have := j.isLt; omega)
  have hashValid := regionSlice_valid _ 736 64 call.caller.memory.frameValid (by change 736 + 64 ≤ 1040; decide)
  have tableValid := regionSlice_valid _ 1552 640 call.caller.memory.imageValid (by change 1552 + 640 ≤ 2256; decide)
  refine ⟨⟨⟨counter, ?_, ?_, ?_⟩, baseReg, scheduleR, scheduleW, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [src, mem, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact site.memory.payloadRead _ (by have := j.isLt; omega)
  · intro j
    rw [baseReg]
    exact scheduleW ⟨j.val, by have := j.isLt; omega⟩
  · intro j k
    rw [src, baseReg, stack, BitVec.add_assoc, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have bound := payloadApart call (128 * i.val + (8 * j.val + k.val)) (by
      have := j.isLt
      have := k.isLt
      omega)
    omega
  · intro j
    rw [hp, mem]
    change s.mem.canRead (call.memory.frame.base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (8 * j.val)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact site.memory.frameRead _ (by have := j.isLt; omega)
  · intro j
    rw [hp, mem]
    change s.mem.canWrite (call.memory.frame.base + BitVec.ofNat 64 736 + BitVec.ofNat 64 (8 * j.val)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact site.memory.frameWrite _ (by have := j.isLt; omega)
  · intro j
    rw [tp, mem]
    exact site.memory.tableRead j
  · intro j
    rw [tp, mem]
    exact site.memory.constants j
  · intro p nearby
    rw [stack]
    apply scheduleApart (call := call)
    intro work
    rw [hp] at nearby
    exact regionSlices_disjoint _ 0 640 736 64 call.caller.memory.frameValid (by decide) (by change 736 + 64 ≤ 1040; decide)
      p ⟨work, hits _ hashValid _ nearby⟩
  · intro p nearby
    rw [stack]
    apply scheduleApart (call := call)
    intro work
    rw [tp] at nearby
    exact call.caller.memory.frameImage p ⟨
      regionSlice_inside _ 0 640 call.caller.memory.frameValid (by change 0 + 640 ≤ 1040; decide) _ work,
      regionSlice_inside _ 1552 640 call.caller.memory.imageValid (by change 1552 + 640 ≤ 2256; decide) _ (hits _ tableValid _ nearby)⟩
  · apply Vector.ext
    intro j bound
    change (Vector.ofFn (fun k : Fin 16 => inputWords t k.val))[j] = _
    rw [Vector.getElem_ofFn, inputWords, src, mem, Crypto.SHA512Block.wellOrderedBytes, ← inputOctets]
    exact Crypto.SHA512OneShot.RISCV64.messageWords _ _ _ site.memory.payloadBytes i ⟨j, bound⟩

end Crypto.SHA512OneShot.ARM64
