import Proofs.Ed25519PublicKey.X86SHACompressorEpilogue
import Proofs.Ed25519PublicKey.X86SHACompressionData

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (enteredFrame pushedMemory savedBase frame_saved_memory frame_saved_outside store64_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (address_delta)

structure SHACompressorLink (s : Cpu) : Prop where
  data : OneBlockData s
  word : (blockReturning s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)

private theorem relativeDelta (a b c : Val) : a + b - (a + c) = b - c := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    a + b = b + a := BitVec.add_comm _ _
    _ = ((b - c) + c) + a := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
private theorem shaBlockLink_word (s prepared done exit : Cpu)
    (entryView : BlockEntryView s prepared)
    (progress : X86CompressorProgress prepared done)
    (stop : BlockStopView done exit)
    (hash : prepared.regs.get .rdi = s.regs.get .rsp + 72#64) :
    exit.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  let sp := s.regs.get .rsp
  have floor : prepared.regs.get .rsp = sp - 696#64 := by
    rw [entryView.stack, callerStack, BitVec.sub_sub]
    rfl
  have counter : frameCount prepared = sp - 56#64 := by
    unfold frameCount
    rw [floor]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stableCount : frameCount done = sp - 56#64 := by
    unfold frameCount
    rw [progress.stack]
    exact counter
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := sp + BitVec.ofNat 64 j.val
  have step : exit.mem.read p = done.mem.read p := by
    rw [show exit.mem = _ from stop.memory, show done.regs.get .rsp + 640#64 = _ from stableCount]
    apply store64_outside
    change 8 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 56#64)).toNat
    rw [BitVec.sub_eq_add_neg sp, relativeDelta]
    exact (show ∀ j : Fin 8, 8 ≤ (BitVec.ofNat 64 j.val - (-56#64)).toNat by decide +kernel) j
  have held : (byteView done.mem).cells p = (byteView prepared.mem).cells p := by
    apply progress.outside p
    · change 640 ≤ (sp + BitVec.ofNat 64 j.val - prepared.regs.get .rsp).toNat
      rw [floor, BitVec.sub_eq_add_neg sp, relativeDelta]
      exact (show ∀ j : Fin 8, 640 ≤ (BitVec.ofNat 64 j.val - (-696#64)).toNat by decide +kernel) j
    · change 64 ≤ (sp + BitVec.ofNat 64 j.val - hashAddress prepared).toNat
      rw [hashAddress, hash, relativeDelta]
      exact (show ∀ j : Fin 8, 64 ≤ (BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j
  have before : prepared.mem.read p = s.mem.read p := by
    rw [show prepared.mem = _ from entryView.memory,
      show callerStack s 648#64 + 640#64 = sp - 56#64 from
        (congrArg (· + 640#64) entryView.stack).symm.trans counter, store64_outside]
    · rw [← frame_saved_memory .entry s]
      apply frame_saved_outside
      change 48 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 48#64)).toNat
      rw [BitVec.sub_eq_add_neg sp, relativeDelta]
      exact (show ∀ j : Fin 8, 48 ≤ (BitVec.ofNat 64 j.val - (-48#64)).toNat by decide +kernel) j
    · change 8 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 56#64)).toNat
      rw [BitVec.sub_eq_add_neg sp, relativeDelta]
      exact (show ∀ j : Fin 8, 8 ≤ (BitVec.ofNat 64 j.val - (-56#64)).toNat by decide +kernel) j
  exact (congrArg (fun b : BitVec 8 => some (none, b)) step).trans
    (held.trans (congrArg (fun b : BitVec 8 => some (none, b)) before))

set_option maxRecDepth 8192 in
private theorem shaBlock_layout (s prepared done : Cpu) (entry : BlockEntryView s prepared)
    (progress : X86CompressorProgress prepared done) :
    prepared.regs.get .rsp = s.regs.get .rsp - 696#64 ∧
      frameCount prepared = s.regs.get .rsp - 56#64 ∧ frameCount done = s.regs.get .rsp - 56#64 := by
  have floor : prepared.regs.get .rsp = s.regs.get .rsp - 696#64 := by
    rw [entry.stack, callerStack, BitVec.sub_sub]
    rfl
  have counter : frameCount prepared = s.regs.get .rsp - 56#64 := by
    unfold frameCount
    rw [floor]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨floor, counter, by unfold frameCount; rw [progress.stack]; exact counter⟩

private theorem shaBlock_noCountOverlap (s prepared : Cpu)
    (hash : prepared.regs.get .rdi = s.regs.get .rsp + 72#64)
    (counter : frameCount prepared = s.regs.get .rsp - 56#64) (j : Fin 8) :
    64 ≤ (frameCount prepared + BitVec.ofNat 64 j.val - hashAddress prepared).toNat := by
  rw [counter, hashAddress, hash, show s.regs.get .rsp - 56#64 = s.regs.get .rsp + (-56#64)
    from BitVec.sub_eq_add_neg _ _, BitVec.add_assoc, relativeDelta]
  exact (show ∀ j : Fin 8, 64 ≤ ((-56#64) + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

private theorem shaBlock_noDigestOverlap (s prepared done : Cpu)
    (hash : prepared.regs.get .rdi = s.regs.get .rsp + 72#64)
    (counter : frameCount done = s.regs.get .rsp - 56#64) (i j : Fin 8) :
    8 ≤ (digestWordAddress prepared i.val + BitVec.ofNat 64 j.val - frameCount done).toNat := by
  rw [digestWordAddress, hashAddress, hash, counter, BitVec.sub_eq_add_neg (s.regs.get .rsp),
    BitVec.add_assoc, BitVec.add_assoc, relativeDelta]
  exact (show ∀ i j : Fin 8, 8 ≤
    (72#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - (-56#64)).toNat by decide +kernel) i j

private theorem shaBlock_linkCanonical (s exit : Cpu)
    (stack : exit.regs.get .rsp = s.regs.get .rsp - 696#64)
    (word : exit.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    canonical (exit.mem.readSize .q (exit.regs.get .rsp + 648#64 + 48#64)) = true := by
  rw [stack, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, BitVec.add_assoc,
    show (-696#64) + (648#64 + 48#64) = 0#64 from rfl, BitVec.add_zero, word]
  exact link

set_option maxRecDepth 8192 in
private theorem blockEntryData (s : Cpu) (count : s.regs.get .rdx = 1#64) (live : s.ms = none)
    (input : CompressionInput (blockPrepared s))
    (hash : (blockPrepared s).regs.get .rdi = s.regs.get .rsp + 72#64) :
    X86CompressorProgress (blockPrepared s) (blockCompressed s) ∧
      BlockStopView (blockCompressed s) (blockReturning s) ∧
      (∀ j : Fin 8, 64 ≤ (frameCount (blockPrepared s) + BitVec.ofNat 64 j.val - hashAddress (blockPrepared s)).toNat) := by
  have entry := blockPrepared_effect s count live
  have progress : X86CompressorProgress (blockPrepared s) (blockCompressed s) := compressorDigest_progress (blockPrepared s) input
  have layout := shaBlock_layout s (blockPrepared s) (blockCompressed s) entry progress
  have avoids := shaBlock_noCountOverlap s (blockPrepared s) hash layout.2.1
  exact ⟨progress, blockStop_effect _ progress.live (compressedCountOf s count live input avoids), avoids⟩

set_option maxRecDepth 8192 in
theorem shaCompressorLink_fromMemory (s : Cpu) (count : s.regs.get .rdx = 1#64) (live : s.ms = none)
    (input : CompressionInput (blockPrepared s))
    (hash : (blockPrepared s).regs.get .rdi = s.regs.get .rsp + 72#64)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) : SHACompressorLink s := by
  have entry := blockPrepared_effect s count live
  obtain ⟨progress, stop, avoids⟩ := blockEntryData s count live input hash
  have layout := shaBlock_layout s (blockPrepared s) (blockCompressed s) entry progress
  have stack := stop.stack.trans (progress.stack.trans layout.1)
  have word := shaBlockLink_word s (blockPrepared s) (blockCompressed s) (blockReturning s) entry progress stop hash
  exact ⟨⟨count, live, input, avoids, shaBlock_noDigestOverlap s (blockPrepared s) (blockCompressed s) hash layout.2.2,
    shaBlock_linkCanonical s (blockReturning s) stack word link⟩, word⟩

end Crypto.Ed25519.PublicKey.X86_64
