import Proofs.SHA512OneShot.X86CallerBlockStart
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.X86_64 (hashAddress initialBlock initialWords digestWordAddress frameCount)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

structure BlockSiteAt (base : Val) (s : Cpu) (m : ByteList) (i : Fin (messageBlocks m.bytes.data).length) (t : Cpu) : Prop where
  pc : t.rip = base + 706#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 1032#64
  hash : t.regs.get .rdi = s.regs.get .rsp - 264#64
  source : t.regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 m.offset + BitVec.ofNat 64 (128 * i.val)
  live : t.ms = none
  outside : ∀ p, 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat → t.mem.read p = s.mem.read p

private theorem hits (r : Region) (valid : r.Valid) (p : Val)
    (relative : (p - r.base).toNat < r.bytes) : r.Contains p := by
  have found := caller_region_contains_offset r valid _ relative
  rw [address_reconstruct] at found
  exact found

private theorem memoryWord {a b : Mem} {p : Val}
    (bytes : ∀ j : Fin 8, a.read (p + BitVec.ofNat 64 j.val) = b.read (p + BitVec.ofNat 64 j.val)) :
    a.readSize .q p = b.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  exact read64_eq_of_cells _ (fun j => congrArg (fun byte => some (none, byte)) (bytes j))

set_option maxRecDepth 8192 in
theorem blockOperandFromMemory {base : Val} {s t : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (block : Crypto.Reference.SHA512Block.Block)
    (pcHere : t.rip = base + 706#64) (stack : t.regs.get .rsp = s.regs.get .rsp - 1032#64)
    (context : t.regs.get .rdi = s.regs.get .rsp - 264#64) (live : t.ms = none)
    (outside : ∀ p, 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat → t.mem.read p = s.mem.read p)
    (inputApart : ∀ j : Fin 16, ∀ k : Fin 8, 128 ≤
      (t.regs.get .rsi + wordOffset j.val + BitVec.ofNat 64 k.val - t.regs.get .rsp).toNat)
    (read : blockFromBytes (byteView t.mem) (t.regs.get .rsi) = block) : BlockOperand t block := by
  let prep := preparedBlock t
  let root := (callMemory base s extent).frame
  let work := regionSlice root 0 640
  let hash := regionSlice root 768 64
  let spill := regionSlice root 640 8
  let table := regionSlice (callMemory base s extent).image 1808 640
  have step := setup_effect t live
  have pc : prep.rip = base + 708#64 := by
    rw [show prep = _ from step, pcHere, BitVec.add_assoc]
    rfl
  have sp : prep.regs.get .rsp = work.base := by
    rw [show prep = _ from step, Regs.get_set_ne _ _ _ _ (by decide), stack]
    change s.regs.get .rsp - 1032#64 = s.regs.get .rsp - 1032#64 + 0#64
    rw [BitVec.add_zero]
  have hp : hashAddress prep = hash.base := by
    unfold hashAddress
    rw [show prep = _ from step, Regs.get_set_ne _ _ _ _ (by decide), context]
    change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have count : frameCount prep = spill.base := by
    rw [frameCount, sp]
    change root.base + 0#64 + 640#64 = root.base + 640#64
    rw [BitVec.add_assoc]
    rfl
  have tablePtr : prep.rip + 1100#64 = table.base := by rw [pc, BitVec.add_assoc]; rfl
  have src : prep.regs.get .rsi = t.regs.get .rsi := by
    rw [show prep = _ from step, Regs.get_set_ne _ _ _ _ (by decide)]
  have sameStack : prep.regs.get .rsp = t.regs.get .rsp := by
    rw [show prep = _ from step, Regs.get_set_ne _ _ _ _ (by decide)]
  have memory : prep.mem = t.mem := by rw [show prep = _ from step]
  have inImage (offset : Nat) (fit : offset < 2512) : canonical (base + BitVec.ofNat 64 offset) = true :=
    call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ fit))))
  have workFit : 0 + 640 ≤ root.bytes := by change 0 + 640 ≤ 1032; decide
  have hashFit : 768 + 64 ≤ root.bytes := by change 768 + 64 ≤ 1032; decide
  have spillFit : 640 + 8 ≤ root.bytes := by change 640 + 8 ≤ 1032; decide
  have tableFit : 1808 + 640 ≤ (callMemory base s extent).image.bytes := by change 1808 + 640 ≤ 2512; decide
  have workValid := regionSlice_valid root 0 640 call.memory.frameValid workFit
  have hashValid := regionSlice_valid root 768 64 call.memory.frameValid hashFit
  have spillValid := regionSlice_valid root 640 8 call.memory.frameValid spillFit
  have tableValid := regionSlice_valid _ 1808 640 call.memory.imageValid tableFit
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [step]; exact live
  · rw [step, Regs.get_set_same]; rfl
  · rw [pc]; exact inImage 708 (by decide)
  · intro j k
    rw [src, sameStack]
    exact inputApart j k
  · rw [pc, BitVec.add_assoc]; exact inImage 728 (by decide)
  · rw [pc, BitVec.add_assoc]; exact inImage 851 (by decide)
  · intro p relative
    rw [sp]
    apply caller_outside_delta work workValid p
    intro contained
    rw [hp] at relative
    exact regionSlices_disjoint root 0 640 768 64 call.memory.frameValid (by decide) hashFit
      p ⟨contained, hits hash hashValid p relative⟩
  · intro p relative
    rw [sp]
    apply caller_outside_delta work workValid p
    intro contained
    rw [tablePtr] at relative
    exact call.memory.frameImage p ⟨regionSlice_inside root 0 640 call.memory.frameValid workFit _ contained,
      regionSlice_inside _ 1808 640 call.memory.imageValid tableFit _ (hits table tableValid p relative)⟩
  · intro j
    rw [tablePtr, wordOffset, memory, ← call.image.constants j]
    apply memoryWord
    intro k
    apply outside
    apply call.memory.frame_outside
    right
    right
    change (callMemory base s extent).image.Contains
      (base + BitVec.ofNat 64 1808 + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 k.val)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _
      (by change 1808 + (8 * j.val + k.val) < 2512; have := j.isLt; have := k.isLt; omega)
  · change blockFromBytes (byteView prep.mem) (prep.regs.get .rsi) = block
    rw [memory, src]
    exact read
  · intro j
    rw [count, hp]
    apply caller_outside_delta hash hashValid _
    exact fun apart => regionSlices_disjoint root 640 8 768 64 call.memory.frameValid (by decide) hashFit _
      ⟨caller_region_contains_offset spill spillValid _ j.isLt, apart⟩
  · intro j k
    rw [digestWordAddress, count, hp, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta spill spillValid _
    exact fun apart => regionSlices_disjoint root 640 8 768 64 call.memory.frameValid (by decide) hashFit _
      ⟨apart, caller_region_contains_offset hash hashValid _ (by
        change 8 * j.val + k.val < 64
        have := j.isLt
        have := k.isLt
        omega)⟩
  · rw [pcHere]; exact inImage 706 (by decide)

set_option maxRecDepth 8192 in
theorem blockOperandFromSite {base : Val} {s t : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) {i : Fin (messageBlocks m.bytes.data).length}
    (site : BlockSiteAt base s m i t) : BlockOperand t ((messageBlocks m.bytes.data).get i) := by
  let root := (callMemory base s extent).frame
  let work := regionSlice root 0 640
  let payload := (callMemory base s extent).payload m
  have src : t.regs.get .rsi = payload.base + BitVec.ofNat 64 (128 * i.val) := site.source
  apply blockOperandFromMemory call _ site.pc site.stack site.hash site.live site.outside
  · intro j k
    have stack : t.regs.get .rsp = work.base := by
      rw [site.stack]
      change s.regs.get .rsp - 1032#64 = s.regs.get .rsp - 1032#64 + 0#64
      rw [BitVec.add_zero]
    rw [src, stack, BitVec.add_assoc, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have limit : 128 * i.val + 128 ≤ m.bytes.size := by
      have inside : i.val < m.bytes.size / 128 := by simpa only [messageBlocks_length] using i.isLt
      omega
    have within : 128 * i.val + (8 * j.val + k.val) < payload.bytes := by
      change 128 * i.val + (8 * j.val + k.val) < m.bytes.size
      have := j.isLt
      have := k.isLt
      omega
    have workFit : 0 + 640 ≤ root.bytes := by change 0 + 640 ≤ 1032; decide
    have workValid := regionSlice_valid root 0 640 call.memory.frameValid workFit
    have input := call.memory.payload_inside
      (caller_region_contains_offset payload call.memory.payload_valid _ within)
    have apart := caller_outside_delta work workValid _ (fun w => call.memory.frameInput _ ⟨
      regionSlice_inside root 0 640 call.memory.frameValid workFit _ w, input⟩)
    change 640 ≤ _ at apart
    omega
  · have payloadBytes : Crypto.SHA512OneShot.RISCV64.MessageBytes (byteView t.mem) payload.base m.bytes.data := by
      intro j hj
      have loc := caller_region_contains_offset payload call.memory.payload_valid _ hj
      have held := site.outside _ (call.memory.frame_outside (.inl (call.memory.payload_inside loc)))
      change UInt8.ofBitVec (t.mem.read (payload.base + BitVec.ofNat 64 j)) = _
      rw [held]
      change UInt8.ofBitVec ((byteView s.mem).read8
        (s.regs.get .rdi + BitVec.ofNat 64 m.offset + BitVec.ofNat 64 j)) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, call.input.bytes ⟨j, hj⟩]
      exact getElem!_pos m.bytes j hj
    apply Vector.ext
    intro j bound
    rw [blockFromBytes, Vector.getElem_ofFn, src, Crypto.SHA512Block.wellOrderedBytes, ← inputOctets]
    exact Crypto.SHA512OneShot.RISCV64.messageWords _ _ _ payloadBytes i ⟨j, bound⟩

end Crypto.SHA512OneShot.X86_64
