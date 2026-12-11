import Proofs.SHA512Update.RISCV64CompressorAdmission

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64 (Subcall returned addresses)
open Crypto.SHA512Blocks (Addresses)
open Crypto.SHA512Blocks.RISCV64.Caller
  (fullBuffersImage fullBuffersCode fullBuffersCheck fullBuffersDecode bufferEffect
   directCallImage directCallCode directCall_checked directCall_decode storeCount pointCount countDispatch)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText forwardEven segmentFromLoadedText borrowedSegment_observed)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)

structure DirectSite (base : Addr) (s phase : CPU) (message : Crypto.Reference.ByteList) (start : Nat) : Prop where
  pc : phase.pc = base + 144#64
  stack : phase.reg 2#5 = s.reg 2#5 - 112#64
  context : phase.reg 8#5 = s.reg 10#5
  source : phase.reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 (message.offset + start)
  align : (phase.reg 9#5).toNat % 8 = 0
  active : phase.reg 12#5 ≠ 0#64
  fit : start + 128 * (phase.reg 12#5).toNat ≤ message.bytes.size

private theorem direct_footprint (s : CPU) :
    dataEvents directCallCode s = [.write (s.reg 2#5 + 104#64) .double] := by
  simp (config := {decide := true}) [dataEvents, directCallCode, storeCount, pointCount, countDispatch,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
theorem CallerMemory.direct_admission {base s phase message extent index events}
    (c : CallerMemory base s message extent) (g : DirectSite base s phase message index)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events phase) :
    DirectPlacement phase := by
  let mid := directPrepared phase
  let core := directTarget phase
  let n := (phase.reg 12#5).toNat
  have even : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have text := c.updateCode.native path
  have split : update.take 50 ++ fullBuffersImage ++ update.drop 54 = update := by decide +kernel
  have prepare : SegmentAccess fullBuffersImage fullBuffersCode phase mid :=
    segmentFromLoadedText base (update.take 50) fullBuffersImage (update.drop 54) fullBuffersCode
      g.pc (g.pc.symm ▸ forwardEven base 144 even (by decide))
      (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have prepared := bufferEffect phase
  have midPC : mid.pc = base + 154#64 := by
    rw [show mid.pc = _ from prepared.1, g.pc, BitVec.add_assoc]
    rfl
  have countBase : mid.reg 2#5 + 104#64 = (stackRegion s).base + BitVec.ofNat 64 856 := by
    rw [show mid.reg 2#5 = _ from prepared.2.1, g.stack]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have fitsCount : 856 + 8 ≤ (stackRegion s).bytes := by change 864 ≤ 864; decide
  have grant : (Access.write (mid.reg 2#5 + 104#64) .double).permitted mid.mem = true ∧
      RAMWindow (mid.reg 2#5 + 104#64) 8 := by
    rw [countBase]
    refine ⟨?_, c.stackRAM.offset fitsCount (by decide)⟩
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · change (s.reg 2#5 - 864#64 + 856#64).toNat % 8 = 0
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      have := c.stackAligned
      change ((2^64 - 864 + (s.reg 2#5).toNat) % 2^64 + 856) % 2^64 % 8 = 0
      omega
    · rw [show mid.mem = _ from prepared.2.2.2.2.2]
      change phase.mem.allPerm (fun p => p.w && !p.x) _ _ = true
      rw [allPerm_eq_of_perm path.permissions]
      exact caller_region_write _ _ c.stack_valid c.stackWrite 856 8 fitsCount
  have used (a : Access) (h : a ∈ dataEvents directCallCode mid) :
      a.permitted mid.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [direct_footprint, List.mem_singleton] at h
    subst a
    exact grant
  have directSplit : update.take 54 ++ directCallImage ++ update.drop 57 = update := by decide +kernel
  have midText := text.segment prepare fullBuffersCheck.1 rfl
  have jump : SegmentAccess directCallImage directCallCode mid core :=
    segmentFromLoadedText base (update.take 54) directCallImage (update.drop 57) directCallCode
      midPC (midPC.symm ▸ forwardEven base 154 even (by decide))
      (by rw [directSplit]; exact midText.loaded) (byteLength update + 2) midText.ram midText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (used a h).1) (fun a h => (used a h).2)
  have first := borrowedSegment_observed prepare fullBuffersCheck.1 fullBuffersCheck.2 fullBuffersDecode
    (c.permissions.preserved path.permissions)
  have second := borrowedSegment_observed jump directCall_checked.1 directCall_checked.2 directCall_decode
    ((c.permissions.preserved path.permissions).preserved first.permissions)
  have reach := path.append (first.append second)
  have info := direct_entry g.pc
  let src := regionSlice (descriptorRegion s extent) (message.offset + index) (128 * n)
  have srcBase : core.reg 11#5 = src.base := info.data.trans g.source
  have srcFits : message.offset + index + 128 * n ≤ extent := by
    have h := g.fit
    change index + 128 * n ≤ message.bytes.size at h
    have f := c.layout.2.2.1
    have extra := c.layout.2.2.2
    have alloc := c.fits
    omega
  have srcRegion : (addresses core).dataRegion (phase.reg 12#5) = src :=
    congrArg (fun address => Crypto.Baseline.Region.mk address (128 * n)) srcBase
  have srcIn {p : Addr} (h : src.Contains p) : (descriptorRegion s extent).Contains p :=
    regionSlice_inside _ _ _ c.descriptor_valid srcFits p h
  have spec : CompressorSite base s core (phase.reg 12#5) := by
    refine ⟨info.target, info.stack.trans g.stack, info.context.trans g.context,
      info.countPointer.trans (congrArg (· + 104#64) info.stack).symm, info.count,
      info.ret.symm ▸ forwardEven base 162 even (by decide), ?_, info.data.symm ▸ g.align, ?_, ?_, ?_⟩
    · rw [srcBase]
      have positive : 0 < n := Nat.pos_of_ne_zero (fun h => g.active (BitVec.eq_of_toNat_eq h))
      exact c.descriptorRAM.offset srcFits (by omega)
    · intro j hj
      rw [srcBase]
      exact c.descriptorRead _ (srcIn (caller_region_contains_offset _
        (regionSlice_valid _ _ _ c.descriptor_valid srcFits) j hj))
    · intro p ⟨a, b⟩
      exact c.contextDescriptor p ⟨regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p b,
        srcIn (srcRegion ▸ a)⟩
    · intro p ⟨a, b⟩
      exact c.stackDescriptor p ⟨b, srcIn (srcRegion ▸ a)⟩
  exact ⟨prepare, jump, c.compressor_admission spec reach⟩

end Crypto.SHA512Update.RISCV64
