import Proofs.SHA512Update.RISCV64RefillResult
import Proofs.SHA512Update.RISCV64FullRefill
import Proofs.SHA512Update.RISCV64CompressorAdmission

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64 (Subcall addresses returned localBase outsideFrame)
open Crypto.SHA512Blocks.RISCV64.Caller (storeCount pointCount countDispatch preservesOtherWord subcallKeepsOutside)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace forwardEven segmentFromLoadedText)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write caller_outside_delta)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)

private theorem bufferArgs_effect (s : CPU) :
    let t := execute bufferArgs s
    t.pc = s.pc + 8#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [bufferArgs, Crypto.SHA512Block.RISCV64.scalar, execute, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem CallerMemory.buffer_admission {base s phase message extent events}
    (c : CallerMemory base s message extent) (site : BufferSite)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events phase)
    (pc : phase.pc = base + BitVec.ofNat 64 site.offset)
    (ctx : phase.reg 8#5 = s.reg 10#5)
    (sp : phase.reg 2#5 = s.reg 2#5 - 112#64) :
    BufferPlacement site phase := by
  let mid := execute bufferArgs phase
  let core := site.enter phase
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have evenOffset : site.offset % 2 = 0 := by cases site <;> decide
  have text := c.updateCode.native path
  have prepSize : BitVec.ofNat 64 (byteLength (update.take site.parcel)) = BitVec.ofNat 64 site.offset := by
    cases site <;> decide +kernel
  have split : update.take site.parcel ++ site.argsImage ++ update.drop (site.parcel + 3) = update := by
    cases site <;> decide +kernel
  have args : SegmentAccess site.argsImage bufferArgs phase mid :=
    segmentFromLoadedText base (update.take site.parcel) site.argsImage (update.drop (site.parcel + 3))
      bufferArgs (pc.trans (congrArg (base + ·) prepSize.symm))
      (pc.symm ▸ forwardEven base site.offset evenBase evenOffset)
      (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by cases site <;> decide +kernel) (by cases site <;> unfold ChunkPacked <;> decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have midText := text.segment args site.args_checked.1 rfl
  have effect := bufferArgs_effect phase
  have midOffset : BitVec.ofNat 64 (byteLength (update.take (site.parcel + 3))) =
      BitVec.ofNat 64 site.offset + 8#64 := by cases site <;> decide +kernel
  have midPC : mid.pc = base + BitVec.ofNat 64 (byteLength (update.take (site.parcel + 3))) := by
    rw [show mid.pc = _ from effect.1, pc, BitVec.add_assoc, midOffset]
  have midEven : mid.pc.toNat % 2 = 0 :=
    midPC.symm ▸ forwardEven base _ evenBase (by cases site <;> decide +kernel)
  have slot : mid.reg 2#5 + 104#64 = (stackRegion s).base + BitVec.ofNat 64 856 := by
    rw [show mid.reg 2#5 = _ from effect.2.1, sp]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have fit : 856 + 8 ≤ (stackRegion s).bytes := by change 864 ≤ 864; decide
  have grant : (Access.write (mid.reg 2#5 + 104#64) .double).permitted mid.mem = true ∧
      RAMWindow (mid.reg 2#5 + 104#64) 8 := by
    rw [slot]
    refine ⟨?_, c.stackRAM.offset fit (by decide)⟩
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · change (s.reg 2#5 - 864#64 + 856#64).toNat % 8 = 0
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      have := c.stackAligned
      change ((2^64 - 864 + (s.reg 2#5).toNat) % 2^64 + 856) % 2^64 % 8 = 0
      omega
    · rw [show mid.mem = _ from effect.2.2]
      change phase.mem.allPerm (fun p => p.w && !p.x) _ _ = true
      rw [allPerm_eq_of_perm path.permissions]
      exact caller_region_write _ _ c.stack_valid c.stackWrite 856 8 fit
  have footprint : dataEvents site.callCode mid = [.write (mid.reg 2#5 + 104#64) .double] := by
    simp (config := {decide := true}) [dataEvents, BufferSite.callCode, storeCount, pointCount, countDispatch,
      Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]
  have used (a : Access) (h : a ∈ dataEvents site.callCode mid) :
      a.permitted mid.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [footprint, List.mem_singleton] at h
    subst a
    exact grant
  have callSplit : update.take (site.parcel + 3) ++ site.callImage ++ update.drop (site.parcel + 6) = update := by
    cases site <;> decide +kernel
  have call : SegmentAccess site.callImage site.callCode mid core :=
    segmentFromLoadedText base (update.take (site.parcel + 3)) site.callImage
      (update.drop (site.parcel + 6)) site.callCode midPC midEven
      (by rw [callSplit]; exact midText.loaded) (byteLength update + 2) midText.ram midText.exec
      (by cases site <;> decide +kernel) (by cases site <;> unfold ChunkPacked <;> decide +kernel)
      (fun a h => (used a h).1) (fun a h => (used a h).2)
  obtain ⟨_, toCore⟩ := BorrowedPhase.fromSeed (site.enter_borrowed args call)
    (c.permissions.preserved path.permissions)
  have info := site.enter_effect pc
  let source := regionSlice (contextRegion s) 72 128
  have src : core.reg 11#5 = source.base := info.data.trans (congrArg (· + 72#64) ctx)
  have srcFits : 72 + 128 ≤ (contextRegion s).bytes := by change 200 ≤ 200; decide
  have valid := regionSlice_valid _ _ _ c.context_valid srcFits
  have dataEq : (addresses core).dataRegion 1#64 = source :=
    congrArg (fun a : Addr => Crypto.Baseline.Region.mk a (128 * (1#64).toNat)) src
  have e : CompressorSite base s core 1#64 := by
    refine ⟨info.target, info.stack.trans sp, info.context.trans ctx,
      info.countPointer.trans (congrArg (· + 104#64) info.stack).symm, info.count,
      info.ret.symm ▸ forwardEven base _ evenBase (by cases site <;> decide), ?_, ?_, ?_, ?_, ?_⟩
    · rw [src]
      exact c.contextRAM.offset srcFits (by decide)
    · rw [info.data, ctx]
      exact aligned_add _ _ c.contextAligned (by decide)
    · intro j hj
      rw [src]
      exact c.contextRead _ (regionSlice_inside _ _ _ c.context_valid srcFits _
        (caller_region_contains_offset source valid j hj))
    · intro p ⟨data, hash⟩
      exact regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 72) srcFits p
        ⟨hash, (show source.Contains p from dataEq ▸ data)⟩
    · intro p ⟨data, frame⟩
      exact c.contextStack p ⟨regionSlice_inside _ _ _ c.context_valid srcFits p ((show source.Contains p from dataEq ▸ data)), frame⟩
  exact ⟨args, call, c.compressor_admission e (path.append toCore)⟩

attribute [local irreducible] returned in
theorem CallerMemory.buffer_preserves {base s phase message extent}
    (c : CallerMemory base s message extent) (site : BufferSite)
    (d : BufferPlacement site phase)
    (pc : phase.pc = base + BitVec.ofNat 64 site.offset)
    (ctx : phase.reg 8#5 = s.reg 10#5)
    (sp : phase.reg 2#5 = s.reg 2#5 - 112#64)
    (p : Addr)
    (noFrame : ¬ (regionSlice (stackRegion s) 0 752).Contains p)
    (noSlot : ¬ (regionSlice (stackRegion s) 856 8).Contains p)
    (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
    (returned (site.enter phase) 1).mem.cells p = phase.mem.cells p := by
  have e := site.enter_effect pc
  have frameBase : localBase (site.enter phase) = (regionSlice (stackRegion s) 0 752).base := by
    change (site.enter phase).reg 2#5 - 752#64 = s.reg 2#5 - 864#64 + 0#64
    rw [e.stack, sp, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have outFrame : outsideFrame (site.enter phase) p := by
    unfold outsideFrame
    rw [frameBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 752 ≤ 864; decide)) p noFrame
  have outHash : 64 ≤ (p - (site.enter phase).reg 10#5).toNat := by
    rw [e.context, ctx]
    have bound := caller_outside_delta _ (regionSlice_valid _ _ _ c.context_valid (by change 64 ≤ 200; decide)) p noHash
    simpa only [regionSlice, contextRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using bound
  have slot : phase.reg 2#5 + 104#64 = (regionSlice (stackRegion s) 856 8).base := by
    rw [sp]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have keep : (site.enter phase).mem.cells p = phase.mem.cells p := by
    rw [site.entry_memory, slot]
    exact preservesOtherWord _ _ _ _
      (caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 864 ≤ 864; decide)) p noSlot)
  exact (subcallKeepsOutside d.compressor p outFrame outHash).trans keep


end Crypto.SHA512Update.RISCV64
