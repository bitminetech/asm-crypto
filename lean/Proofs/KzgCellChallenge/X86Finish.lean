import Proofs.KzgCellChallenge.X86AfterHash
import Proofs.KzgCellChallenge.X86Return
import Proofs.KzgChallenge.X86Setup

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (word_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (HmacRoutine frame_epilogue_ready routineAddress returnCode restoredState
  restored_stack_and_link restored_register restored_live frame_saved_word savedBase savedOffset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Result {image : Image} {base : Val} (c : FullInvocation image base) (out : Cpu) : Prop where
  success : out.regs.get .rax = 0
  value : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.args.commitments c.args.entries
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : profilePlatform image out = profilePlatform image c.cpu
  frame : ∀ p, c.toInvocation.scope.protected p → ¬c.toInvocation.scope.exclusive p →
    out.mem.read p = c.cpu.mem.read p

structure Finish {image : Image} {base : Val} (c : FullInvocation image base)
    (before out : Cpu) (trace : List Event) : Prop where
  path : LinkedReplay (family image base) c.authority before trace out
  shape : trace = eventsFor (returnCode 8#64 4) before
  count : trace.length = 8
  result : Result c out

set_option maxHeartbeats 7000000 in
theorem finish {image : Image} {base : Val} {c : FullInvocation image base}
    {head sha edge body : List Event} {ready shaEntry hashed before : Cpu}
    {initial : List Event}
    (prior : LinkedReplay (family image base) c.authority c.cpu initial ready)
    {h : NativeHashLinked c.toInvocation ready shaEntry hashed head sha}
    {call : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h call edge body before) :
    ∃ out events, Finish c before out events := by
  let original := c.toInvocation
  have platform : profilePlatform image before = profilePlatform image c.cpu := by
    rw [d.outputState]
    exact (profile_platform image d.native.result.platform).trans ((profile_platform image d.linked.keeps_platform).trans
      (h.path.profile.trans (profile_platform image (h.branch.keeps_platform.trans prior.keeps_platform))))
  have df : before.flags.df = false :=
    (congrArg (fun x => x.1.2.2.2.2) platform).trans c.direction
  have currentShared (p : Val) (seen : c.toInvocation.scope.shared p) : before.mem.read p = c.cpu.mem.read p := by
    obtain ⟨r, member, present⟩ := seen
    have w : (c.args.work (c.cpu.regs.get .rdx)) ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive, resultRegion]
    have f : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive, resultRegion]
    have o : resultRegion c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive, resultRegion]
    have noWork : ¬((c.args.work (c.cpu.regs.get .rdx))).Contains p := fun hit => c.geometry.readWrite _ w _ member p ⟨hit, present⟩
    have noStack : ¬(frame c.cpu).Contains p := fun hit => c.geometry.readWrite _ f _ member p ⟨hit, present⟩
    have noOut : ¬(resultRegion c.cpu).Contains p := fun hit => c.geometry.readWrite _ o _ member p ⟨hit, present⟩
    exact (d.frame p noWork (fun hit => noStack (nested_inside original p hit)) noOut).trans
      (framed_safe original p noStack)
  have loaded : Crypto.X86_64.FieldReplay.loaded (chunks image) base before := by
    intro i within
    let region := codeRegion image base
    have m : region ∈ shared c.request (codeRegions image base c.cpu) := by simp [region, shared, codeRegions, executableRegions]
    have hp := caller_region_contains_offset region (c.geometry.valid _ (List.mem_append_left _ m)) i within
    exact (congrArg UInt8.ofBitVec (currentShared _ ⟨_, m, hp⟩)).trans (c.loaded i within)
  have linkageMem : before.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    apply word_frame
    intro i hi
    have m : returnSlot c.cpu ∈ shared c.request (codeRegions image base c.cpu) := by simp [shared, codeRegions, executableRegions]
    have valid := c.geometry.valid _ (List.mem_append_left _ m)
    exact currentShared _ ⟨_, m, caller_region_contains_offset (returnSlot c.cpu) valid i hi⟩
  have restoreTarget : before.regs.get .rsp + 56#64 = c.cpu.regs.get .rsp := by rw [d.stack, BitVec.sub_add_cancel]
  have can : canonical (before.mem.readSize .q (before.regs.get .rsp + 56#64)) = true := by
    rw [restoreTarget, linkageMem]
    exact c.returnCanonical
  obtain ⟨events, run, count, shape⟩ := return_path original before d.returned d.stack d.live df loaded
  have equivalent : X86.run (returnCode 8#64 4) before = restoredState before 8#64 4 := by
    simpa only [Crypto.Kzg.Challenge.X86_64.return_decoded] using
      Crypto.Kzg.Challenge.X86_64.exit_run before d.live can
  rw [equivalent] at run
  let out := restoredState before 8#64 4
  obtain ⟨sp, rip, memory⟩ := restored_stack_and_link before 8#64 4
  have frameEq : before.regs.get .rsp + 8#64 = savedBase c.cpu := by rw [d.stack]; change _ = c.cpu.regs.get .rsp - 48#64; bv_omega
  have restoredSP : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
    rw [sp, d.stack]
    bv_omega
  have restoredPC : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [rip, frameEq]
    change before.mem.readSize .q (c.cpu.regs.get .rsp - 48#64 + 48#64) = _
    rw [BitVec.sub_add_cancel, linkageMem]
  have saved (i : Fin 6) : out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    rw [restored_register, frameEq]
    have same : before.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
        (framed c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
      apply word_frame
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i + j)
      have f : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive, resultRegion]
      have valid := c.geometry.valid _ (List.mem_append_right _ f)
      have inside : (savedRegion c.cpu).Contains p := by
        have v : (savedRegion c.cpu).Valid := saved_slice c.cpu ▸ regionSlice_valid _ _ _ valid (by change _ ≤ 568; decide)
        exact caller_region_contains_offset _ v _ (by change savedOffset i + j < 48; unfold savedOffset; have := i.isLt; omega)
      have cell := regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) p (saved_slice c.cpu ▸ inside)
      have noHash : ¬(nestedStack c.cpu).Contains p := fun hit =>
        regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 568; decide) p
          ⟨hit, saved_slice c.cpu ▸ inside⟩
      exact d.frame p (fun hit => c.geometry.workStack p ⟨hit, cell⟩) noHash (fun hit => c.geometry.resultStack p ⟨hit, cell⟩)
    exact same.trans (frame_saved_word .key c.cpu i)
  have numeric : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.args.commitments c.args.entries := by
    rw [memory]
    exact d.value
  have status : before.regs.get .rax = 0 := by
    rw [d.outputState]
    exact d.native.result.status
  exact ⟨out, events, run, shape, count.trans (by decide +kernel),
    (Crypto.HMACSHA256.X86_64.restored_status before 8#64 4).trans status, numeric, restoredPC, restoredSP,
    (restored_live _ _ _).trans d.live, saved, (profile_platform image run.keeps_platform).trans platform,
    fun p protects exclusive => (congrArg (fun m => m.read p) memory).trans
      (currentShared p (protects.elim id fun h => (exclusive h).elim))⟩

end Crypto.Kzg.CellChallenge.X86_64
