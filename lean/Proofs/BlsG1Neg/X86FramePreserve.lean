import Proofs.BlsG1Neg.X86ChildSerial

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion written_cells_outside)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (byteView)

private theorem copy_outside (m : Mem) (src dst p : Val)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6))
    (outside : ¬(copyRegion dst 6).Contains p) :
    (byteView (Crypto.BlsG1Neg.X86_64.copiedMemory 6 m src dst)).cells p = (byteView m).cells p := by
  rw [Crypto.BlsG1Neg.X86_64.copied_words_memory 6 m src dst srcValid dstValid separate]
  exact written_cells_outside _ dstValid outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.prefixPreserves {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (p : Val) (outsideOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p)
    (outsideFrame : ¬(frameRegion c.cpu).Contains p) :
    (byteView (prepared c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  let s := c.cpu
  let d := c.yDomain
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (xSource s) (xDestination s)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (zSource s) (zDestination s)
  let m3 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 (ySource s) (stageAddress s)
  have outX : ¬(copyRegion (xDestination s) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 0
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using hit
  have outZ : ¬(copyRegion (zDestination s) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 2
    simpa [copyRegion, zDestination, xDestination, coordinateRegion, coordinate] using hit
  have outStage : ¬(copyRegion (stageAddress s) 6).Contains p := by
    intro hit
    apply outsideFrame
    apply frame_piece_inside s c.frameExtent 8 48 (by decide) (by decide) p
    simpa [stage_frame, copyRegion] using hit
  have outSaved : ¬(copyRegion (savedAddress s) 6).Contains p := by
    intro hit
    apply outsideFrame
    apply frame_piece_inside s c.frameExtent 64 48 (by decide) (by decide) p
    simpa [saved_frame, copyRegion] using hit
  have stage := copy_outside m2 (ySource s) (stageAddress s) p d.yValid d.stageValid d.yStage outStage
  have z := copy_outside m1 (zSource s) (zDestination s) p d.zSrcValid d.zDstValid d.zDisjoint outZ
  have x := copy_outside m0 (xSource s) (xDestination s) p d.xSrcValid d.xDstValid d.xDisjoint outX
  have saved : (byteView m0).cells p = (byteView s.mem).cells p := by
    have offset := caller_outside_delta _ d.savedValid p outSaved
    have eq : (pushed s).mem.read p = s.mem.read p :=
      Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p offset
    simp [m0, byteView, Arm64.Memory.ofFn, eq]
  have memory := prefix_memory s c.live
  have observed := congrArg (fun m => (byteView m).cells p) memory
  have first : (byteView (prepared s).mem).cells p = (byteView m3).cells p := by
    simpa only [m0, m1, m2, m3, xSource, xDestination, zSource, zDestination, ySource, stageAddress,
      BitVec.add_zero] using observed
  exact first.trans (stage.trans (z.trans (x.trans saved)))

set_option maxRecDepth 8192 in
theorem Invocation.childPreserves {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (p : Val) (outsideOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p)
    (outsideFrame : ¬(frameRegion c.cpu).Contains p) :
    (byteView (afterFp accelerated c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  let s := c.cpu
  have outputValid : (copyRegion (s.regs.get .rsi + 48#64) 6).Valid := by
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using
      Crypto.BlsG1Neg.ARM64.coordinate_valid c.destinationExtent 1
  have outY : ¬(copyRegion (s.regs.get .rsi + 48#64) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 1
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using hit
  have outLink : ¬(⟨linkAddress s, 8⟩ : Region).Contains p := by
    intro hit
    apply outsideFrame
    apply frame_piece_inside s c.frameExtent 0 8 (by decide) (by decide) p
    simpa [link_frame] using hit
  have child := c.childSerial.1
  have afterChild : (byteView (afterFp accelerated s).mem).cells p =
      (byteView (called accelerated s).mem).cells p := by
    rw [child]
    unfold Crypto.BlsFpNeg.X86_64.Standard.writeWords
    exact written_cells_outside _ outputValid outY
  have afterCall : (byteView (called accelerated s).mem).cells p = (byteView (prepared s).mem).cells p := by
    rw [call_effect accelerated base s c.pc c.live c.childCanonical]
    have slot : (prepared s).regs.get .rsp - 8#64 = linkAddress s := by
      rw [(prefix_public s c.live).2.2.1, BitVec.sub_sub]
      rfl
    rw [slot, Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (caller_outside_delta _ c.yDomain.linkValid p outLink)
  exact afterChild.trans (afterCall.trans (c.prefixPreserves p outsideOutput outsideFrame))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.prefixPreservesPushed {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (p : Val) (outsideOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p)
    (outStage : ¬(copyRegion (stageAddress c.cpu) 6).Contains p) :
    (byteView (prepared c.cpu).mem).cells p = (byteView (pushed c.cpu).mem).cells p := by
  let s := c.cpu
  let d := c.yDomain
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (xSource s) (xDestination s)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (zSource s) (zDestination s)
  let m3 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 (ySource s) (stageAddress s)
  have outX : ¬(copyRegion (xDestination s) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 0
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using hit
  have outZ : ¬(copyRegion (zDestination s) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 2
    simpa [copyRegion, zDestination, xDestination, coordinateRegion, coordinate] using hit
  have stage := copy_outside m2 (ySource s) (stageAddress s) p d.yValid d.stageValid d.yStage outStage
  have z := copy_outside m1 (zSource s) (zDestination s) p d.zSrcValid d.zDstValid d.zDisjoint outZ
  have x := copy_outside m0 (xSource s) (xDestination s) p d.xSrcValid d.xDstValid d.xDisjoint outX
  have memory := prefix_memory s c.live
  have observed := congrArg (fun m => (byteView m).cells p) memory
  have first : (byteView (prepared s).mem).cells p = (byteView m3).cells p := by
    simpa only [m0, m1, m2, m3, xSource, xDestination, zSource, zDestination, ySource, stageAddress,
      BitVec.add_zero] using observed
  exact first.trans (stage.trans (z.trans x))

set_option maxRecDepth 8192 in
theorem Invocation.childPreservesPushed {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (p : Val) (outsideOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (xDestination c.cpu)).Contains p)
    (outStage : ¬(copyRegion (stageAddress c.cpu) 6).Contains p)
    (outLink : ¬(⟨linkAddress c.cpu, 8⟩ : Region).Contains p) :
    (byteView (afterFp accelerated c.cpu).mem).cells p = (byteView (pushed c.cpu).mem).cells p := by
  let s := c.cpu
  have outputValid : (copyRegion (s.regs.get .rsi + 48#64) 6).Valid := by
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using
      Crypto.BlsG1Neg.ARM64.coordinate_valid c.destinationExtent 1
  have outY : ¬(copyRegion (s.regs.get .rsi + 48#64) 6).Contains p := by
    intro hit
    apply outsideOutput
    apply coordinate_inside c.destinationExtent 1
    simpa [copyRegion, xDestination, coordinateRegion, coordinate] using hit
  have child := c.childSerial.1
  have afterChild : (byteView (afterFp accelerated s).mem).cells p =
      (byteView (called accelerated s).mem).cells p := by
    rw [child]
    unfold Crypto.BlsFpNeg.X86_64.Standard.writeWords
    exact written_cells_outside _ outputValid outY
  have afterCall : (byteView (called accelerated s).mem).cells p = (byteView (prepared s).mem).cells p := by
    rw [call_effect accelerated base s c.pc c.live c.childCanonical]
    have slot : (prepared s).regs.get .rsp - 8#64 = linkAddress s := by
      rw [(prefix_public s c.live).2.2.1, BitVec.sub_sub]
      rfl
    rw [slot, Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (caller_outside_delta _ c.yDomain.linkValid p outLink)
  exact afterChild.trans (afterCall.trans (c.prefixPreservesPushed p outsideOutput outStage))

#print axioms Invocation.childPreservesPushed
#print axioms Invocation.prefixPreservesPushed
#print axioms Invocation.childPreserves
#print axioms Invocation.prefixPreserves
end Crypto.BlsG1Neg.X86Profiles
