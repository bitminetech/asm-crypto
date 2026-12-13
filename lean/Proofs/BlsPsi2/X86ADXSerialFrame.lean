import Proofs.BlsPsi2.X86ADXOuter

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXSerialFrame : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem selected_keeps {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (before : BeforeSelect c y s) (p : Val) (away : ¬(selectedDst c.cpu y).Contains p) :
    (byteView (selectedCPU y s).mem).cells p = (byteView s.mem).cells p := by
  have entry := select_entry before
  have args : (selectCPU y s).mem = s.mem := (select_arguments s y before.live).1.mem
  have eq := (select_stage before).2.memory
  have v := coordinate_valid c.pointValid (selectedCoordinate y)
  have distance := caller_outside_delta _ v p away
  have right := writeWords_outside (byteView (selectCPU y s).mem) ((selectedDst c.cpu y).base)
    (chosenWord (selectCPU y s) (finite c.cpu)) 12 p distance
  rw [entry.dst] at eq
  exact (congrArg (fun m : Arm64.Memory => m.cells p) eq).trans
    (right.trans (congrArg (fun m : Mem => (byteView m).cells p) args))

theorem normal_keeps {base : Val} {c : Invocation base} {s : Cpu}
    (endTail : NormalEnd c s) (p : Val) (away : ¬(temporary (pointArea c.cpu).base).Contains p) :
    (byteView (clearedStatus s).mem).cells p = (byteView s.mem).cells p := by
  have temp := coordinate_valid c.pointValid 2
  have loShape : lowZ c.cpu = Crypto.HMACSHA256.regionSlice (temporary (pointArea c.cpu).base) 0 48 := by
    unfold lowZ Crypto.HMACSHA256.regionSlice
    change (⟨(pointArea c.cpu).base+192#64,48⟩ : Region) = ⟨(pointArea c.cpu).base+192#64+0#64,48⟩
    rw [BitVec.add_zero]
  have hiShape : highZ c.cpu = Crypto.HMACSHA256.regionSlice (temporary (pointArea c.cpu).base) 48 48 := by
    unfold highZ Crypto.HMACSHA256.regionSlice
    change (⟨(pointArea c.cpu).base+240#64,48⟩ : Region) = ⟨(pointArea c.cpu).base+192#64+48#64,48⟩
    rw [BitVec.add_assoc]
    rfl
  have lowFit : 192+48 ≤ (pointArea c.cpu).bytes := by change 192+48 ≤ 288; decide
  have hiFit : 240+48 ≤ (pointArea c.cpu).bytes := by change 240+48 ≤ 288; decide
  have lowNo : ¬(lowZ c.cpu).Contains p :=
    fun h => away (regionSlice_inside _ 0 48 temp (by change 0+48 ≤ 96; decide) p (loShape ▸ h))
  have hiNo : ¬(highZ c.cpu).Contains p :=
    fun h => away (regionSlice_inside _ 48 48 temp (by change 48+48 ≤ 96; decide) p (hiShape ▸ h))
  have low := caller_outside_delta _ (regionSlice_valid _ _ _ c.pointValid lowFit) p lowNo
  have hi := caller_outside_delta _ (regionSlice_valid _ _ _ c.pointValid hiFit) p hiNo
  rw [endTail.high,writeWords_outside _ _ _ _ _ hi,endTail.low]
  exact writeWords_outside _ _ _ _ _ low

private theorem popAddr (s : Cpu) : (saved s).base = savedBase s := by
  change s.regs.get .rsp-1768#64+1720#64 = _
  unfold savedBase
  bv_omega

private theorem saves_valid {base : Val} (c : Invocation base) : (saved c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1720+48 ≤ 1768; decide)

private theorem saves_inside {base : Val} (c : Invocation base) (p : Val) (h : (saved c.cpu).Contains p) :
    (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1720+48 ≤ 1768; decide) p h

private theorem incoming_outside {base : Val} (c : Invocation base) (p : Val) (h : (incoming c.cpu).Contains p) :
    ¬(frame c.cpu).Contains p :=
  fun stack => c.separated p (.inr stack) (.inr (.inr h))

theorem selected_keeps_all {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) (p : Val) (pointAway : ¬(pointArea c.cpu).Contains p)
    (slots : ¬(callSlot c.cpu).Contains p) (affineAway : ¬(affineFrame c.cpu).Contains p)
    (scratchAway : ¬(scratch c.cpu).Contains p) (scaleAway : ¬(scaleFrame c.cpu).Contains p)
    (negAway : ¬(negFrame c.cpu).Contains p) :
    (byteView (normalInput base (scaledCPU base a)).mem).cells p =
      (byteView (capturedCPU c.cpu).mem).cells p := by
  let lift := fun w : BitVec 8 => (Arm64.Memory.ofFn (fun _ => w)).cells p
  have b := (affine_entry c).outsideCall p slots
  have d := affine_preserves r p affineAway scratchAway
  have e := o.scaleEntry.outside p slots
  have out : ¬(temporary (pointArea c.cpu).base).Contains p :=
    fun h => pointAway (coordinate_inside c.pointValid 2 p h)
  have f := scale_outside r o.scale p scaleAway out
  have sel (y : Bool) : ¬(selectedDst c.cpu y).Contains p :=
    fun h => pointAway (coordinate_inside c.pointValid _ p h)
  have g := selected_keeps o.chooseX p (sel false)
  have i := o.negEntry.outside p slots
  have j := o.neg.outside p out negAway
  have k : (byteView (normalInput base (scaledCPU base a)).mem).cells p =
      (byteView (negOutput base (scaledCPU base a)).mem).cells p :=
    selected_keeps o.chooseY p (sel true)
  exact k.trans ((congrArg lift j).trans ((congrArg lift i).trans
    (g.trans ((congrArg lift f).trans ((congrArg lift e).trans ((congrArg lift d).trans (congrArg lift b)))))))

theorem serial_keeps {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) (p : Val) (pointAway : ¬(pointArea c.cpu).Contains p)
    (slots : ¬(callSlot c.cpu).Contains p) (affineAway : ¬(affineFrame c.cpu).Contains p)
    (scratchAway : ¬(scratch c.cpu).Contains p) (scaleAway : ¬(scaleFrame c.cpu).Contains p)
    (negAway : ¬(negFrame c.cpu).Contains p) :
    (byteView (clearedStatus (normalInput base (scaledCPU base a))).mem).cells p =
      (byteView (capturedCPU c.cpu).mem).cells p :=
  (normal_keeps o.normal p (fun h => pointAway (coordinate_inside c.pointValid 2 p h))).trans
    (selected_keeps_all o p pointAway slots affineAway scratchAway scaleAway negAway)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 14000 in
theorem outer_words {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a} {events} {route}
    (o : Outer c a r events route) : StackWords c.cpu (clearedStatus (normalInput base (scaledCPU base a))) := by
  have cap : (capturedCPU c.cpu).mem = pushedMemory c.cpu 6 := (capture_effect c.cpu c.live).memory
  have keep (p : Val) (outside : ¬(frame c.cpu).Contains p) (point : ¬(pointArea c.cpu).Contains p) :=
    serial_keeps o p point (fun h => outside (callSlot_inside c p h))
      (fun h => outside (affine_spill_inside c p h)) (fun h => outside (scratch_inside c p h))
      (fun h => outside (scaleFrame_inside c p h)) (fun h => outside (neg_frame_inside c p h))
  constructor
  · simp only [byteView_read64]
    apply read64_eq_of_cells
    intro j
    let p := c.cpu.regs.get .rsp+BitVec.ofNat 64 j.val
    have here : (incoming c.cpu).Contains p := caller_region_contains_offset _ c.incomingValid j.val j.isLt
    have no := incoming_outside c p here
    have point : ¬(pointArea c.cpu).Contains p := fun h => c.separated p (.inl h) (.inr (.inr here))
    exact (keep p no point).trans (congrArg (fun w : BitVec 8 => some (none,w)) (capture_outside c p no))
  · intro i
    have orig := frame_saved_word .entry c.cpu i
    rw [frame_saved_memory,← cap,byteView_read64] at orig
    rw [byteView_read64]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans orig
    let p := savedBase c.cpu+BitVec.ofNat 64 (savedOffset i)+BitVec.ofNat 64 j.val
    have here : (saved c.cpu).Contains p := by
      unfold p
      rw [← popAddr,BitVec.add_assoc,← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saves_valid c)
      change 8 * (5 - i.val) + j.val < 48
      have := i.isLt
      have := j.isLt
      omega
    have out : ¬(pointArea c.cpu).Contains p := fun w => c.pointStack p ⟨w,saves_inside c p here⟩
    exact serial_keeps o p out
      (fun h => regionSlices_disjoint _ 1512 8 1720 48 (frame_valid c) (by decide)
        (by change 1720+48 ≤ 1768; decide) p ⟨h,here⟩)
      (fun h => regionSlices_disjoint _ 0 1512 1720 48 (frame_valid c) (by decide)
        (by change 1720+48 ≤ 1768; decide) p ⟨h,here⟩)
      (fun h => regionSlices_disjoint _ 1520 192 1720 48 (frame_valid c) (by decide)
        (by change 1720+48 ≤ 1768; decide) p ⟨h,here⟩)
      (fun h => regionSlices_disjoint _ 1424 88 1720 48 (frame_valid c) (by decide)
        (by change 1720+48 ≤ 1768; decide) p ⟨h,here⟩)
      (fun h => regionSlices_disjoint _ 1448 64 1720 48 (frame_valid c) (by decide)
        (by change 1720+48 ≤ 1768; decide) p ⟨h,here⟩)

end Crypto.BlsPsi2.X86_64.ADX
