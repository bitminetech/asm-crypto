import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMAffineStage

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Affine.ARM64 (outputValue)

def originalPoint (s : State) : BlsG2Neg.Point :=
  Crypto.BlsPsi2.readPoint s.mem (pointArea s).base

def affineValue (origin out : State) : BlsG2Affine.Affine :=
  (readCoordinate out.mem (scratch origin).base,
    readCoordinate out.mem ((scratch origin).base+96#64))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem finite_head {base : Address} (c : Invocation base) :
    (maskedState c.cpu).readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu))) := by
  have point : Crypto.BlsPsi2.readPoint (headState c.cpu).mem (pointArea c.cpu).base = originalPoint c.cpu := by
    apply point_agree c.pointValid
    intro p member
    exact head_outside c (fun hit => c.stackPoint p ⟨saved_inside c hit,member⟩)
  have z := zero_input (headState c.cpu).mem (pointArea c.cpu).base
  rw [point] at z
  rw [(masked_head c).mask]
  change finiteMask (zeroInput (headState c.cpu).mem ((pointArea c.cpu).base+192#64) != 0) = _
  have same : (zeroInput (headState c.cpu).mem ((pointArea c.cpu).base+192#64) != 0) =
      !(atInfinity (originalPoint c.cpu)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, Bool.not_eq_true']
    rw [show (0 : BitVec 64) = 0#64 from rfl]
    cases h : atInfinity (originalPoint c.cpu) <;> simp_all
  rw [same]

structure ThroughAffine {base : Address} (c : Invocation base) (out : State) : Prop where
  point : out.readReg64 .x19 = c.cpu.readReg64 .x0
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-288#64
  pc : out.pc = base+136#64
  live : out.status = .Running
  xy : affineValue c.cpu out = BlsG2Affine.reference (originalPoint c.cpu)
  untouched : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

private theorem affine_scope_separates_saved {base : Address} (c : Invocation base) :
    (scratch c.cpu).Disjoint (saved c.cpu) ∧ (affineFrame c.cpu).Disjoint (saved c.cpu) := by
  exact ⟨Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1552+192 ≤ 1744; decide) (by change 1744+96 ≤ 1840; decide),
    Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 0+1552 ≤ 1744; decide) (by change 1744+96 ≤ 1840; decide)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem after_affine {base : Address} (c : Invocation base) {out : State}
    (result : Affine.SerialResult (affineInvocation (affEntry_permissions c)) out) :
    ThroughAffine c out := by
  let e := affineEntry c.cpu
  let mid := maskedState c.cpu
  let callee := affineInvocation (affEntry_permissions c)
  have ready := affEntry_permissions c
  have setup := setup_effect .affine mid
  have keep18 : out.readReg64 .x18 = e.readReg64 .x18 :=
    congrFun result.abi.nonvolatile (0 : Fin 13)
  have keep19 : out.readReg64 .x19 = e.readReg64 .x19 :=
    congrFun result.abi.nonvolatile (1 : Fin 13)
  have keep20 : out.readReg64 .x20 = e.readReg64 .x20 :=
    congrFun result.abi.nonvolatile (2 : Fin 13)
  have atSetup : mid.pc = base+BitVec.ofNat 64 (setupStart .affine) := by
    rw [(masked_head c).pc,c.pc]; rfl
  have resume : e.readReg64 .lr = base+136#64 := by
    rw [show e.readReg64 .lr = (atCall .affine mid).pc+4#64 from childLink .affine mid,
      call_site .affine atSetup,BitVec.add_assoc]
    rfl
  have entryMemory : e.mem = (headState c.cpu).mem :=
    (childMemory .affine mid).trans (setup.memory.trans
      ((masked_head c).memory.trans (head_effect c).memory.symm))
  have input : Affine.inputPoint e = originalPoint c.cpu := ready.point
  have xym : Affine.outputArea e = scratch c.cpu := by
    change xyArea (e.readReg64 .x1) = _
    rw [ready.output,scratch_shape]; rfl
  have afFrame : BlsG2Affine.ARM64.frame e = affineFrame c.cpu := by
    unfold BlsG2Affine.ARM64.frame
    rw [ready.stack,← affine_frame_shape]
  have xy : affineValue c.cpu out = outputValue e out := by
    unfold outputValue affineValue
    rw [← xym]
    change (readCoordinate out.mem (e.readReg64 .x1),readCoordinate out.mem (e.readReg64 .x1+96#64)) =
      (readCoordinate out.mem (e.readReg64 .x1+0#64),readCoordinate out.mem (e.readReg64 .x1+96#64))
    rw [BitVec.add_zero]
  have kept : ∀ p, ¬(scratch c.cpu).Contains p → ¬(affineFrame c.cpu).Contains p →
      out.mem.cells p = (headState c.cpu).mem.cells p := by
    intro p xy stack
    exact (result.outside p (xym.symm ▸ xy) (afFrame.symm ▸ stack)).trans (congrArg (fun m => m.cells p) entryMemory)
  have point := (childReg .affine mid 19#5 (by decide)).trans
    ((setup.keeps .x19 (by decide) (by decide) (by decide)).trans (masked_head c).point)
  have mask := (childReg .affine mid 20#5 (by decide)).trans
    ((setup.keeps .x20 (by decide) (by decide) (by decide)).trans (finite_head c))
  have platform := (masked_head c).platform.trans ((entered_platform .affine mid).trans
    (platform_of_x18 keep18 result.abi.vectors result.abi.fpsr result.abi.threadPointer))
  refine ⟨keep19.trans point,platform,keep20.trans mask,result.abi.stack.trans ready.stack,
    result.returns.trans resume,result.live,xy.trans (result.value.trans (congrArg BlsG2Affine.reference input)),
    ?_,?_⟩
  · intro p outside
    have sub : (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
      Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 0+1552 ≤ 1840; decide) p
    exact (kept p (fun h => outside (scratch_inside c h)) (fun h => outside (sub h))).trans
      (head_outside c (fun h => outside (saved_inside c h)))
  · intro p savedByte
    have sep := affine_scope_separates_saved c
    exact kept p (fun h => sep.1 p ⟨h,savedByte⟩) (fun h => sep.2 p ⟨h,savedByte⟩)

def affineBound : Nat := 34 + BlsG2Affine.ARM64.instructionBound

theorem through_affine {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ affineBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughAffine c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughAffine d right := by
  have l := affEntry_permissions c
  have r := affEntry_permissions d
  have stack : (affineEntry c.cpu).sp = (affineEntry d.cpu).sp := by rw [l.stack,r.stack,same.sp]
  have sameChild : Affine.SamePublic (affineEntry c.cpu) (affineEntry d.cpu) := by
    refine ⟨stack,?_,?_,?_⟩
    · rw [l.input,r.input]
      exact same.point
    · rw [l.output,r.output,scratch_shape,scratch_shape,same.sp]
    · have link (origin : Invocation base) : (affineEntry origin.cpu).readReg64 .lr = base+136#64 := by
        have site : (maskedState origin.cpu).pc = base+BitVec.ofNat 64 (setupStart .affine) := by
          rw [(masked_head origin).pc,origin.pc]; rfl
        unfold affineEntry
        rw [childLink,call_site .affine site,BitVec.add_assoc]
        rfl
      rw [link c,link d]
  obtain ⟨left,right,events,elapsed,a,b,ra,rb⟩ := affine_paired l r sameChild
  have startA := affine_setup_path c
  have startB := affine_setup_path d
  rw [← same.sp,← same.point] at startB
  have len : (affineEvents base c.cpu.sp (c.cpu.readReg64 .x0)).length = 34 := rfl
  have bound : ((affineEvents base c.cpu.sp (c.cpu.readReg64 .x0)) ++ events).length ≤ affineBound := by
    rw [List.length_append,len,affineBound]
    omega
  exact ⟨left,right,_,bound,startA.append a,after_affine c ra,startB.append b,after_affine d rb⟩

end Crypto.BlsPsi2.ARM64
