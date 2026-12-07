import Proofs.BlsPsi.ARMAffineEntry

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (atInfinity xyArea readCoordinate)
open Crypto.BlsPsi2.ARM64 (PlatformFrame zero_input zeroInput point_agree platform_of_x18 keepX18)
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
    (maskedState c.cpu).readReg64 .x22 = BlsPsi2.finiteMask (!(atInfinity (originalPoint c.cpu))) := by
  have point : Crypto.BlsPsi2.readPoint (captured c.cpu).mem (pointArea c.cpu).base = originalPoint c.cpu := by
    apply point_agree c.pointValid
    intro p member
    exact head_outside c (fun hit => c.stackPoint p ⟨saved_inside c hit,member⟩)
  have z := zero_input (captured c.cpu).mem (pointArea c.cpu).base
  rw [point] at z
  rw [(masked_head c).mask]
  change BlsPsi2.finiteMask (zeroInput (captured c.cpu).mem ((pointArea c.cpu).base+192#64) != 0) = _
  have same : (zeroInput (captured c.cpu).mem ((pointArea c.cpu).base+192#64) != 0) =
      !(atInfinity (originalPoint c.cpu)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, Bool.not_eq_true']
    rw [show (0 : BitVec 64) = 0#64 from rfl]
    cases h : atInfinity (originalPoint c.cpu) <;> simp_all
  rw [same]

structure ThroughAffine {base : Address} (c : Invocation base) (out : State) : Prop where
  point : out.readReg64 .x20 = c.cpu.readReg64 .x0
  output : out.readReg64 .x19 = c.cpu.readReg64 .x1
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x22 = BlsPsi2.finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-384#64
  pc : out.pc = base+140#64
  live : out.status = .Running
  xy : affineValue c.cpu out = BlsG2Affine.reference (originalPoint c.cpu)
  untouched : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (captured c.cpu).mem.cells p

private theorem affine_scope_separates_saved {base : Address} (c : Invocation base) :
    (scratch c.cpu).Disjoint (saved c.cpu) ∧ (affineFrame c.cpu).Disjoint (saved c.cpu) := by
  exact ⟨Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1552+288 ≤ 1840; decide) (by change 1840+96 ≤ 1936; decide),
    Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 0+1552 ≤ 1840; decide) (by change 1840+96 ≤ 1936; decide)⟩

private theorem resume_at {base : Address} (c : Invocation base) :
    (affineEntry c.cpu).readReg64 .lr = base+140#64 := by
  let mid := maskedState c.cpu
  have prep := (affine_arguments mid).1
  change (entered .affine (affineReady mid)).readReg64 .lr = _
  rw [entered_return,prep.pc,(masked_head c).pc,c.pc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

structure AffineSummary {base : Address} (c : Invocation base) (e : State) : Prop where
  input : Affine.inputPoint e = originalPoint c.cpu
  resultArea : Affine.outputArea e = affineOutput c.cpu
  stackArea : BlsG2Affine.ARM64.frame e = affineFrame c.cpu
  memory : e.mem = (captured c.cpu).mem
  point : e.readReg64 .x20 = c.cpu.readReg64 .x0
  output : e.readReg64 .x19 = c.cpu.readReg64 .x1
  mask : e.readReg64 .x22 = BlsPsi2.finiteMask (!(atInfinity (originalPoint c.cpu)))
  platform : PlatformFrame c.cpu e
  stack : e.sp = c.cpu.sp-384#64
  continuation : e.readReg64 .lr = base+140#64

private theorem affine_platform (s : State) : PlatformFrame s (entered .affine (affineReady s)) := by
  have prep : PlatformFrame s (affineReady s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 affineArgs s (by decide +kernel)
  let t := affineReady s
  have after : PlatformFrame t (entered .affine t) :=
    platform_of_x18 (entered_register .affine t .x18 (by decide)) rfl rfl rfl
  exact prep.trans after

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7200000 in
private theorem entry_summary {base : Address} (c : Invocation base) : AffineSummary c (affineEntry c.cpu) := by
  refine ⟨(affine_entry_permissions c).point,?_,?_,?_,?_,?_,?_,?_,
    (affine_entry_permissions c).stack,resume_at c⟩
  · as_aux_lemma =>
      change xyArea ((affineEntry c.cpu).readReg64 .x1) = _
      rw [(affine_entry_permissions c).output,scratch_shape,affine_output_shape]
      rfl
  · as_aux_lemma =>
      unfold BlsG2Affine.ARM64.frame
      rw [(affine_entry_permissions c).stack,← affine_frame_shape]
  · as_aux_lemma =>
      change (entered .affine (affineReady (maskedState c.cpu))).mem = _
      rw [entered_mem,(affine_arguments (maskedState c.cpu)).1.mem,(masked_head c).memory,
        (capture_invocation c).memory]
  · as_aux_lemma =>
      change (entered .affine (affineReady (maskedState c.cpu))).readReg64 .x20 = _
      rw [entered_register _ _ _ (by decide),(affine_arguments (maskedState c.cpu)).1.input,
        (masked_head c).point]
  · as_aux_lemma =>
      change (entered .affine (affineReady (maskedState c.cpu))).readReg64 .x19 = _
      rw [entered_register _ _ _ (by decide),(affine_arguments (maskedState c.cpu)).1.output,
        (masked_head c).result]
  · as_aux_lemma =>
      change (entered .affine (affineReady (maskedState c.cpu))).readReg64 .x22 = _
      rw [entered_register _ _ _ (by decide),(affine_arguments (maskedState c.cpu)).1.mask,finite_head c]
  · exact (masked_head c).platform.trans (affine_platform (maskedState c.cpu))


set_option maxRecDepth 14000 in
private theorem after_child {base : Address} (c : Invocation base) (callee : Affine.Invocation (affineAt base))
    {out : State} (entry : AffineSummary c callee.cpu) (result : Affine.SerialResult callee out) :
    ThroughAffine c out := by
  have keep18 : out.readReg64 .x18 = callee.cpu.readReg64 .x18 :=
    congrFun result.abi.nonvolatile (0 : Fin 13)
  have keep19 : out.readReg64 .x19 = callee.cpu.readReg64 .x19 :=
    congrFun result.abi.nonvolatile (1 : Fin 13)
  have keep20 : out.readReg64 .x20 = callee.cpu.readReg64 .x20 :=
    congrFun result.abi.nonvolatile (2 : Fin 13)
  have keep22 : out.readReg64 .x22 = callee.cpu.readReg64 .x22 :=
    congrFun result.abi.nonvolatile (4 : Fin 13)
  have xy : affineValue c.cpu out = outputValue callee.cpu out := by
    unfold outputValue affineValue
    have h : (scratch c.cpu).base = (affineOutput c.cpu).base := by
      rw [scratch_shape,affine_output_shape]; rfl
    rw [h,← entry.resultArea]
    change
      (readCoordinate out.mem (callee.cpu.readReg64 .x1),readCoordinate out.mem (callee.cpu.readReg64 .x1+96#64)) =
      (readCoordinate out.mem (callee.cpu.readReg64 .x1+0#64),readCoordinate out.mem (callee.cpu.readReg64 .x1+96#64))
    rw [BitVec.add_zero]
  have kept : ∀ p, ¬(affineOutput c.cpu).Contains p → ¬(affineFrame c.cpu).Contains p →
      out.mem.cells p = (captured c.cpu).mem.cells p := by
    intro p xy stack
    exact (result.outside p (entry.resultArea.symm ▸ xy) (entry.stackArea.symm ▸ stack)).trans
      (congrArg (fun m => m.cells p) entry.memory)
  refine ⟨keep20.trans entry.point,keep19.trans entry.output,
    entry.platform.trans (platform_of_x18 keep18 result.abi.vectors result.abi.fpsr result.abi.threadPointer),
    keep22.trans entry.mask,result.abi.stack.trans entry.stack,result.returns.trans entry.continuation,
    result.live,xy.trans (result.value.trans (congrArg BlsG2Affine.reference entry.input)),?_,?_⟩
  · intro p outside
    have sub : (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
      Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 0+1552 ≤ 1936; decide) p
    exact (kept p (fun h => outside (scratch_inside c (affine_output_inside c h))) (fun h => outside (sub h))).trans
      (head_outside c (fun h => outside (saved_inside c h)))
  · intro p savedByte
    have sep := affine_scope_separates_saved c
    exact kept p (fun h => sep.1 p ⟨affine_output_inside c h,savedByte⟩) (fun h => sep.2 p ⟨h,savedByte⟩)

theorem after_affine {base : Address} (c : Invocation base) {out : State}
    (result : Affine.SerialResult (affineInvocation (affine_entry_permissions c)) out) :
    ThroughAffine c out :=
  after_child c _ (entry_summary c) result

def affineBound : Nat := 35 + BlsG2Affine.ARM64.instructionBound

theorem through_affine {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ affineBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughAffine c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughAffine d right := by
  have l := affine_entry_permissions c
  have r := affine_entry_permissions d
  have stack : (affineEntry c.cpu).sp = (affineEntry d.cpu).sp := by rw [l.stack,r.stack,same.sp]
  have sameChild : Affine.SamePublic (affineEntry c.cpu) (affineEntry d.cpu) := by
    refine ⟨stack,?_,?_,?_⟩
    · rw [l.input,r.input]
      exact same.point
    · rw [l.output,r.output,scratch_shape,scratch_shape,same.sp]
    · rw [resume_at c,resume_at d]
  obtain ⟨left,right,events,elapsed,a,b,ra,rb⟩ := affine_paired l r sameChild
  have startA := affine_entry_linked c
  have startB := affine_entry_linked d
  rw [← same.sp,← same.point] at startB
  have len : (affineEvents base c.cpu.sp (c.cpu.readReg64 .x0)).length = 35 := rfl
  have bound : ((affineEvents base c.cpu.sp (c.cpu.readReg64 .x0)) ++ events).length ≤ affineBound := by
    rw [List.length_append,len,affineBound]
    omega
  exact ⟨left,right,_,bound,startA.append a,after_affine c ra,startB.append b,after_affine d rb⟩

end Crypto.BlsPsi.ARM64
