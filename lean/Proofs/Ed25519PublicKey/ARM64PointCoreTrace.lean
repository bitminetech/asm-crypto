import Proofs.Ed25519PublicKey.ARM64PointEntryTrace
import Proofs.Ed25519PublicKey.ARM64PointCallSequenceTrace
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length savedRegister)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)

structure PointPublicInvocation (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  text : (pointProgram op base).CodeLoaded s.mem
  place : PointCorePlacement op base s
  grant : PointTraceGrants op s
  restore : PointReturnRead op s
  destination : s.readReg64 .x0 = s.sp + parentResultOffset op

private theorem pointRestore_link {op base s} (call : PointPublicInvocation op base s) :
    (pointWorked op s).mem.read64 ((pointWorked op s).sp + (coreLocals op).zeroExtend 64 + 8#64) =
      s.readReg64 .lr := by
  have geometry := pointOperands_geometry op s call.grant.frame call.grant.left call.grant.right
  have stack : (pointWorked op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 :=
    (prefix_keeps call.place (pointCallList op).length (by omega)).1.trans geometry.1
  rw [stack, BitVec.sub_add_cancel]
  exact pointWorked_savedWords call.place call.grant.frame call.grant.left call.grant.right call.destination ⟨1, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointCore_linkedTracePublic_count {op base s t}
    (left : PointPublicInvocation op base s) (right : PointPublicInvocation op base t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (second : op = .addition → s.readReg64 .x2 = t.readReg64 .x2)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay s events (pointReturned op s) ∧ LinkedReplay t events (pointReturned op t) ∧ events.length ≤ 131328 := by
  have entryS := pointEntry_linkedObserved left.place.entry left.pc left.text
  have entryT := pointEntry_linkedObserved right.place.entry right.pc right.text
  have entry := pointEntry_tracePublic left.place.entry right.place.entry left.grant right.grant
    (left.pc.trans right.pc.symm) sp src second
  have preS := pointOperands_geometry op s left.grant.frame left.grant.left left.grant.right
  have preT := pointOperands_geometry op t right.grant.frame right.grant.left right.grant.right
  have stageSP := preS.1.trans ((congrArg (fun top => top - 96#64 - (coreLocals op).zeroExtend 64) sp).trans preT.1.symm)
  have dst : s.readReg64 .x0 = t.readReg64 .x0 :=
    left.destination.trans ((congrArg (· + parentResultOffset op) sp).trans right.destination.symm)
  have stageDst := preS.2.trans (dst.trans preT.2.symm)
  obtain ⟨lastSP, _, middle, midS, midT, middleCount⟩ :=
    pointFieldSequence_linkedTracePublic_count left.place right.place stageSP stageDst (pointCallList op).length (by omega)
  have backS := pointReturn_linkedObserved left.place
  have backT := pointReturn_linkedObserved right.place
  have lastLR := (pointRestore_link left).trans (lr.trans (pointRestore_link right).symm)
  have result := callerLeave_tracePublic (coreLocals op) (left.place.retPC.trans right.place.retPC.symm)
    lastSP left.restore.aligned right.restore.aligned left.restore.readable right.restore.readable lastLR
  refine ⟨_, (entryS.append midS).append backS, ((entry.symm ▸ entryT).append midT).append (result.symm ▸ backT), ?_⟩
  have entryCount : (pointEntryEvents op s).length ≤ 128 := by
    cases op <;> simp only [pointEntryEvents, pointRightEvents, List.length_append, List.length_nil, decodedEvents_length] <;> decide +kernel
  have retCount : (pointRestoreCode op).length ≤ 128 := by cases op <;> decide +kernel
  have calls : (pointCallList op).length ≤ 32 := by cases op <;> decide +kernel
  simp only [List.length_append, decodedEvents_length]
  omega

set_option maxRecDepth 8192 in
theorem pointCore_linkedTracePublic {op base s t}
    (left : PointPublicInvocation op base s) (right : PointPublicInvocation op base t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (second : op = .addition → s.readReg64 .x2 = t.readReg64 .x2)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay s events (pointReturned op s) ∧ LinkedReplay t events (pointReturned op t) := by
  obtain ⟨events, ps, pt, _⟩ := pointCore_linkedTracePublic_count left right sp src second lr
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
