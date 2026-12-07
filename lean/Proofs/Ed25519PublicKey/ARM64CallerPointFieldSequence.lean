import Proofs.Ed25519PublicKey.ARM64CallerPointField
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation FieldOperation)
open Crypto.Reference.SHA512Block (Word)
open Crypto.AES128CTR.ARM64 (nativeSaved)

structure LinkedPointFieldImages (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  point : (pointProgram op base).CodeLoaded s.mem
  field : ∀ f : FieldOperation, (fieldProgram f (base + BitVec.ofNat 64 (fieldTarget op f))).CodeLoaded s.mem

theorem LinkedPointFieldImages.transport {op base s t} (images : LinkedPointFieldImages op base s)
    (path : LinkedPath s t) : LinkedPointFieldImages op base t := by
  obtain ⟨_, ran⟩ := path
  exact ⟨ran.keepsCode images.point, fun f => ran.keepsCode (images.field f)⟩

private theorem callSetupAddress (op : PointOperation) (i : Fin (pointCallList op).length) :
    BitVec.ofNat 64 (callSite op i.val - 12) + 12#64 = BitVec.ofNat 64 (callSite op i.val) := by
  have large : 12 ≤ callSite op i.val := by cases op <;> simp [callSite] <;> omega
  rw [← show BitVec.ofNat 64 12 = 12#64 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel large]

private theorem fieldSetupState (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :
    (fieldCallSiteCpu op i s).pc = s.pc + 12#64 ∧
    (fieldCallSiteCpu op i s).status = s.status ∧
    (fieldCallSiteCpu op i s).readReg64 .x19 = s.readReg64 .x19 := by
  have args := pointArgs_effect (callAt op i) s
  exact ⟨args.pc, args.status, args.result⟩

set_option maxRecDepth 8192 in
theorem pointCallAccess_fromContext {op root base s} (i : Fin (pointCallList op).length)
    (ctx : LinkedPointFieldContext op root base s) (images : LinkedPointFieldImages op base s)
    (entry : s.pc = base + BitVec.ofNat 64 (callSite op i.val - 12)) (live : s.status = .Running) :
    PointCallAccess op i base s := by
  have ready := fieldSetupState op i s
  have here : (fieldCallSiteCpu op i s).pc = base + BitVec.ofNat 64 (callSite op i.val) := by
    rw [ready.1, entry, BitVec.add_assoc, callSetupAddress]
  have called := fieldCall_arguments op i s
  exact ⟨entry, here, ready.2.1.trans live, images.point, called.memory.symm ▸ images.field _, pointFieldAccess_fromContext i ctx entry⟩

private theorem branchResultRegister (s : Arm64.State) (disp : Word) :
    (linkedBranch s disp).readReg64 .x19 = s.readReg64 .x19 := rfl

private theorem fieldCallCursors (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :
    let site := fieldCallSiteCpu op i s
    let out := fieldCalled op i s
    out.readReg64 .lr = site.pc + 4#64 ∧ out.readReg64 .x19 = s.readReg64 .x19 ∧ out.status = site.status := by
  let site := fieldCallSiteCpu op i s
  let disp := BitVec.ofNat 64 (fieldTarget op (callAt op i).operation) - BitVec.ofNat 64 (callSite op i.val)
  rw [callerFieldShape]
  have branch := linkedBranch_effect site disp
  exact ⟨branch.link, (branchResultRegister site disp).trans (fieldSetupState op i s).2.2, branch.status⟩

structure PointFieldContinuation (op : PointOperation) (i : Fin (pointCallList op).length)
    (root base : Word) (s : Arm64.State) : Prop where
  context : LinkedPointFieldContext op root base (fieldCallReturned op i s)
  images : LinkedPointFieldImages op base (fieldCallReturned op i s)
  pc : (fieldCallReturned op i s).pc = base + BitVec.ofNat 64 (callSite op i.val + 4)
  live : (fieldCallReturned op i s).status = .Running
  path : LinkedPath s (fieldCallReturned op i s)

set_option maxRecDepth 8192 in
theorem pointField_continues {op root base s} (i : Fin (pointCallList op).length)
    (ctx : LinkedPointFieldContext op root base s) (images : LinkedPointFieldImages op base s)
    (access : PointCallAccess op i base s) : PointFieldContinuation op i root base s := by
  have executed := pointCall_replays op i base s access
  have path := executed.linked
  obtain ⟨events, ran⟩ := path
  have path : LinkedPath s (fieldCallReturned op i s) := ⟨events, ran⟩
  have next := field_result (callAt op i).operation (fieldCalled op i s) access.callee
  have args := fieldCall_arguments op i s
  have cursor := fieldCallCursors op i s
  have live := next.status.trans (cursor.2.2.trans access.running)
  have stack := next.stack.trans (args.stack.trans ctx.stack)
  have resultReg := (next.keeps.regs 19 (by decide : nativeSaved 19 = true)).trans (cursor.2.1.trans ctx.output)
  have ret := next.returned.trans cursor.1
  have pc : (fieldCallReturned op i s).pc = base + BitVec.ofNat 64 (callSite op i.val + 4) := by
    rw [show (fieldCallReturned op i s).pc = _ from ret, access.site, BitVec.ofNat_add, BitVec.add_assoc]
  have alignment : (fieldCallReturned op i s).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [show (fieldCallReturned op i s).sp = s.sp from next.stack.trans args.stack]
    exact ctx.aligned
  have context : LinkedPointFieldContext op root base (fieldCallReturned op i s) :=
    ⟨stack, resultReg, alignment, ctx.rights.transport path, fun which j => ran.keepsReadable _ _ (ctx.coefficient which j)⟩
  exact ⟨context, images.transport path, pc, live, path⟩

private theorem fieldCursorSucc (op : PointOperation) (n : Nat) :
    callSite op n + 4 = callSite op (n + 1) - 12 := by
  cases op <;> simp [callSite, Nat.mul_succ] <;> omega

structure PointPrefixAdmission (op : PointOperation) (root base : Word) (s : Arm64.State) (n : Nat) : Prop where
  context : LinkedPointFieldContext op root base (pointFieldPrefix op s n)
  images : LinkedPointFieldImages op base (pointFieldPrefix op s n)
  pc : (pointFieldPrefix op s n).pc = base + BitVec.ofNat 64 (callSite op n - 12)
  live : (pointFieldPrefix op s n).status = .Running
  path : LinkedPath (pointOperands op s) (pointFieldPrefix op s n)

private theorem fieldPrefixZero (op : PointOperation) (s : Arm64.State) :
    pointFieldPrefix op s 0 = pointOperands op s := rfl

private theorem fieldPrefixNext (op : PointOperation) (s : Arm64.State) (i : Fin (pointCallList op).length) :
    pointFieldPrefix op s (i.val + 1) = fieldCallReturned op i (pointFieldPrefix op s i.val) := by
  rw [pointFieldPrefix, dif_pos i.isLt]

private theorem checkedFieldPrefixNext {op root base s} (i : Fin (pointCallList op).length)
    (current : PointPrefixAdmission op root base s i.val)
    (next : PointFieldContinuation op i root base (pointFieldPrefix op s i.val)) :
    PointPrefixAdmission op root base s (i.val + 1) := by
  have step := fieldPrefixNext op s i
  constructor
  · rw [step]
    exact next.context
  · rw [step]
    exact next.images
  · rw [step, ← fieldCursorSucc]
    exact next.pc
  · rw [step]
    exact next.live
  · rw [step]
    exact current.path.trans next.path

set_option maxRecDepth 8192 in
theorem pointFieldPrefix_fromContext {op root base s}
    (ctx : LinkedPointFieldContext op root base (pointOperands op s))
    (images : LinkedPointFieldImages op base (pointOperands op s))
    (entry : (pointOperands op s).pc = base + BitVec.ofNat 64 (callSite op 0 - 12))
    (live : (pointOperands op s).status = .Running) :
    ∀ n ≤ (pointCallList op).length, PointPrefixAdmission op root base s n := by
  intro n bound
  induction n with
  | zero =>
    have first : PointPrefixAdmission op root base s 0 :=
      ⟨ctx, images, entry, live, ⟨[], .nil _ live⟩⟩
    exact first
  | succ n ih =>
    have fits : n < (pointCallList op).length := by omega
    let i : Fin (pointCallList op).length := ⟨n, fits⟩
    have current := ih (by omega)
    have grant := pointCallAccess_fromContext i current.context current.images current.pc current.live
    exact checkedFieldPrefixNext i current (pointField_continues i current.context current.images grant)

theorem pointCallPlacements_fromContext {op root base s}
    (ctx : LinkedPointFieldContext op root base (pointOperands op s))
    (images : LinkedPointFieldImages op base (pointOperands op s))
    (entry : (pointOperands op s).pc = base + BitVec.ofNat 64 (callSite op 0 - 12))
    (live : (pointOperands op s).status = .Running) :
    ∀ i : Fin (pointCallList op).length, PointCallAccess op i base (pointFieldPrefix op s i.val) := by
  intro i
  have prior := pointFieldPrefix_fromContext ctx images entry live i.val (Nat.le_of_lt i.isLt)
  exact pointCallAccess_fromContext i prior.context prior.images prior.pc prior.live

end Crypto.Ed25519.PublicKey.ARM64
