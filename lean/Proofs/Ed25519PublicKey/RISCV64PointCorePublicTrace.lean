import Proofs.Ed25519PublicKey.RISCV64PointCoreSail
import Proofs.Ed25519PublicKey.RISCV64PointCallPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute execute_append publicPath public_path PublicFlow)
open Crypto.SHA512Block.RISCV64 (scalar)

def coreEntryCode (op : PointOperation) : List Op :=
  op.saveCode ++ pointTargetCode ++ snapshotCode 11#5 0 16 ++
    match op with
    | .addition => snapshotCode 12#5 128 16
    | .doubling => []

def coreEntryPublicRegisters : PointOperation → List Reg
  | .addition => [0, 1, 2, 10, 11, 12]
  | .doubling => [0, 1, 2, 10, 11]

private theorem pointOperands_code (op : PointOperation) (s : CPU) :
    execute (coreEntryCode op) s = pointOperands op s := by
  cases op <;> simp [coreEntryCode, pointOperands, pointLeft, pointDestination, pointSaved, execute_append]

private theorem observeAppend (a b : List Op) (s : CPU) :
    observePolyCode (a ++ b) s = observePolyCode a s ++ observePolyCode b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observePolyCode, ih, execute, List.foldl_cons]

set_option maxRecDepth 8192 in
private theorem entry_borrowedObserved (op : PointOperation) {s : CPU} (place : PointCorePlacement op s)
    {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode (coreEntryCode op) s) (pointOperands op s) := by
  have saved := borrowedSegment_observed place.save (save_checked op).1 (save_checked op).2 (save_decode op) rights
  have target := borrowedSegment_observed place.target (target_checked op).1 (target_checked op).2 (target_decode op)
    (rights.preserved saved.permissions)
  have before := saved.append target
  have clean := rights.preserved before.permissions
  cases op
  · have left := borrowedSegment_observed place.first pointAddLeft_checked.1 pointAddLeft_checked.2 pointAddLeft_decode clean
    have after := before.append left
    have right := borrowedSegment_observed (place.second rfl) pointAddRight_checked.1 pointAddRight_checked.2 pointAddRight_decode
      (rights.preserved after.permissions)
    simpa only [coreEntryCode, observeAppend, execute_append, pointSaved, pointDestination, pointLeft] using after.append right
  · have left := borrowedSegment_observed place.first pointDoubleInput_checked.1 pointDoubleInput_checked.2 pointDoubleInput_decode clean
    simpa only [coreEntryCode, List.append_nil, observeAppend, execute_append, pointSaved, pointDestination, pointLeft] using before.append left

private theorem entry_flowChecked (op : PointOperation) :
    ((publicPath (coreEntryCode op) (coreEntryPublicRegisters op)).any
      (fun regs => regs.contains 2#5 && regs.contains 8#5)) = true := by cases op <;> decide +kernel

private theorem entryFlow (op : PointOperation) :
    ∃ known, publicPath (coreEntryCode op) (coreEntryPublicRegisters op) = some known ∧ 2#5 ∈ known ∧ 8#5 ∈ known := by
  have checked := entry_flowChecked op
  cases h : publicPath (coreEntryCode op) (coreEntryPublicRegisters op) with
  | none => simp [h] at checked
  | some known =>
    simp only [h, Option.any_some, Bool.and_eq_true, List.contains_iff_mem] at checked
    exact ⟨known, rfl, checked⟩

set_option maxRecDepth 8192 in
theorem pointOperands_sailTracePublic_count (op : PointOperation) {s t : CPU} {a b : BorrowScope}
    (first : PointCorePlacement op s) (second : PointCorePlacement op t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow (coreEntryPublicRegisters op) s t) :
    ∃ es, BorrowedSailTrace a.protected s es (pointOperands op s) ∧
      BorrowedSailTrace b.protected t es (pointOperands op t) ∧
      (pointOperands op s).reg 2#5 = (pointOperands op t).reg 2#5 ∧
      (pointOperands op s).reg 8#5 = (pointOperands op t).reg 8#5 ∧ es.length = (coreEntryCode op).length := by
  obtain ⟨_, check, hasStack, hasDest⟩ := entryFlow op
  obtain ⟨obs, out⟩ := public_path check same
  have trace := (observePoly_eq (coreEntryCode op) s).trans (obs.trans (observePoly_eq (coreEntryCode op) t).symm)
  rw [pointOperands_code, pointOperands_code] at out
  exact ⟨_, entry_borrowedObserved op first rightsS, trace.symm ▸ entry_borrowedObserved op second rightsT,
    out.regs _ hasStack, out.regs _ hasDest, observePolyCode_length _ _⟩

private def returnPrefix (op : PointOperation) := op.returnCode.dropLast

private theorem returnParts (op : PointOperation) : op.returnCode = returnPrefix op ++ [scalar .ret 2] := by
  cases op <;> rfl

private theorem returnCountPublic (op : PointOperation) :
    (publicPath (returnPrefix op) [0, 2]).isSome = true := by cases op <;> decide +kernel

private theorem returnPublic (op : PointOperation) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observePolyCode op.returnCode s = observePolyCode op.returnCode t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp (returnCountPublic op)
  have seed : PublicFlow [0, 2] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rfl
    · exact sp
  obtain ⟨obs, equal⟩ := public_path checked seed
  have common := (observePoly_eq (returnPrefix op) s).trans (obs.trans (observePoly_eq (returnPrefix op) t).symm)
  have step (u : CPU) : observePolyCode [scalar .ret 2] u = [[Access.fetch u.pc 2]] := rfl
  rw [returnParts, observeAppend, observeAppend, common, step, step, equal.pc]

set_option maxRecDepth 8192 in
theorem pointCore_sailTracePublic_count (op : PointOperation) {s t : CPU} {a b : BorrowScope}
    (first : PointCorePlacement op s) (second : PointCorePlacement op t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow (coreEntryPublicRegisters op) s t) (even : s.pc.toNat % 2 = 0)
    (pcS : (pointOperands op s).pc = s.pc + BitVec.ofNat 64 (callStart op 0))
    (pcT : (pointOperands op t).pc = t.pc + BitVec.ofNat 64 (callStart op 0)) :
    ∃ es, BorrowedSailTrace a.protected s es (pointReturned op s) ∧
      BorrowedSailTrace b.protected t es (pointReturned op t) ∧ es.length ≤ 131328 := by
  obtain ⟨_, entryS, entryT, sp, dst, entryCount⟩ := pointOperands_sailTracePublic_count op first second rightsS rightsT same
  have sameBase : (pointOperands op t).pc = s.pc + BitVec.ofNat 64 (callStart op 0) := pcT.trans (congrArg (· + _) same.pc.symm)
  obtain ⟨_, callsS, callsT, callsCount⟩ := pointCalls_sailTracePublic_count op first.body second.body (rightsS.preserved entryS.permissions)
    (rightsT.preserved entryT.permissions) even pcS sameBase sp dst op.callCount (Nat.le_refl _)
  have bodyS := entryS.append callsS
  have bodyT := entryT.append callsT
  have pointS := pointCallSchedule op s.pc (pointOperands op s) even pcS
  have pointT := pointCallSchedule op s.pc (pointOperands op t) even sameBase
  have workSP := (pointS.keeps op.callCount (Nat.le_refl _) 2#5 (by decide)).trans
    (sp.trans (pointT.keeps op.callCount (Nat.le_refl _) 2#5 (by decide)).symm)
  let i : Fin op.callCount := ⟨op.callCount - 1, Nat.sub_lt (by cases op <;> decide) (by decide)⟩
  have count : i.val + 1 = op.callCount := Nat.sub_add_cancel (by cases op <;> decide)
  have finishS := (pointS.steps i).pc
  have finishT := (pointT.steps i).pc
  rw [count] at finishS finishT
  have workPC := finishS.trans finishT.symm
  have tailS := borrowedSegment_observed first.ret (ret_checked op).1 (ret_checked op).2 (ret_decode op)
    (rightsS.preserved bodyS.permissions)
  have tailT := borrowedSegment_observed second.ret (ret_checked op).1 (ret_checked op).2 (ret_decode op)
    (rightsT.preserved bodyT.permissions)
  have sameTail := returnPublic op workPC workSP
  refine ⟨_, bodyS.append tailS, bodyT.append (sameTail.symm ▸ tailT), ?_⟩
  have edge : (coreEntryCode op).length + op.returnCode.length ≤ 256 := by cases op <;> decide +kernel
  have listBound : op.callCount ≤ 32 := by cases op <;> decide +kernel
  simp only [List.length_append, entryCount, observePolyCode_length]
  omega

set_option maxRecDepth 8192 in
theorem pointOperands_sailTracePublic (op : PointOperation) {s t : CPU} {a b : BorrowScope}
    (first : PointCorePlacement op s) (second : PointCorePlacement op t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow (coreEntryPublicRegisters op) s t) :
    ∃ es, BorrowedSailTrace a.protected s es (pointOperands op s) ∧
      BorrowedSailTrace b.protected t es (pointOperands op t) ∧
      (pointOperands op s).reg 2#5 = (pointOperands op t).reg 2#5 ∧
      (pointOperands op s).reg 8#5 = (pointOperands op t).reg 8#5 := by
  obtain ⟨es, a', b', sp, dst, _⟩ := pointOperands_sailTracePublic_count op first second rightsS rightsT same
  exact ⟨es, a', b', sp, dst⟩

set_option maxRecDepth 8192 in
theorem pointCore_sailTracePublic (op : PointOperation) {s t : CPU} {a b : BorrowScope}
    (first : PointCorePlacement op s) (second : PointCorePlacement op t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow (coreEntryPublicRegisters op) s t) (even : s.pc.toNat % 2 = 0)
    (pcS : (pointOperands op s).pc = s.pc + BitVec.ofNat 64 (callStart op 0))
    (pcT : (pointOperands op t).pc = t.pc + BitVec.ofNat 64 (callStart op 0)) :
    ∃ es, BorrowedSailTrace a.protected s es (pointReturned op s) ∧
      BorrowedSailTrace b.protected t es (pointReturned op t) := by
  obtain ⟨es, a', b', _⟩ := pointCore_sailTracePublic_count op first second rightsS rightsT same even pcS pcT
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64
