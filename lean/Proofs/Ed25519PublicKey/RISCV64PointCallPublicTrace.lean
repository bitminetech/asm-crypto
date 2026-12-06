import Proofs.Ed25519PublicKey.RISCV64PointCallSchedule
import Proofs.Ed25519PublicKey.RISCV64FieldPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow)

private theorem address_agrees {s t : CPU} (stack : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5)
    (arg : DataArg) : arg.address s = arg.address t := by
  cases arg <;> simp [DataArg.address, DataArg.base, stack, output]

private theorem right_agrees {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5)
    (output : s.reg 8#5 = t.reg 8#5) (call : PointCall) : argumentRight call s = argumentRight call t := by
  cases right : call.right with
  | data arg => simpa only [argumentRight, right] using address_agrees stack output arg
  | twiceCoefficient => simp [argumentRight, coefficientArgument, right, pc]

private theorem sameFieldEntry (f : PointOperation) (call : PointCall) {base : Addr} {s t : CPU}
    (a : PointFieldEntered f call base s (call.entry f s)) (b : PointFieldEntered f call base t (call.entry f t))
    (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5) :
    PublicFlow fieldPublicRegisters (call.entry f s) (call.entry f t) := by
  refine ⟨a.next.trans b.next.symm, ?_⟩
  intro r h
  simp only [fieldPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact a.ret.trans b.ret.symm
  · exact (a.kept 2#5 (by decide)).trans (stack.trans (b.kept 2#5 (by decide)).symm)
  · exact a.dst.trans ((address_agrees stack output call.destination).trans b.dst.symm)
  · exact a.lhs.trans ((address_agrees stack output call.left).trans b.lhs.symm)
  · exact a.rhs.trans ((right_agrees pc stack output call).trans b.rhs.symm)

private theorem callPreparationPublic (f : PointOperation) :
    ∀ i : Fin f.callCount, (publicPath ((f.callAt i.val).callCode f) []).isSome = true := by
  cases f <;> decide +kernel

private theorem preparedPC (f : PointOperation) (i : Fin f.callCount) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) :
    (execute (f.callAt i.val).prepare s).pc = base + BitVec.ofNat 64 (f.callAt i.val).callOffset := by
  rw [(prepare_context _ s).pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, preparedWidth f i]

set_option maxRecDepth 8192 in
theorem pointCall_sailTracePublic_count (f : PointOperation) (i : Fin f.callCount) {base : Addr}
    {s t : CPU} {a b : BorrowScope}
    (first : PointFieldPlacement f (f.callAt i.val) s) (second : PointFieldPlacement f (f.callAt i.val) t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (pcS : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) (pcT : t.pc = base + BitVec.ofNat 64 (callStart f i.val))
    (sp : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5) :
    ∃ events, BorrowedSailTrace a.protected s events ((f.callAt i.val).returned f s) ∧
      BorrowedSailTrace b.protected t events ((f.callAt i.val).returned f t) ∧ events.length ≤ 4096 := by
  let call := f.callAt i.val
  have checked := fieldCalls_checked f i
  have ra := borrowedSegment_observed first.branch checked.1 checked.2 (fieldCall_decode f i) rightsS
  have rb := borrowedSegment_observed second.branch checked.1 checked.2 (fieldCall_decode f i) rightsT
  obtain ⟨_, shape⟩ := Option.isSome_iff_exists.mp (callPreparationPublic f i)
  have pc := pcS.trans pcT.symm
  have addressFree : PublicFlow [] s t := ⟨pc, by simp⟩
  have obs := (public_path shape addressFree).1
  have trace := (observePoly_eq (call.callCode f) s).trans (obs.trans (observePoly_eq (call.callCode f) t).symm)
  rw [callCode_effect] at ra rb
  have av := pointField_entered f call base s (preparedPC f i pcS)
  have bv := pointField_entered f call base t (preparedPC f i pcT)
  obtain ⟨_, insideS, insideT, _, fieldCount⟩ := field_sailTracePublic_count call.operation first.field second.field
    (rightsS.preserved ra.permissions) (rightsT.preserved rb.permissions) (sameFieldEntry f call av bv pc sp output)
  refine ⟨_, ra.append insideS, (trace.symm ▸ rb).append insideT, ?_⟩
  have entryBound : ∀ j : Fin f.callCount, ((f.callAt j.val).callCode f).length ≤ 15 := by cases f <;> decide +kernel
  have leafBound : ∀ op : FieldOperation, op.program.length ≤ 4080 := by intro op; cases op <;> decide +kernel
  have entry := entryBound i
  have body := leafBound call.operation
  simp only [List.length_append, observePolyCode_length, fieldCount]
  omega

set_option maxRecDepth 8192 in
theorem pointCalls_sailTracePublic_count (f : PointOperation) {base : Addr} {s t : CPU} {a b : BorrowScope}
    (first : FieldCallsPlacement f s) (second : FieldCallsPlacement f t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (even : base.toNat % 2 = 0)
    (pcS : s.pc = base + BitVec.ofNat 64 (callStart f 0)) (pcT : t.pc = base + BitVec.ofNat 64 (callStart f 0))
    (sp : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5)
    (n : Nat) (fits : n ≤ f.callCount) :
    ∃ events, BorrowedSailTrace a.protected s events (fieldCallsRun f s n) ∧
      BorrowedSailTrace b.protected t events (fieldCallsRun f t n) ∧ events.length ≤ n * 4096 := by
  have scheduleS := pointCallSchedule f base s even pcS
  have scheduleT := pointCallSchedule f base t even pcT
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    let i : Fin f.callCount := ⟨n, by omega⟩
    obtain ⟨_, frontS, frontT, frontCount⟩ := ih (by omega)
    have nowSP := (scheduleS.keeps n (by omega) 2#5 (by decide)).trans
      (sp.trans (scheduleT.keeps n (by omega) 2#5 (by decide)).symm)
    have nowOut := (scheduleS.keeps n (by omega) 8#5 (by decide)).trans
      (output.trans (scheduleT.keeps n (by omega) 8#5 (by decide)).symm)
    obtain ⟨_, nextS, nextT, nextCount⟩ := pointCall_sailTracePublic_count f i (first.branches i) (second.branches i)
      (rightsS.preserved frontS.permissions) (rightsT.preserved frontT.permissions)
      (callAtPC f base s even pcS n i.isLt) (callAtPC f base t even pcT n i.isLt) nowSP nowOut
    exact ⟨_, frontS.append nextS, frontT.append nextT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem pointCall_sailTracePublic (f : PointOperation) (i : Fin f.callCount) {base : Addr}
    {s t : CPU} {a b : BorrowScope}
    (first : PointFieldPlacement f (f.callAt i.val) s) (second : PointFieldPlacement f (f.callAt i.val) t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (pcS : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) (pcT : t.pc = base + BitVec.ofNat 64 (callStart f i.val))
    (sp : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5) :
    ∃ events, BorrowedSailTrace a.protected s events ((f.callAt i.val).returned f s) ∧
      BorrowedSailTrace b.protected t events ((f.callAt i.val).returned f t) := by
  obtain ⟨es, a', b', _⟩ := pointCall_sailTracePublic_count f i first second rightsS rightsT pcS pcT sp output
  exact ⟨es, a', b'⟩

set_option maxRecDepth 8192 in
theorem pointCalls_sailTracePublic (f : PointOperation) {base : Addr} {s t : CPU} {a b : BorrowScope}
    (first : FieldCallsPlacement f s) (second : FieldCallsPlacement f t)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (even : base.toNat % 2 = 0)
    (pcS : s.pc = base + BitVec.ofNat 64 (callStart f 0)) (pcT : t.pc = base + BitVec.ofNat 64 (callStart f 0))
    (sp : s.reg 2#5 = t.reg 2#5) (output : s.reg 8#5 = t.reg 8#5)
    (n : Nat) (fits : n ≤ f.callCount) :
    ∃ events, BorrowedSailTrace a.protected s events (fieldCallsRun f s n) ∧
      BorrowedSailTrace b.protected t events (fieldCallsRun f t n) := by
  obtain ⟨es, a', b', _⟩ := pointCalls_sailTracePublic_count f first second rightsS rightsT even pcS pcT sp output n fits
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64
