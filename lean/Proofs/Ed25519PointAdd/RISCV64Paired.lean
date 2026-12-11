import Proofs.Ed25519PointAdd.RISCV64Ambient
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePoly_eq
  scalarReturn_observedPublic observeAppend snapshotCode)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure SamePublic {base : Addr} (c d : Call base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  input : c.cpu.reg 10#5 = d.cpu.reg 10#5
  right : c.cpu.reg 11#5 = d.cpu.reg 11#5
  output : c.cpu.reg 12#5 = d.cpu.reg 12#5
  returnAddress : c.cpu.reg 1#5 = d.cpu.reg 1#5

private theorem observed {code : List Op} {regs : List Reg} {s t : CPU}
    (ready : PublicFlow regs s t) (someFlow : (publicPath code regs).isSome = true) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp someFlow
  rw [observePoly_eq, observePoly_eq]
  exact (public_path flow ready).1

private theorem zeroReg (s t : CPU) : s.reg 0#5 = t.reg 0#5 := by
  exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm

private theorem initialPair {base : Addr} {c d : Call base} (same : SamePublic c d) :
    observePolyCode saveCode c.toInvocation.cpu ++ observePolyCode copyCode (saved c.toInvocation.cpu) =
      observePolyCode saveCode d.toInvocation.cpu ++ observePolyCode copyCode (saved d.toInvocation.cpu) := by
  have entryFlow : PublicFlow [0,2,10,11,12] c.toInvocation.cpu d.toInvocation.cpu := by
    refine ⟨c.toInvocation.entry.trans d.toInvocation.entry.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact same.stack
    · exact same.input
    · exact same.right
    · exact same.output
  have r := saved_regs c.toInvocation.cpu
  have q := saved_regs d.toInvocation.cpu
  have savedFlow : PublicFlow [0,2,10,11] (saved c.toInvocation.cpu) (saved d.toInvocation.cpu) := by
    refine ⟨r.2.2.2.2.trans (by rw [c.toInvocation.entry, q.2.2.2.2, d.toInvocation.entry]), ?_⟩
    intro x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact r.1.trans ((congrArg (fun s => s - 688#64) same.stack).trans q.1.symm)
    · exact r.2.1.trans (same.input.trans q.2.1.symm)
    · exact r.2.2.1.trans (same.right.trans q.2.2.1.symm)
  have left : observePolyCode saveCode c.toInvocation.cpu = observePolyCode saveCode d.toInvocation.cpu :=
    observed entryFlow (by decide +kernel)
  have right : observePolyCode copyCode (saved c.toInvocation.cpu) =
      observePolyCode copyCode (saved d.toInvocation.cpu) :=
    observed savedFlow (by decide +kernel)
  rw [left, right]

private theorem callPair {base : Addr} {c d : Call base} (same : SamePublic c d)
    {s t : CPU} (i : Cursor) (a : StageBoundary c.toInvocation s i) (b : StageBoundary d.toInvocation t i) :
    observePolyCode (callCode i) s = observePolyCode (callCode i) t ∧
      observePolyCode (childProgram (stage i).operation) (called i s) =
        observePolyCode (childProgram (stage i).operation) (called i t) := by
  have addr : s.pc = t.pc := a.pc.trans b.pc.symm
  have sp : s.reg 2#5 = t.reg 2#5 :=
    a.stack.trans ((congrArg (fun sp => sp - 688#64) same.stack).trans b.stack.symm)
  have target : s.reg 8#5 = t.reg 8#5 := a.out.trans (same.output.trans b.out.symm)
  have root : PublicFlow [0,2,8] s t := by
    refine ⟨addr, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact zeroReg _ _
    · exact sp
    · exact target
  have env : PublicFlow [0,2,10,11,12,1] (called i s) (called i t) := by
    refine ⟨a.enterPC.trans b.enterPC.symm, ?_⟩
    have l := calledRegisters s i
    have r := calledRegisters t i
    have slot : ∀ x : Slot, SlotAddress base s x = SlotAddress base t x := by
      intro x
      cases x
      · exact congrArg (· + _) sp
      · exact congrArg (· + _) target
      · rfl
    intro k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact l.stack.trans (sp.trans r.stack.symm)
    · exact a.arguments.1.trans ((slot _).trans b.arguments.1.symm)
    · exact a.arguments.2.1.trans ((slot _).trans b.arguments.2.1.symm)
    · exact a.arguments.2.2.trans ((slot _).trans b.arguments.2.2.symm)
    · exact a.link.trans b.link.symm
  refine ⟨observed root (by fin_cases i <;> decide +kernel), ?_⟩
  have noReturn (op : Operation) : childProgram op = (childProgram op).dropLast ++ [scalar .ret 2] := by
    cases op <;> decide +kernel
  rw [noReturn]
  let code := (childProgram (stage i).operation).dropLast
  have defined : (publicPath code [0, 2, 10, 11, 12, 1]).isSome = true := by
    dsimp [code]
    cases (stage i).operation <;> decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, exit⟩ := public_path checked env
  have common := (observePoly_eq code _).trans (events.trans (observePoly_eq code _).symm)
  have tail (u : CPU) : observePolyCode [scalar .ret 2] u = [[Access.fetch u.pc 2]] := rfl
  change observePolyCode (code ++ [scalar .ret 2]) (called i s) =
    observePolyCode (code ++ [scalar .ret 2]) (called i t)
  rw [observeAppend, observeAppend, common, tail, tail, exit.pc]

theorem pairedPrefix {base : Addr} {c d : Call base} (same : SamePublic c d)
    (n : Nat) (within : n ≤ 18) :
    ∃ s t events, AtIndex c.toInvocation n s ∧ AtIndex d.toInvocation n t ∧
      BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events s ∧
      BorrowedSailTrace (borrow base d.toInvocation.cpu).protected d.toInvocation.cpu events t := by
  induction n with
  | zero =>
    obtain ⟨e, a, _, ea⟩ := captured_counted c.toInvocation
    obtain ⟨f, b, _, eb⟩ := captured_counted d.toInvocation
    have agree : e = f := ea.trans ((initialPair same).trans eb.symm)
    exact ⟨_, _, e, captureBoundary _, captureBoundary _, a, agree.symm ▸ b⟩
  | succ n ih =>
    obtain ⟨s, t, events, fromC, fromD, cTrace, dTrace⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨u, a, aAt, e, one, _, ea⟩ := nextStage i fromC
    obtain ⟨v, b, bAt, f, two, _, eb⟩ := nextStage i fromD
    have pair := callPair same i fromC.boundary fromD.boundary
    have equal : e = f := by rw [ea, eb, a.observations, b.observations, pair.1, pair.2]
    exact ⟨u, v, events ++ e, aAt, bAt, cTrace.append one, dTrace.append (equal.symm ▸ two)⟩

theorem serialPaired {base : Addr} {c d : Call base} (same : SamePublic c d) :
    ∃ outC outD events,
      BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events outC ∧
      BorrowedSailTrace (borrow base d.toInvocation.cpu).protected d.toInvocation.cpu events outD := by
  obtain ⟨s, t, events, a, b, left, right⟩ := pairedPrefix same 18 (by decide)
  have exitA : ReturnTail c.toInvocation s := ⟨a.pc, a.text, a.stack, a.saved⟩
  have exitB : ReturnTail d.toInvocation t := ⟨b.pc, b.text, b.stack, b.saved⟩
  obtain ⟨e, one, _, ea⟩ := exitA.counted a.returnArea (c.toInvocation.permissions.preserved a.perms)
  obtain ⟨f, two, _, eb⟩ := exitB.counted b.returnArea (d.toInvocation.permissions.preserved b.perms)
  have env : PublicFlow [0,2] s t := by
    refine ⟨a.pc.trans b.pc.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact zeroReg _ _
    · exact a.stack.trans ((congrArg (fun sp => sp - 688#64) same.stack).trans b.stack.symm)
  have pair : observePolyCode returnCode s = observePolyCode returnCode t := by
    rw [show returnCode = returnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic env (by decide +kernel)
  have agree := ea.trans (pair.trans eb.symm)
  exact ⟨_, _, events ++ e, left.append one, right.append (agree.symm ▸ two)⟩

theorem actualPaired {base : Addr} {c d : Call base} (same : SamePublic c d)
    (ec : c.Environment) (ed : d.Environment) :
    ∃ outC outD events, Scheduled c ec events outC ∧ Scheduled d ed events outD := by
  obtain ⟨_, _, events, left, right⟩ := serialPaired same
  obtain ⟨_, left, _, _⟩ := c.restore left
  obtain ⟨_, right, _, _⟩ := d.restore right
  obtain ⟨m, u, lu, gu, _, su⟩ := left.schedule ec.schedule 0 c.cpu (BorrowAgreement.refl _ _) ec.machine ec.board ec.initial
  obtain ⟨n, v, lv, gv, _, sv⟩ := right.schedule ed.schedule 0 d.cpu (BorrowAgreement.refl _ _) ed.machine ed.board ed.initial
  exact ⟨u, v, events, ⟨m, lu, gu, su⟩, ⟨n, lv, gv, sv⟩⟩

#print axioms actualPaired

end Crypto.Ed25519.PointAdd.RISCV64
