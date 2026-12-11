import Proofs.Ed25519PointDouble.RISCV64Paired
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointEncode (fields)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePoly_eq
  scalarReturn_observedPublic observeAppend snapshotCode)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private theorem observed {code : List Op} {regs : List Reg} {s t : CPU}
    (ready : PublicFlow regs s t) (someFlow : (publicPath code regs).isSome = true) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp someFlow
  rw [observePoly_eq, observePoly_eq]
  exact (public_path flow ready).1

private theorem zeroReg (s t : CPU) : s.reg 0#5 = t.reg 0#5 := by
  exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm

private theorem initialPair {base : Addr} {c d : Call base} (same : SamePublic c d) :
    observePolyCode saveCode c.toInvocation.cpu ++ observePolyCode (snapshotCode 10#5 0 16) (saved c.toInvocation.cpu) =
      observePolyCode saveCode d.toInvocation.cpu ++ observePolyCode (snapshotCode 10#5 0 16) (saved d.toInvocation.cpu) := by
  have entryFlow : PublicFlow [0,2,10,11] c.toInvocation.cpu d.toInvocation.cpu := by
    refine ⟨c.toInvocation.entry.trans d.toInvocation.entry.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact same.stack
    · exact same.input
    · exact same.output
  have r := saved_regs c.toInvocation.cpu
  have q := saved_regs d.toInvocation.cpu
  have savedFlow : PublicFlow [0,2,10] (saved c.toInvocation.cpu) (saved d.toInvocation.cpu) := by
    refine ⟨r.2.2.2.trans (by rw [c.toInvocation.entry, q.2.2.2, d.toInvocation.entry]), ?_⟩
    intro x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact zeroReg _ _
    · exact r.1.trans ((congrArg (fun s => s - 496#64) same.stack).trans q.1.symm)
    · exact r.2.1.trans (same.input.trans q.2.1.symm)
  have left : observePolyCode saveCode c.toInvocation.cpu = observePolyCode saveCode d.toInvocation.cpu :=
    observed entryFlow (by decide +kernel)
  have right : observePolyCode (snapshotCode 10#5 0 16) (saved c.toInvocation.cpu) =
      observePolyCode (snapshotCode 10#5 0 16) (saved d.toInvocation.cpu) :=
    observed savedFlow (by decide +kernel)
  rw [left, right]

private theorem callPair {base : Addr} {c d : Call base} (same : SamePublic c d)
    {s t : CPU} (i : Cursor) (a : StageBoundary c.toInvocation s i) (b : StageBoundary d.toInvocation t i) :
    observePolyCode (callCode i) s = observePolyCode (callCode i) t ∧
      observePolyCode (childProgram (stage i).operation) (called i s) =
        observePolyCode (childProgram (stage i).operation) (called i t) := by
  have addr : s.pc = t.pc := a.pc.trans b.pc.symm
  have sp : s.reg 2#5 = t.reg 2#5 :=
    a.stack.trans ((congrArg (fun sp => sp - 496#64) same.stack).trans b.stack.symm)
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
    have slot : ∀ x : Slot, SlotAddress s x = SlotAddress t x := by
      intro x
      cases x
      · exact congrArg (· + _) sp
      · exact congrArg (· + _) target
    intro k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact l.stack.trans (sp.trans r.stack.symm)
    · exact l.left.trans ((slot _).trans r.left.symm)
    · exact l.right.trans ((slot _).trans r.right.symm)
    · exact l.result.trans ((slot _).trans r.result.symm)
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

private theorem extendPair {base : Addr} {c : Invocation base} {n : Nat} (prior : Progress c n)
    (within : n + 1 ≤ 14) :
    ∃ (out : Progress c (n+1)), ∃ tail,
      out.events = prior.events ++ tail ∧
      tail = observePolyCode (callCode ⟨n, by omega⟩) prior.cpu ++
        observePolyCode (childProgram (stage ⟨n, by omega⟩).operation) (called ⟨n, by omega⟩ prior.cpu) := by
  let i : Cursor := ⟨n, by omega⟩
  obtain ⟨out, step, indexed, events, run, count, description⟩ := nextStage i prior.index
  let h : Fin (n+1+1) → Values := Fin.lastCases (values out) prior.history
  refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, fun _ => step.status,
    _, prior.execution.append run, ?_⟩, events, rfl, ?_⟩
  · rw [show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl]
    exact (Fin.lastCases_castSucc ..).trans prior.start
  · intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro range
      have next : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      simp only [h, next, Fin.lastCases_castSucc, Fin.lastCases_last, prior.current]
      exact ⟨step.field, step.keepsValue prior.index.boundary⟩
    · intro range
      have next : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simpa only [h, next, Fin.lastCases_castSucc] using prior.advances j range
  · rw [List.length_append]
    have limit : stageBudget n = 4 + (match (stage i).operation with | .multiply => 236 | .add => 54 | .sub => 55) :=
      dif_pos i.isLt
    exact Nat.add_le_add prior.cost (limit.symm ▸ count)
  · rw [description, step.observations]

private theorem pairedProgress {base : Addr} {c d : Call base} (same : SamePublic c d)
    (n : Nat) (within : n ≤ 14) :
    ∃ (a : Progress c.toInvocation n) (b : Progress d.toInvocation n), a.events = b.events := by
  induction n with
  | zero =>
    obtain ⟨e, ea, ecost, eShape⟩ := captured_counted c.toInvocation
    obtain ⟨f, fa, fcost, fShape⟩ := captured_counted d.toInvocation
    exact ⟨⟨_, fun _ => values (capturedCPU c.toInvocation.cpu), rfl, rfl, fun k => k.elim0,
      captureBoundary _, fun h => (by omega : False).elim, e, ea, ecost.le⟩,
      ⟨_, fun _ => values (capturedCPU d.toInvocation.cpu), rfl, rfl, fun k => k.elim0,
      captureBoundary _, fun h => (by omega : False).elim, f, fa, fcost.le⟩,
      eShape.trans ((initialPair same).trans fShape.symm)⟩
  | succ n ih =>
    obtain ⟨a, b, common⟩ := ih (by omega)
    obtain ⟨a', p, ap, pShape⟩ := extendPair a within
    obtain ⟨b', q, bq, qShape⟩ := extendPair b within
    have pair := callPair same ⟨n, by omega⟩ a.index.boundary b.index.boundary
    exact ⟨a', b', by rw [ap, bq, common, pShape, qShape, pair.1, pair.2]⟩

private theorem completePair {base : Addr} {c : Invocation base}
    (endOfCalls : Progress c 14) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events out ∧
      events.length ≤ 2332 ∧ SerialResult c out ∧ events = endOfCalls.events ++ observePolyCode returnCode endOfCalls.cpu := by
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have tail : ReturnTail c s := ⟨endAt.pc, endAt.text, endAt.stack, endAt.saved⟩
  have back := tail.effect (endOfCalls.status (by decide))
  obtain ⟨endEvents, endRun, count, description⟩ :=
    tail.counted endAt.returnArea (c.permissions.preserved endAt.perms)
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have actual := stages_result endOfCalls.history advance
  have lastIndex : (14 : Fin 15) = Fin.last 14 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, captureValues c, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.memory]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid coords
  refine ⟨returned s, _, ran, ?_, ⟨coords, proved.1, proved.2, back.status, back.stack, back.pc, back.saved, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, count]
    have budget14 : budget 14 = 2317 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget14] at compute
    omega
  · intro r held
    refine (show (returned s).reg r = s.reg r from ?_).trans (endAt.platform r held)
    unfold returned
    apply Crypto.Ed25519.FePow.RISCV64.execute_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  · intro p apart
    exact ran.keepsUnwritable p (Bool.eq_false_iff.mpr (fun h => apart (c.permissions.write p h)))
  · rw [description]

theorem pointMulPaired {base : Addr} {c d : Call base} (same : SamePublic c d) :
    ∃ outC outD events,
      BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events outC ∧
      BorrowedSailTrace (borrow base d.toInvocation.cpu).protected d.toInvocation.cpu events outD ∧
      events.length ≤ 2332 ∧ SerialResult c.toInvocation outC ∧ SerialResult d.toInvocation outD := by
  obtain ⟨a, b, common⟩ := pairedProgress same 14 (by decide)
  obtain ⟨u, e, left, cost, valueC, ea⟩ := completePair a
  obtain ⟨v, f, right, _, valueD, eb⟩ := completePair b
  have env : PublicFlow [0,2] a.cpu b.cpu := by
    refine ⟨a.index.pc.trans b.index.pc.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact zeroReg _ _
    · exact a.index.stack.trans ((congrArg (fun sp => sp - 496#64) same.stack).trans b.index.stack.symm)
  have pair : observePolyCode returnCode a.cpu = observePolyCode returnCode b.cpu := by
    rw [show returnCode = returnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic env (by decide +kernel)
  have agree : e = f := by rw [ea, eb, common, pair]
  exact ⟨u, v, e, left, agree.symm ▸ right, cost, valueC, valueD⟩

#print axioms pointMulPaired

end Crypto.Ed25519.PointDouble.RISCV64
