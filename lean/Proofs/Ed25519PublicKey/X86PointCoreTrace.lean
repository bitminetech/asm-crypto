import Proofs.Ed25519PublicKey.X86PointCallerTrace
import Proofs.Ed25519PublicKey.X86PointCallSequenceTrace
import Proofs.Ed25519PublicKey.X86PointLocalResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller callerStack move_effect)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess)

private theorem pointFragmentTrace {windows base authS authT s t code} (op : PointOperation)
    (a : PointAccess op (imageBase windows base (pointRoutine op)) authS s code)
    (b : PointAccess op (imageBase windows base (pointRoutine op)) authT t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ e, LinkedReplay windows base authS s e (run code s) ∧
      LinkedReplay windows base authT t e (run code t) ∧ e.length = code.length :=
  ⟨_, LinkedReplay.fromScalar (pointFetch windows base op) (scalarAccessTrace a),
    same.symm ▸ LinkedReplay.fromScalar (pointFetch windows base op) (scalarAccessTrace b), (scalarAccessTrace a).event_count⟩

theorem pointSaved_control (op : PointOperation) (s : Cpu) (live : s.ms = none) :
    (pointSaved op s).rip = s.rip + 17#64 ∧
    (pointSaved op s).regs.get .rsp = callerStack s (pointOwnFrame op) ∧
    (pointSaved op s).regs.get .rdi = s.regs.get .rdi ∧
    (pointSaved op s).regs.get .rsi = s.regs.get .rsi ∧
    (pointSaved op s).regs.get .rdx = s.regs.get .rdx ∧ (pointSaved op s).ms = none := by
  rw [show pointSaved op s = enteredCaller s (pointOwnFrame op) 7 from
    caller_enter_execution s (pointOwnFrame op) 7 live]
  simp (config := {decide := true}) [enteredCaller, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne, live]

theorem pointTarget_control (s : Cpu) (live : s.ms = none) :
    (run pointTargetCode s).rip = s.rip + 3#64 ∧
    (run pointTargetCode s).regs.get .rsp = s.regs.get .rsp ∧
    (run pointTargetCode s).regs.get .rbx = s.regs.get .rdi ∧
    (run pointTargetCode s).regs.get .rsi = s.regs.get .rsi ∧
    (run pointTargetCode s).regs.get .rdx = s.regs.get .rdx ∧ (run pointTargetCode s).ms = none := by
  have effect := move_effect s .rbx .rdi live
  have shape : run pointTargetCode s = step (Crypto.Poly1305.X86_64.move .rbx .rdi) s := rfl
  rw [shape, effect]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, live]

private theorem pointTarget_events {s t : Cpu} (pc : s.rip = t.rip) :
    observeScalarCode pointTargetCode s = observeScalarCode pointTargetCode t := by
  change ([(s.rip, ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, [])] : List Event) =
    [(t.rip, ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, [])]
  rw [pc]

set_option maxRecDepth 8192 in
theorem pointEntry_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (a : PointEntryPlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointEntryPlacement op (imageBase windows base (pointRoutine op)) authT t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rdi = t.regs.get .rdi) (left : s.regs.get .rsi = t.regs.get .rsi)
    (right : op = .addition → s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ events, LinkedReplay windows base authS s events (pointOperands op s) ∧
      LinkedReplay windows base authT t events (pointOperands op t) ∧
      (pointOperands op s).rip = (pointOperands op t).rip ∧
      (pointOperands op s).regs.get .rsp = (pointOperands op t).regs.get .rsp ∧
      (pointOperands op s).regs.get .rbx = (pointOperands op t).regs.get .rbx ∧ events.length ≤ 128 := by
  obtain ⟨_, savedS, savedT, savedCount⟩ := pointFragmentTrace op a.save b.save
    (callerEnter_tracePublic (pointOwnFrame op) 7 pc sp liveS liveT)
  have asv := pointSaved_control op s liveS
  have bsv := pointSaved_control op t liveT
  have prevPC := asv.1.trans ((congrArg (· + 17#64) pc).trans bsv.1.symm)
  have ptr := asv.2.1.trans ((congrArg (fun q => q - 48#64 - pointOwnFrame op) sp).trans bsv.2.1.symm)
  obtain ⟨_, setS, setT, setCount⟩ := pointFragmentTrace op a.setup b.setup (pointTarget_events prevPC)
  have argS := pointTarget_control (pointSaved op s) asv.2.2.2.2.2
  have argT := pointTarget_control (pointSaved op t) bsv.2.2.2.2.2
  have setupPC := argS.1.trans ((congrArg (· + 3#64) prevPC).trans argT.1.symm)
  have stack := argS.2.1.trans (ptr.trans argT.2.1.symm)
  have result := argS.2.2.1.trans (asv.2.2.1.trans (out.trans (bsv.2.2.1.symm.trans argT.2.2.1.symm)))
  have lhs := argS.2.2.2.1.trans (asv.2.2.2.1.trans (left.trans (bsv.2.2.2.1.symm.trans argT.2.2.2.1.symm)))
  have liveA := argS.2.2.2.2.2
  have liveB := argT.2.2.2.2.2
  obtain ⟨obs, leftPC, leftSPs, leftSPt, _, _, leftBufS, leftBufT, leftLiveS, leftLiveT⟩ :=
    snapshotWords_tracePublic .rsi 0 (by decide) setupPC stack lhs liveA liveB 16
  obtain ⟨_, copyS, copyT, copyCount⟩ := pointFragmentTrace op a.left b.left obs
  have throughS := (savedS.append setS).append copyS
  have throughT := (savedT.append setT).append copyT
  have sameSP := leftSPs.trans (stack.trans leftSPt.symm)
  have sameBuf := leftBufS.trans (result.trans leftBufT.symm)
  cases op
  · have rhs := argS.2.2.2.2.1.trans (asv.2.2.2.2.1.trans ((right rfl).trans (bsv.2.2.2.2.1.symm.trans argT.2.2.2.2.1.symm)))
    have rhsS := (snapshotWords_keepsRegister (pointTarget .addition s) .rsi 0 liveA .rdx (by decide) 16).1
    have rhsT := (snapshotWords_keepsRegister (pointTarget .addition t) .rsi 0 liveB .rdx (by decide) 16).1
    have rhsAgree := rhsS.trans (rhs.trans rhsT.symm)
    obtain ⟨obs, endPC, endSPs, endSPt, _, _, endBufS, endBufT, _, _⟩ :=
      snapshotWords_tracePublic .rdx 128 (by decide) leftPC sameSP rhsAgree leftLiveS leftLiveT 16
    obtain ⟨_, moreS, moreT, moreCount⟩ := pointFragmentTrace .addition (a.right rfl) (b.right rfl) obs
    exact ⟨_, throughS.append moreS, throughT.append moreT, endPC,
      endSPs.trans (sameSP.trans endSPt.symm), endBufS.trans (sameBuf.trans endBufT.symm),
      by simp only [List.length_append, savedCount, setCount, copyCount, moreCount]; decide +kernel⟩
  · exact ⟨_, throughS, throughT, leftPC, sameSP, sameBuf, by simp only [List.length_append, savedCount, setCount, copyCount]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointEntry_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (a : PointEntryPlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointEntryPlacement op (imageBase windows base (pointRoutine op)) authT t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rdi = t.regs.get .rdi) (left : s.regs.get .rsi = t.regs.get .rsi)
    (right : op = .addition → s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ events, LinkedReplay windows base authS s events (pointOperands op s) ∧
      LinkedReplay windows base authT t events (pointOperands op t) ∧
      (pointOperands op s).rip = (pointOperands op t).rip ∧
      (pointOperands op s).regs.get .rsp = (pointOperands op t).regs.get .rsp ∧
      (pointOperands op s).regs.get .rbx = (pointOperands op t).regs.get .rbx := by
  obtain ⟨ev, ps, pt, pc', sp', dst', _⟩ :=
    pointEntry_linkedTracePublic_count op a b pc sp out left right liveS liveT
  exact ⟨ev, ps, pt, pc', sp', dst'⟩

private theorem returnedFieldPC {op i base authS authT s t}
    (a : PointCallAccess op i base authS s) (b : PointCallAccess op i base authT t)
    (readS : PointOperandAccess (callAt op i) s (fieldCalled op i s))
    (readT : PointOperandAccess (callAt op i) t (fieldCalled op i t)) :
    (fieldCallReturned op i s).rip = (fieldCallReturned op i t).rip := by
  have fieldS := field_result a.field readS.ret
  have fieldT := field_result b.field readT.ret
  have branchS := (pointCall_replays op i base authS s a).branch
  have branchT := (pointCall_replays op i base authT t b).branch
  have site := congrArg (· + 5#64) (a.branch.site.trans b.branch.site.symm)
  exact fieldS.link.trans (branchS.returnWord.trans (site.trans (branchT.returnWord.symm.trans fieldT.link.symm)))

set_option maxRecDepth 8192 in
theorem pointCore_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (a : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT t)
    (readS : PointDataPlacement op s) (readT : PointDataPlacement op t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rdi = t.regs.get .rdi) (left : s.regs.get .rsi = t.regs.get .rsi)
    (right : op = .addition → s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ es, LinkedReplay windows base authS s es (pointReturned op s) ∧
      LinkedReplay windows base authT t es (pointReturned op t) ∧ es.length ≤ 131328 := by
  obtain ⟨_, startS, startT, _, workSP, workBuf, startCount⟩ := pointEntry_linkedTracePublic_count op a.entry b.entry
    pc sp out left right liveS liveT
  obtain ⟨_, fieldS, fieldT, fieldsCount⟩ := pointFieldSequence_linkedTracePublic_count op a b readS readT workSP workBuf _ (Nat.le_refl _)
  have stS := (prefix_keeps a readS _ (Nat.le_refl _)).1
  have stT := (prefix_keeps b readT _ (Nat.le_refl _)).1
  have sameSP := stS.trans (workSP.trans stT.symm)
  have positive : 0 < (pointCallList op).length := by cases op <;> decide
  let j : Fin (pointCallList op).length := ⟨(pointCallList op).length - 1, Nat.sub_lt positive (by decide)⟩
  have count : j.val + 1 = (pointCallList op).length := Nat.sub_add_cancel positive
  have worked (u : Cpu) : pointWorked op u = fieldCallReturned op j (pointFieldPrefix op u j.val) :=
    (congrArg (pointFieldPrefix op u) count.symm).trans (prefix_succ op u j)
  have samePC : (pointWorked op s).rip = (pointWorked op t).rip := by
    rw [worked s, worked t]
    exact returnedFieldPC (a.calls j) (b.calls j) (readS.read j) (readT.read j)
  have awake {auth u} (place : PointCorePlacement op (imageBase windows base (pointRoutine op)) auth u) :
      (pointWorked op u).ms = none := by
    have ret := place.ret
    unfold pointReturnCode Crypto.HMACSHA256.X86_64.returnCode at ret
    cases ret with
    | next first _ => exact first.live
  obtain ⟨_, retS, retT, retCount⟩ := pointFragmentTrace op a.ret b.ret (callerReturn_tracePublic (pointOwnFrame op) 7
    samePC sameSP (awake a) (awake b))
  refine ⟨_, (startS.append fieldS).append retS, (startT.append fieldT).append retT, ?_⟩
  have calls : (pointCallList op).length ≤ 32 := by cases op <;> decide +kernel
  have ret : (pointReturnCode op).length ≤ 128 := by cases op <;> decide +kernel
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem pointCore_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (a : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT t)
    (readS : PointDataPlacement op s) (readT : PointDataPlacement op t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rdi = t.regs.get .rdi) (left : s.regs.get .rsi = t.regs.get .rsi)
    (right : op = .addition → s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ es, LinkedReplay windows base authS s es (pointReturned op s) ∧
      LinkedReplay windows base authT t es (pointReturned op t) := by
  obtain ⟨ev, ps, pt, _⟩ := pointCore_linkedTracePublic_count op a b readS readT pc sp out left right liveS liveT
  exact ⟨ev, ps, pt⟩

private theorem pointOperands_stack (op : PointOperation) (s : Cpu) (live : s.ms = none) :
    (pointOperands op s).regs.get .rsp = callerStack s (pointOwnFrame op) := by
  have entered := pointSaved_control op s live
  have setup := pointTarget_control (pointSaved op s) entered.2.2.2.2.2
  have left := (snapshotWords_keepsRegister (pointTarget op s) .rsi 0
    setup.2.2.2.2.2 .rsp (by decide) 16)
  have copied : (pointLeft op s).regs.get .rsp = callerStack s (pointOwnFrame op) :=
    left.1.trans (setup.2.1.trans entered.2.1)
  cases op
  · have right := snapshotWords_keepsRegister (pointLeft .addition s) .rdx 128 left.2 .rsp (by decide) 16
    exact right.1.trans copied
  · exact copied

private theorem unwindFrame (sp frame : Val) :
    sp - 48#64 - frame + frame + 56#64 = sp + 8#64 := by
  rw [BitVec.sub_add_cancel, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem pointCore_returnStack {op base authority s} (place : PointCorePlacement op base authority s)
    (data : PointDataPlacement op s) (initial : s.ms = none) (running : (pointWorked op s).ms = none)
    (target : PointReturnCanonical op s) :
    (pointReturned op s).regs.get .rsp = s.regs.get .rsp + 8#64 := by
  have stack := (prefix_keeps place data _ (Nat.le_refl _)).1.trans (pointOperands_stack op s initial)
  unfold pointReturned pointReturnCode
  rw [Crypto.HMACSHA256.X86_64.return_run _ _ _ running target]
  have restored := (Crypto.HMACSHA256.X86_64.restored_stack_and_link (pointWorked op s) (pointOwnFrame op) 7).1
  rw [restored, show (pointWorked op s).regs.get .rsp = _ from stack, callerStack]
  exact unwindFrame _ _

end Crypto.Ed25519.PublicKey.X86_64
