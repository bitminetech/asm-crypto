import Proofs.Ed25519FePow.X86Exit
import Proofs.Ed25519FePow.X86LoopTrace
import Proofs.Ed25519PublicKey.X86PowerBoundaryTrace

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.Ed25519.PublicKey.X86_64
  (blockObservation_eq_scalar callerEnter_tracePublic callerReturn_tracePublic fieldAt observeScalarCode
    powerInit powerInit_observed powerOutputCode powerOutput_observed powerRestore powerSave
    snapshotWords snapshotWords_tracePublic twoRegisterMoves_observed)
open EthLib.Base.ByteOrder (ofLE)

private theorem save_view (s : Cpu) (live : s.ms = none) :
    let saved := powerSaved s
    saved.rip = s.rip + 14#64 ∧ saved.regs.get .rsp = callerStack s 72#64 ∧
      saved.regs.get .rdi = s.regs.get .rdi ∧ saved.ms = none := by
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have entered := entered_caller_state s 72#64 4
  change (powerSaved s).rip = _ ∧ _
  rw [shape]
  exact ⟨entered.2.1, by rw [entered.2.2.1, Regs.get_set_same],
    by rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)], entered.1.trans live⟩

private theorem args_view (s : Cpu) (live : s.ms = none) :
    let next := run powerArguments s
    next.regs.get .rsp = s.regs.get .rsp ∧ next.regs.get .rdi = s.regs.get .rdi ∧ next.ms = none := by
  have args := argument_moves s live
  have regs : (run powerArguments s).regs = (s.regs.set .rbx (s.regs.get .rdx)).set .r13 (s.regs.get .rsi) := args.1
  exact ⟨by rw [regs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)],
    by rw [regs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)], args.2.2⟩

set_option maxRecDepth 8192 in
private theorem entry_matched {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (left : EntryRun base a.stackAuthority a.cpu) (right : EntryRun base b.stackAuthority b.cpu) :
    ∃ events, LinkedReplay base a.stackAuthority a.cpu events (powerEntered a.cpu) ∧
      LinkedReplay base b.stackAuthority b.cpu events (powerEntered b.cpu) ∧ events.length ≤ 32 := by
  have pc := a.entry.trans b.entry.symm
  have observed := callerEnter_tracePublic 72 4 pc same.stack a.live b.live
  obtain ⟨_, saveA, saveB, saves⟩ := scalar_matched left.save right.save observed
  have va := save_view a.cpu a.live
  have vb := save_view b.cpu b.live
  have savedPC := va.1.trans ((congrArg (· + 14#64) pc).trans vb.1.symm)
  have savedSP := va.2.1.trans ((congrArg (fun s : Val => s - 48#64 - 72#64) same.stack).trans vb.2.1.symm)
  have moved : observeScalarCode powerArguments (powerSaved a.cpu) =
      observeScalarCode powerArguments (powerSaved b.cpu) := by
    rw [← blockObservation_eq_scalar, ← blockObservation_eq_scalar]
    exact twoRegisterMoves_observed .rbx .rdx .r13 .rsi va.2.2.2 vb.2.2.2 savedPC
  obtain ⟨_, moveA, moveB, moves⟩ := scalar_matched left.moves right.moves moved
  have ma := args_view (powerSaved a.cpu) va.2.2.2
  have mb := args_view (powerSaved b.cpu) vb.2.2.2
  have copiedPC := (moved_pc _ va.2.2.2).trans ((congrArg (· + 6#64) savedPC).trans (moved_pc _ vb.2.2.2).symm)
  have copiedSP := ma.1.trans (savedSP.trans mb.1.symm)
  have copiedAddr := ma.2.1.trans (va.2.2.1.trans (same.source.trans (mb.2.1.trans vb.2.2.1).symm))
  obtain ⟨snapped, position, spA, spB, _, _, _, _, liveA, liveB⟩ :=
    snapshotWords_tracePublic .rdi 0 (by decide) copiedPC copiedSP copiedAddr ma.2.2 mb.2.2 4
  obtain ⟨_, copyA, copyB, copies⟩ := scalar_matched left.snapshot right.snapshot snapped
  have seed : observeScalarCode powerInit (powerSnapshot a.cpu) = observeScalarCode powerInit (powerSnapshot b.cpu) := by
    have liveLeft : (powerSnapshot a.cpu).ms = none := liveA
    have liveRight : (powerSnapshot b.cpu).ms = none := liveB
    have commonPC : (powerSnapshot a.cpu).rip = (powerSnapshot b.cpu).rip := position
    have leftStack : (powerSnapshot a.cpu).regs.get .rsp = (powerSnapshotStart a.cpu).regs.get .rsp := spA
    have rightStack : (powerSnapshot b.cpu).regs.get .rsp = (powerSnapshotStart b.cpu).regs.get .rsp := spB
    have sameStack : (powerSnapshotStart a.cpu).regs.get .rsp = (powerSnapshotStart b.cpu).regs.get .rsp := copiedSP
    rw [← blockObservation_eq_scalar, ← blockObservation_eq_scalar, powerInit_observed _ liveLeft,
      powerInit_observed _ liveRight, commonPC, leftStack, rightStack, sameStack]
  obtain ⟨_, initA, initB, initializes⟩ := scalar_matched left.init right.init seed
  have allA := (saveA.append moveA).append (copyA.append initA)
  have allB := (saveB.append moveB).append (copyB.append initB)
  exact ⟨_, (setup_code a.cpu).symm ▸ allA, (setup_code b.cpu).symm ▸ allB,
    by simp only [List.length_append, saves, moves, copies, initializes]; decide +kernel⟩

private theorem access_live {base auth s i tail} (p : PowerAccess base auth s (i :: tail)) : s.ms = none := by
  cases p with | next first _ => exact first.live

private theorem after_zero {s : Cpu} {base : Val} {auth : Authority} (p : PowerAccess base auth s [successStatus]) :
    let out := step successStatus s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 2#64 ∧ out.ms = none :=
  (status_view s (access_live p)).2

attribute [local irreducible] powerFinished

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem copy_returns {base : Val} {auth other : Authority} {sa sb : Cpu}
    (leftCopy : PowerAccess base auth sa powerOutputCode) (rightCopy : PowerAccess base other sb powerOutputCode)
    (leftZero : PowerAccess base auth (powerCopied sa) [successStatus])
    (rightZero : PowerAccess base other (powerCopied sb) [successStatus])
    (leftRestore : PowerAccess base auth (powerStatus sa) powerRestore)
    (rightRestore : PowerAccess base other (powerStatus sb) powerRestore)
    (copiedPC : (powerCopied sa).rip = (powerCopied sb).rip)
    (leftStack : (powerCopied sa).regs.get .rsp = sa.regs.get .rsp)
    (rightStack : (powerCopied sb).regs.get .rsp = sb.regs.get .rsp)
    (matched : PublicLoopState sa sb) (liveA : sa.ms = none) (liveB : sb.ms = none) :
    ∃ events, LinkedReplay base auth sa events (powerReturned sa) ∧
      LinkedReplay base other sb events (powerReturned sb) ∧ events.length ≤ 32 := by
  have output : observeScalarCode powerOutputCode sa = observeScalarCode powerOutputCode sb := by
    rw [← blockObservation_eq_scalar, ← blockObservation_eq_scalar, powerOutput_observed _ liveA,
      powerOutput_observed _ liveB, matched.pc, matched.stack, matched.output]
  obtain ⟨_, copyA, copyB, copied⟩ := scalar_matched leftCopy rightCopy output
  have beforeZero : observeScalarCode [successStatus] (powerCopied sa) = observeScalarCode [successStatus] (powerCopied sb) := by
    change [((powerCopied sa).rip, successStatus, [])] = [((powerCopied sb).rip, successStatus, [])]
    rw [copiedPC]
  obtain ⟨_, zeroA, zeroB, cleared⟩ := scalar_matched leftZero rightZero beforeZero
  have va := after_zero leftZero
  have vb := after_zero rightZero
  have afterPC := va.2.1.trans ((congrArg (· + 2#64) copiedPC).trans vb.2.1.symm)
  have afterSP : (powerStatus sa).regs.get .rsp = (powerStatus sb).regs.get .rsp :=
    va.1.trans (leftStack.trans (matched.stack.trans (vb.1.trans rightStack).symm))
  have ret := callerReturn_tracePublic 72#64 4 afterPC afterSP va.2.2 vb.2.2
  obtain ⟨_, retA, retB, restored⟩ := scalar_matched leftRestore rightRestore ret
  exact ⟨_, (copyA.append zeroA).append retA, (copyB.append zeroB).append retB,
    by simp only [List.length_append, copied, cleared, restored]; decide +kernel⟩

def instructionBound : Nat := 255 * 8256 + 128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem matched_call {base : Val} {a b : Invocation base} (same : SamePublic a b) (left : Finished a) (right : Finished b) :
    ∃ events, LinkedReplay base a.auth a.cpu events (powerReturned (powerFinished base a.cpu)) ∧
      LinkedReplay base b.auth b.cpu events (powerReturned (powerFinished base b.cpu)) ∧ events.length ≤ instructionBound := by
  let startA := run_entry a.entryMemory
  let startB := run_entry b.entryMemory
  have va := setup_from_caller a.cpu a.live a.inputApart
  have vb := setup_from_caller b.cpu b.live b.inputApart
  have initialStack : (powerEntered a.cpu).regs.get .rsp = (powerEntered b.cpu).regs.get .rsp :=
    startA.stack.trans ((congrArg (fun ptr : Val => ptr - 48#64 - 72#64) same.stack).trans startB.stack.symm)
  have began : PublicLoopState (powerEntered a.cpu) (powerEntered b.cpu) :=
    ⟨startA.pc.trans startB.pc.symm, initialStack,
      va.table.trans (same.exponentAddress.trans vb.table.symm), va.target.trans (same.destination.trans vb.target.symm)⟩
  obtain ⟨_, headA, headB, headCount⟩ := entry_matched same startA startB
  let ra := run_power a
  let rb := run_power b
  have exponent := congrArg ofLE same.exponent
  obtain ⟨_, loopA, loopB, loopAgrees, loopCount⟩ := loop_matched (base := base) began 255 (by decide)
    ra.placements (exponent.symm ▸ rb.placements) ra.loopLive rb.loopLive
  have shape (u : Cpu) : powerFinished base u = powerLoop base (powerEntered u) 255 := by unfold powerFinished; rfl
  have done : PublicLoopState (powerFinished base a.cpu) (powerFinished base b.cpu) :=
    (congrArg₂ PublicLoopState (shape a.cpu) (shape b.cpu)).mpr loopAgrees
  obtain ⟨_, tailA, tailB, tailCount⟩ := copy_returns (base := base) (auth := a.auth) (other := b.auth)
    (sa := powerFinished base a.cpu) (sb := powerFinished base b.cpu)
    left.copy right.copy left.zero right.zero left.restore right.restore (left.copyPC.trans right.copyPC.symm)
    left.copyStack right.copyStack done ra.live rb.live
  have headA' := headA.weaken (other := a.auth) (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have headB' := headB.weaken (other := b.auth) (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have loopA' := loopA.weaken (other := a.auth) (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have loopB' := loopB.weaken (other := b.auth) (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have tailA' := (congrArg (fun last => LinkedReplay base a.auth last _ (powerReturned (powerFinished base a.cpu))) (shape a.cpu)).mp tailA
  have tailB' := (congrArg (fun last => LinkedReplay base b.auth last _ (powerReturned (powerFinished base b.cpu))) (shape b.cpu)).mp tailB
  exact ⟨_, (headA'.append loopA').append tailA', (headB'.append loopB').append tailB',
    by simp only [List.length_append, instructionBound]; omega⟩

end Crypto.Ed25519.FePow.X86_64
