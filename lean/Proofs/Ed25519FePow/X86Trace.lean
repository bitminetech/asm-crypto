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
  exact ⟨by rw [args.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)],
    by rw [args.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)], args.2.2⟩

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
  have copiedPC : (powerCopied sa).rip = (powerCopied sb).rip := left.copyPC.trans right.copyPC.symm
  have beforeZero : observeScalarCode [successStatus] (powerCopied sa) = observeScalarCode [successStatus] (powerCopied sb) := by
    change [((powerCopied sa).rip, successStatus, [])] = [((powerCopied sb).rip, successStatus, [])]
    rw [copiedPC]
  obtain ⟨_, zeroA, zeroB, cleared⟩ := scalar_matched left.zero right.zero beforeZero
  have va := after_zero left.zero
  have vb := after_zero right.zero
  have afterPC := va.2.1.trans ((congrArg (· + 2#64) copiedPC).trans vb.2.1.symm)
  have afterSP : (powerStatus sa).regs.get .rsp = (powerStatus sb).regs.get .rsp :=
    va.1.trans (left.copyStack.trans (matched.stack.trans (right.copyStack.trans vb.1).symm))
  have ret := callerReturn_tracePublic 72#64 4 afterPC afterSP va.2.2 vb.2.2
  obtain ⟨_, retA, retB, restored⟩ := scalar_matched left.restore right.restore ret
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
  obtain ⟨_, loopA, loopB, loopAgrees, loopCount⟩ := loop_matched began 255 (by decide)
    ra.placements (exponent.symm ▸ rb.placements) ra.loopLive rb.loopLive
  obtain ⟨_, tailA, tailB, tailCount⟩ := copy_returns left right loopAgrees ra.live rb.live
  have headA' := headA.weaken (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have headB' := headB.weaken (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have loopA' := loopA.weaken (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have loopB' := loopB.weaken (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  exact ⟨_, (headA'.append loopA').append tailA, (headB'.append loopB').append tailB,
    by simp only [List.length_append, instructionBound]; omega⟩

end Crypto.Ed25519.FePow.X86_64
