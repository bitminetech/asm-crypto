import Proofs.Ed25519Verify.ARM64ChildArgs
import Proofs.Ed25519Verify.ARM64Cursor

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open private PreludeInput.rootOwns from Proofs.Ed25519Verify.ARM64Prelude

theorem RootCursor.dispatch {base scope root before text stage}
    (cursor : RootCursor base scope root before (stageStart stage))
    (q : PreludeInput base scope root text) (ordinary : stage ≠ .decode)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ entry, Schedule env tick ⟨before, fpcr⟩ (dispatchTrace stage base before.sp) ⟨entry, fpcr⟩ ∧
      RootCursor base scope root entry (stageTarget stage) ∧ ChildArgs stage base before entry ∧
      SameCellsOn scope.protected before.mem entry.mem := by
  obtain ⟨entry, trace, native, _, projection, cells, access, shape⟩ :=
    dispatch_scheduled stage cursor.pc cursor.live (cursor.code q) (PreludeInput.rootOwns q) env tick
  have call := childArgs_transfer stage cursor.pc projection
  have run := Schedule.ofLocal native access fpcr
  exact ⟨entry, shape ▸ run, cursor.advance q run call.pc (call.live.trans cursor.live) call.sp
    (call.preserved ordinary) call.platform (fun p owned _ => (cells p owned).symm), call, cells⟩

theorem RootCursor.dispatchPair {base scopeL scopeR rootL rootR beforeL beforeR text stage}
    (left : RootCursor base scopeL rootL beforeL (stageStart stage))
    (right : RootCursor base scopeR rootR beforeR (stageStart stage))
    (q : PreludeInput base scopeL rootL text) (r : PreludeInput base scopeR rootR text)
    (ordinary : stage ≠ .decode) (sp : rootL.sp = rootR.sp)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    let trace := dispatchTrace stage base beforeL.sp
    ∃ entryL entryR,
      Schedule envL tickL ⟨beforeL, fpcrL⟩ trace ⟨entryL, fpcrL⟩ ∧
      Schedule envR tickR ⟨beforeR, fpcrR⟩ trace ⟨entryR, fpcrR⟩ ∧
      RootCursor base scopeL rootL entryL (stageTarget stage) ∧
      RootCursor base scopeR rootR entryR (stageTarget stage) ∧
      ChildArgs stage base beforeL entryL ∧ ChildArgs stage base beforeR entryR ∧
      SameCellsOn scopeL.protected beforeL.mem entryL.mem ∧
      SameCellsOn scopeR.protected beforeR.mem entryR.mem := by
  obtain ⟨a, ap, ac, ab, ax⟩ := left.dispatch q ordinary envL tickL fpcrL
  obtain ⟨b, bp, bc, bb, bx⟩ := right.dispatch r ordinary envR tickR fpcrR
  have address : beforeL.sp = beforeR.sp := left.sp.trans ((congrArg (· - 704#64) sp).trans right.sp.symm)
  exact ⟨a, b, ap, address.symm ▸ bp, ac, bc, ab, bb, ax, bx⟩

end Crypto.Ed25519.Verify.ARM64
