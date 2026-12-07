import Proofs.SHA512Blocks.RISCV64ExtraFinalHandoff
import Proofs.SHA512Blocks.RISCV64SeedFinalFrame

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave execute)
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)

def padInstructions (length : Nat) := 127 - length % 128
def paddedState (s : CPU) (length : Nat) := seedPadGuard.step (runSeedZeroPad (execute seedFinalPrefix s) (padInstructions length))
def selected (s : CPU) (length : Nat) := execute chooseShortCode (paddedState s length)
def lengthSite (s : CPU) (length : Nat) :=
  if length % 128 < 112 then selected s length else extraCleared (selected s length)
def encodeStart (s : CPU) := lengthRun lengthSetup s
def encodeDone (s : CPU) := runLengthStores (encodeStart s) 8
def endianStart (s : CPU) := execute lengthReverseSetup (encodeDone s)
def sealedLength (s : CPU) := runLengthReverse (endianStart s) 4
def lastBuffers (s : CPU) := execute passBuffersCode (sealedLength s)
def lastEntry (s : CPU) := execute shortCallCode (lastBuffers s)
def lastReturned (s : CPU) := returned (lastEntry s) 1
abbrev lastDigest (s : CPU) := execute resetIndexCode (lastReturned s)
def emitFinal (s : CPU) := emitDigest (execute resetIndexCode s) 8
def emitted (s : CPU) := emitFinal (lastReturned s)
def finalClosingAny (s : CPU) (length : Nat) := execute seedFinalizeStatus (emitted (lengthSite (seedFinalizeEntered s) length))
def finalDone (s : CPU) (length : Nat) := execute (callerLeave 0) (finalClosingAny s length)

structure FinalPreparePlacement (s : CPU) (length : Nat) where
  entry : Part seedFinalPrefixImage seedFinalPrefix s
  guard : ∀ i ≤ padInstructions length, Part seedPadGuardImage [seedPadGuard] (runSeedZeroPad (execute seedFinalPrefix s) i)
  pad : ∀ i < padInstructions length, Part seedPadBodyImage seedPadBody
    (seedPadGuard.step (runSeedZeroPad (execute seedFinalPrefix s) i))
  choose : Part chooseShortImage chooseShortCode (paddedState s length)
  extra : 112 ≤ length % 128 → ExtraPlacement (selected s length)

structure LastPlacement (s : CPU) where
  length : Part lengthSetupImage lengthSetupCore s
  octets : ∀ i : Fin 8, LengthStorePlacement (runLengthStores (encodeStart s) i.val)
  reverseSetup : Part lengthReverseSetupImage lengthReverseSetup (encodeDone s)
  reversal : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse (endianStart s) i.val)
  buffers : Part passBuffersImage passBuffersCode (sealedLength s)
  call : Part shortCallImage shortCallCode (lastBuffers s)
  compressor : Subcall (lastEntry s) 1#64
  reset : Part resetIndexImage resetIndexCode (lastReturned s)
  digest : DigestPlacement (lastDigest s)

structure FinalPlacement (s : CPU) (length : Nat) where
  save : Part seedFinalizeFrameImage (callerEnter 0) s
  prepare : FinalPreparePlacement (seedFinalizeEntered s) length
  last : LastPlacement (lengthSite (seedFinalizeEntered s) length)
  status : Part seedFinalizeStatusImage seedFinalizeStatus (emitted (lengthSite (seedFinalizeEntered s) length))
  restore : Part seedFinalizeReturnImage (callerLeave 0) (finalClosingAny s length)

set_option maxRecDepth 8192 in
private theorem toSelection {scope : BorrowScope} {s : CPU} {length : Nat} (g : FinalPreparePlacement s length) :
    ScopedSeedPhase scope s (selected s length) := by
  let start := execute seedFinalPrefix s
  let n := padInstructions length
  have front := finalPrefix_borrowed (scope := scope) s g.entry
  have padding := ScopedSeedPhase.loop (scope := scope) n (runSeedZeroPad start) (fun i => by
    have guard := padGuard_borrowed (scope := scope) (runSeedZeroPad start i.val) (g.guard i.val (Nat.le_of_lt i.isLt))
    rw [padGuard_state] at guard
    have move := padBody_borrowed (scope := scope) _ (g.pad i.val i.isLt)
    rw [padCycle_step] at move
    exact guard.trans move)
  have stop := padGuard_borrowed (scope := scope) _ (g.guard n (Nat.le_refl n))
  rw [padGuard_state] at stop
  have choose : ScopedSeedPhase scope (paddedState s length) (selected s length) :=
    ScopedSeedPhase.segment g.choose chooseShort_checked.1 chooseShort_checked.2 chooseShort_bound
  exact front.trans (padding.trans (stop.trans choose))

set_option maxRecDepth 8192 in
private theorem finalPrepare_borrowed {scope : BorrowScope} {s : CPU} {length : Nat} (g : FinalPreparePlacement s length)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (lengthSite s length) := by
  obtain ⟨a, start⟩ := BorrowedPhase.fromSeed (toSelection g) rights
  by_cases short : length % 128 < 112
  · rw [lengthSite, if_pos short]
    exact ⟨a, start⟩
  · rw [lengthSite, if_neg short]
    obtain ⟨b, after⟩ := extraFinal_borrowed (g.extra (by omega)) (rights.preserved start.permissions)
    exact ⟨a ++ b, start.append after⟩

set_option maxRecDepth 8192 in
private theorem beforeLast {scope : BorrowScope} {s : CPU} (g : LastPlacement s) :
    ScopedSeedPhase scope s (lastEntry s) := by
  have length : ScopedSeedPhase scope s (encodeStart s) := by
    unfold encodeStart
    rw [← lengthSetupCore_effect]
    exact lengthSetup_borrowed _ g.length
  have write : ScopedSeedPhase scope (encodeStart s) (encodeDone s) :=
    ScopedSeedPhase.loop 8 (runLengthStores (encodeStart s)) (fun i => lengthStore_borrowed _ (g.octets i))
  have setup : ScopedSeedPhase scope (encodeDone s) (endianStart s) := lengthReverseSetup_borrowed _ g.reverseSetup
  have reverse : ScopedSeedPhase scope (endianStart s) (sealedLength s) :=
    ScopedSeedPhase.loop 4 (runLengthReverse (endianStart s)) (fun i => lengthReverseCycle_borrowed _ (g.reversal i))
  have buffers : ScopedSeedPhase scope (sealedLength s) (lastBuffers s) :=
    ScopedSeedPhase.segment g.buffers passBuffersCheck.1 passBuffersCheck.2 passBuffersBound
  have dispatch : ScopedSeedPhase scope (lastBuffers s) (lastEntry s) := shortCall_borrowed _ g.call
  exact length.trans (write.trans (setup.trans (reverse.trans (buffers.trans dispatch))))

set_option maxRecDepth 8192 in
private theorem last_borrowed {scope : BorrowScope} {s : CPU} (g : LastPlacement s)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (emitted s) := by
  obtain ⟨a, arrive⟩ := BorrowedPhase.fromSeed (beforeLast g) rights
  have ready := rights.preserved arrive.permissions
  obtain ⟨b, native, _, _⟩ := g.compressor.publicTrace g.compressor ready ready ⟨rfl, fun _ _ => rfl⟩
  have reset : ScopedSeedPhase scope (lastReturned s) (lastDigest s) :=
    ScopedSeedPhase.segment g.reset resetIndexCheck.1 resetIndexCheck.2 resetIndexBound
  have emit : ScopedSeedPhase scope (lastDigest s) (emitted s) := digest_borrowed _ g.digest
  obtain ⟨c, finish⟩ := BorrowedPhase.fromSeed (reset.trans emit) (ready.preserved native.permissions)
  exact ⟨a ++ b ++ c, (arrive.append native).append finish⟩

set_option maxRecDepth 8192 in
theorem final_borrowed {scope : BorrowScope} {s : CPU} {length : Nat} (g : FinalPlacement s length)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (finalDone s length) := by
  have save : ScopedSeedPhase scope s (seedFinalizeEntered s) :=
    ScopedSeedPhase.segment g.save seedFinalize_frame_checked.1 seedFinalize_frame_checked.2 seedFinalizeFrame_decode
  obtain ⟨a, opened⟩ := BorrowedPhase.fromSeed save rights
  have room := rights.preserved opened.permissions
  obtain ⟨b, prepared⟩ := finalPrepare_borrowed g.prepare room
  have right := room.preserved prepared.permissions
  obtain ⟨c, digest⟩ := last_borrowed g.last right
  have status : ScopedSeedPhase scope (emitted (lengthSite (seedFinalizeEntered s) length)) (finalClosingAny s length) :=
    ScopedSeedPhase.segment g.status seedFinalize_status_checked.1 seedFinalize_status_checked.2 seedFinalizeStatus_decode
  have restore : ScopedSeedPhase scope (finalClosingAny s length) (finalDone s length) :=
    ScopedSeedPhase.segment g.restore seedFinalize_leave_checked.1 seedFinalize_leave_checked.2 seedFinalizeLeave_decode
  obtain ⟨d, finish⟩ := BorrowedPhase.fromSeed (status.trans restore) (right.preserved digest.permissions)
  exact ⟨a ++ b ++ c ++ d, ((opened.append prepared).append digest).append finish⟩

end Crypto.SHA512Blocks.RISCV64.Caller
