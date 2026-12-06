import Proofs.Ed25519PublicKey.ARM64PointResources
import Proofs.Ed25519PublicKey.ARM64MulOperandBinding

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] mulDoubleEntry mulAddEntry mulDoubled mulPrefix mulEntered publicKeyMultiplyEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulRound_resources {base s root} (place : MulRoundPlacement base s)
    (native : MulRoundExecution base s)
    (available : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 768#64) (grant : PointStackGrants root s) :
    MulRoundResources s := by
  have doubleSP := (mulDoubleEntry_geometry s).2
  obtain ⟨doubleFrame, doubleCopy, _, doubleReturn⟩ :=
    pointResources_fromStack place.double native.double available aligned (doubleSP.trans stack)
      ((doubleOperand s).trans doubleSP.symm) (by intro impossible; cases impossible)
      (grant.transport native.linkedDoubleEntry)
  have doubleSnapshot := pointOperands_geometry .doubling (mulDoubleEntry s) doubleFrame doubleCopy
    (by intro impossible; cases impossible)
  have restored := pointReturned_stack place.double doubleReturn doubleSnapshot.1
  have doubledSP : (mulDoubled s).sp = s.sp := by
    unfold mulDoubled
    exact restored.trans doubleSP
  have addSP := (mulAddEntry_geometry s).2
  have addSource : (mulAddEntry s).readReg64 .x1 = (mulDoubled s).sp ∧
      (mulAddEntry s).readReg64 .x2 = (mulDoubled s).sp + 256#64 := by
    unfold mulAddEntry mulAddSite
    exact addOperands (mulDoubled s)
  obtain ⟨addFrame, addLeft, addRight, addReturn⟩ :=
    pointResources_fromStack place.add native.add available aligned (addSP.trans (doubledSP.trans stack))
      (addSource.1.trans addSP.symm) (fun _ => addSource.2.trans (congrArg (· + 256#64) addSP.symm))
      (grant.transport native.linkedAddEntry)
  exact ⟨doubleFrame, doubleCopy, doubleReturn, addFrame, addLeft, addRight rfl, addReturn⟩

private theorem mulPrefix_zero (s : Arm64.State) : mulPrefix s 0 = mulEntered s := by
  rw [mulPrefix]

private theorem mulPrefix_succ (s : Arm64.State) (n : Nat) : mulPrefix s (n + 1) = mulRound (mulPrefix s n) := by
  rw [mulPrefix]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulPrefix_resources {base s root} (place : PointMulPlacement base s)
    (native : PointMulExecution base s)
    (available : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64)
    (initial : (mulEntered s).sp = root - 768#64) (grant : PointStackGrants root s) :
    ∀ n < 256, MulRoundResources (mulPrefix s n) := by
  have atPrefix (n : Nat) (fits : n ≤ 256) : (mulPrefix s n).sp = root - 768#64 := by
    induction n with
    | zero => rw [mulPrefix_zero]; exact initial
    | succ n ih =>
      let i : Fin 256 := ⟨n, by omega⟩
      have path := native.linkedPrefix n (by omega)
      have resources := mulRound_resources (place.round i) (native.round i) available aligned (ih (by omega))
        (grant.transport path)
      rw [mulPrefix_succ]
      exact (mulRound_keepsStack (place.round i) resources).trans (ih (by omega))
  intro n fits
  let i : Fin 256 := ⟨n, fits⟩
  exact mulRound_resources (place.round i) (native.round i) available aligned
    (atPrefix n (by omega)) (grant.transport (native.linkedPrefix n (by omega)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_mulRoundResources {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (mulEntryFrame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (baseCopy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutralGrants : MulNeutralGrant (publicKeyMultiplyEntry windows s)) :
    ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have mulSP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  have before : PointStackGrants s.sp s := by
    intro n fits
    have bound := publicKey_stackGrants windows s available read stable write n 8 fits
    cases windows <;> exact bound
  have native := publicKey_replays windows base s path
  have start := (mulEntered_geometry (publicKeyMultiplyEntry windows s) mulEntryFrame baseCopy neutralGrants).1
  rw [mulSP, BitVec.sub_sub] at start
  exact mulPrefix_resources path.mul native.multiply available (beq_iff_eq.mp aligned) start
    (before.transport native.linkedMulEntry)

end Crypto.Ed25519.PublicKey.ARM64
