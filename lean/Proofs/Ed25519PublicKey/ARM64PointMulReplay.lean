import Proofs.Ed25519PublicKey.ARM64PointCoreReplay
import Proofs.Ed25519PublicKey.ARM64PointSelectReplay
import Proofs.Ed25519PublicKey.ARM64PointMulLatch
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

def mulDoubleSite (s : Arm64.State) := runDecoded mulDoubleArgs s
def mulDoubleEntry (s : Arm64.State) := linkedBranch (mulDoubleSite s) (1008#64 - 216#64)
def mulDoubled (s : Arm64.State) := pointReturned .doubling (mulDoubleEntry s)
def mulAddSite (s : Arm64.State) := runDecoded mulAddArgs (mulDoubled s)
def mulAddEntry (s : Arm64.State) := linkedBranch (mulAddSite s) (448#64 - 232#64)
def mulAdded (s : Arm64.State) := pointReturned .addition (mulAddEntry s)
def mulMasked (s : Arm64.State) := maskReady (mulAdded s)
def mulSelected (s : Arm64.State) := selectPrefix (mulMasked s) 16
def mulRound (s : Arm64.State) := afterMulLatch (mulSelected s)

structure MulRoundPlacement (base : Word) (s : Arm64.State) : Prop where
  entry : s.pc = base + 208#64
  text : (pointMulProgram base).CodeLoaded s.mem
  doublePC : (mulDoubleSite s).pc = base + 216#64
  doubleLive : (mulDoubleSite s).status = .Running
  doubleText : (pointProgram .doubling (base + 1008#64)).CodeLoaded (mulDoubleEntry s).mem
  double : PointCorePlacement .doubling (base + 1008#64) (mulDoubleEntry s)
  afterDoublePC : (mulDoubled s).pc = base + 220#64
  afterDoubleText : (pointMulProgram base).CodeLoaded (mulDoubled s).mem
  addPC : (mulAddSite s).pc = base + 232#64
  addLive : (mulAddSite s).status = .Running
  addText : (pointProgram .addition (base + 448#64)).CodeLoaded (mulAddEntry s).mem
  add : PointCorePlacement .addition (base + 448#64) (mulAddEntry s)
  afterAddPC : (mulAdded s).pc = base + 236#64
  afterAddText : (pointMulProgram base).CodeLoaded (mulAdded s).mem
  scalar : (mulAdded s).mem.canRead (scalarAddress (mulAdded s)) 1 = true
  select : SelectInput (mulMasked s) (scalarSelected (mulAdded s))
  latchPC : (mulSelected s).pc = base + 304#64
  latchLive : (mulRound s).status = .Running

structure MulRoundExecution (base : Word) (s : Arm64.State) : Prop where
  prepareDouble : MulPath base s (mulDoubleSite s)
  linkDouble : BranchPath pointMulProgram base (mulDoubleSite s) (1008#64 - 216#64)
  double : PointCoreExecution .doubling (base + 1008#64) (mulDoubleEntry s)
  prepareAdd : MulPath base (mulDoubled s) (mulAddSite s)
  linkAdd : BranchPath pointMulProgram base (mulAddSite s) (448#64 - 232#64)
  add : PointCoreExecution .addition (base + 448#64) (mulAddEntry s)
  mask : MaskExecution base (mulAdded s)
  finish : MulPath base (mulMasked s) (mulRound s)

attribute [local irreducible] runDecoded pointReturned selectPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulRound_replays (base : Word) (s : Arm64.State) (inv : MulRoundPlacement base s) :
    MulRoundExecution base s := by
  have checks := pointMul_decodes
  have first := MulPath.fragment checks.2.2.2.2.2.1 inv.entry inv.text inv.doubleLive
  have firstLink := linkedBranch_replays Ed25519PublicKeyImage.ARM64.point_mul base (mulDoubleSite s) 216 (1008#64 - 216#64)
    (by decide) checks.2.2.2.2.2.2.1 inv.doublePC (first.keepCode inv.text) inv.doubleLive
  have doublePC : (mulDoubleEntry s).pc = base + 1008#64 := by
    rw [show (mulDoubleEntry s).pc = _ from (linkedBranch_effect (mulDoubleSite s) _).target,
      inv.doublePC, BitVec.add_assoc]
    rfl
  have double := pointCore_replays .doubling (base + 1008#64) (mulDoubleEntry s) inv.double doublePC inv.doubleText
  have prep := MulPath.fragment checks.2.2.2.2.2.2.2.1 inv.afterDoublePC inv.afterDoubleText inv.addLive
  have link := linkedBranch_replays Ed25519PublicKeyImage.ARM64.point_mul base (mulAddSite s) 232 (448#64 - 232#64)
    (by decide) checks.2.2.2.2.2.2.2.2.1 inv.addPC (prep.keepCode inv.afterDoubleText) inv.addLive
  have addPC : (mulAddEntry s).pc = base + 448#64 := by
    rw [show (mulAddEntry s).pc = _ from (linkedBranch_effect (mulAddSite s) _).target,
      inv.addPC, BitVec.add_assoc]
    rfl
  have add := pointCore_replays .addition (base + 448#64) (mulAddEntry s) inv.add addPC inv.addText
  have mask := mulMask_replays base (mulAdded s) inv.afterAddPC inv.afterAddText inv.add.returned inv.scalar
  have ready := mulMask_effect (mulAdded s) inv.scalar
  have readyPC : (mulMasked s).pc = base + 264#64 := by
    rw [show (mulMasked s).pc = _ from ready.pc, inv.afterAddPC, BitVec.add_assoc]
    rfl
  have maskedText : (pointMulProgram base).CodeLoaded (mulMasked s).mem := ready.mem.symm ▸ inv.afterAddText
  have chose := selectPrefix_replays base (mulMasked s) _ inv.select readyPC maskedText
    (ready.status.trans inv.add.returned) 16 (by decide)
  have last := MulPath.fragment checks.2.2.2.2.2.2.2.2.2.2.2.1 inv.latchPC
    (chose.keepCode maskedText) inv.latchLive
  exact ⟨first, firstLink, double, prep, link, add, mask, chose.trans last⟩

end Crypto.Ed25519.PublicKey.ARM64
