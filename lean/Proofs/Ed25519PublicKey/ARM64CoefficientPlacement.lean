import Proofs.Ed25519PublicKey.ARM64BasePointPlacement
import Proofs.Ed25519PublicKey.ARM64MulOperandBinding

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry linkedTwiceCoefficient)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

private theorem coefficientOffset :
    ∀ i : Fin (pointCallList .addition).length,
    (match (PointOperation.addition.callAt i.val).right with
      | .data _ => true
      | .twiceCoefficient => 2352 + 448 + (callSite .addition i.val - 12) + 8 + 2728 == 5880) = true := by
  decide +kernel

private theorem coefficientAddress (base : Word) (s : Arm64.State)
    (i : Fin (pointCallList .addition).length)
    (here : s.pc = (base + 2352#64 + 448#64) + BitVec.ofNat 64 (callSite .addition i.val - 12))
    (selected : (PointOperation.addition.callAt i.val).right = .twiceCoefficient) :
    rightArgument (PointOperation.addition.callAt i.val) s = base + 5880#64 := by
  have off := coefficientOffset i
  simp only [selected, beq_iff_eq] at off
  rw [rightArgument, selected, here]
  simp only [BitVec.add_assoc]
  have rendered := congrArg (BitVec.ofNat 64) off
  simp only [BitVec.ofNat_add, BitVec.add_assoc] at rendered
  rw [rendered]

attribute [local irreducible] pointFieldPrefix mulPrefix mulAddEntry publicKeyMultiplyEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_coefficientPlacement {windows base s}
    (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : fieldAt s (base + 5880#64) = linkedTwiceCoefficient) :
    ∀ n < 256, CoefficientReads .addition (mulAddEntry (mulPrefix (publicKeyMultiplyEntry windows s) n)) := by
  intro n fits
  let mid := mulPrefix (publicKeyMultiplyEntry windows s) n
  let add := mulAddEntry mid
  let round : Fin 256 := ⟨n, fits⟩
  let run := publicKey_replays windows base s path
  refine ⟨?_⟩
  intro i selected
  have here := ((path.mul.round round).add.calls i).here
  rw [coefficientAddress base _ i here selected, ← loaded]
  obtain ⟨events, trace⟩ : LinkedPath s (pointFieldPrefix .addition add i.val) :=
    run.linkedMulEntry.trans ((run.multiply.linkedPrefix n (Nat.le_of_lt fits)).trans
      ((run.multiply.round round).linkedAddEntry.trans
        ((run.multiply.round round).add.linkedPrefix i.val (Nat.le_of_lt i.isLt))))
  apply fieldAt_agrees
  intro j
  let p := base + 5880#64 + BitVec.ofNat 64 j.val
  have extent := geometry.literalExtent .twiceCoefficient
  have within : (literalRegion (armProfile windows) base .twiceCoefficient).Contains p := by
    cases windows <;> exact caller_region_contains_offset _ extent j.val j.isLt
  exact trace.frame_outside_exclusive scope p (geometry.separates p (.inr (.inl ⟨.twiceCoefficient, within⟩)))

end Crypto.Ed25519.PublicKey.ARM64
