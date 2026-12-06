import Proofs.Ed25519PublicKey.X86CallerPointSlots

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Ed25519.PublicKey (linkedTwiceCoefficient)

private theorem pointCoefficientAddress {op base auth s} (i : Fin (pointCallList op).length)
    (state : CallerPointFieldStage op base auth i.val s) (lit : (callAt op i).right = .twiceCoefficient) :
    rightArgument (callAt op i) s = base + 3856#64 := by
  have loc := state.pc
  unfold pointFieldStagePC at loc
  rw [dif_pos i.isLt] at loc
  have check := literalMatches op i
  rw [lit] at check
  rw [rightArgument, lit, loc]
  have exactSlot := of_decide_eq_true check
  simp only [BitVec.add_assoc] at exactSlot ⊢
  rw [exactSlot]

set_option maxRecDepth 8192 in
theorem callerPointCoefficientReads {windows root auth op s}
    (frame : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op s))
    (pc : (pointOperands op s).rip = imageBase windows root (pointRoutine op) + BitVec.ofNat 64 (pointCoreArgumentPC op))
    (live : (pointOperands op s).ms = none)
    (literal : op = .addition → fieldAt (pointOperands op s) (imageBase windows root (pointRoutine op) + 3856#64) =
      linkedTwiceCoefficient)
    (readonly : op = .addition → ∀ j : Fin 32,
      ¬auth.writable (imageBase windows root (pointRoutine op) + 3856#64 + BitVec.ofNat 64 j.val)) :
    CoefficientReads op s := by
  refine ⟨?_⟩
  intro i lit
  let base := imageBase windows root (pointRoutine op)
  have member : (callAt op i).right = .twiceCoefficient := by rw [callAt_eq]; exact lit
  have choice := (pointCallSlots op i).2.2
  have addOnly : op = .addition := by
    unfold rightFits at choice
    change (match (callAt op i).right with | .data arg => slotFits op arg | .twiceCoefficient => op = .addition) at choice
    rw [member] at choice
    exact choice
  obtain ⟨state, path, _⟩ := callerPointFieldSequence frame pc live i.val (by have := i.isLt; omega)
  obtain ⟨_, trace⟩ := path
  have addr := pointCoefficientAddress i state member
  rw [← callAt_eq, addr]
  have unchanged := fieldAt_agrees (pointOperands op s) (pointFieldPrefix op s i.val) (base + 3856#64)
    (fun j => congrArg (fun byte : BitVec 8 => some (none, byte))
      (trace.keepsReadOnly (base + 3856#64 + BitVec.ofNat 64 j.val) (readonly addOnly j)))
  exact unchanged.trans (literal addOnly)

end Crypto.Ed25519.PublicKey.X86_64
