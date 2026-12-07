import Proofs.P256PointLoad.ARMArithmeticState
import Proofs.P256PointLoad.OtherCallArguments

namespace Crypto.P256.PointLoad

open Crypto.P256.PointLoad.ARM64 (Slot SlotOwner Operand plan)

def slotAddress (slot : Slot) : ArgumentAddress :=
  match slot.owner with
  | .stack => .stack (BitVec.ofNat 64 slot.offset)
  | .output => .output (BitVec.ofNat 64 slot.offset)

def operandAddress : Operand → ArgumentAddress
  | .slot slot => slotAddress slot
  | .encoding => .encoding
  | .curveCoefficient => .coefficient

theorem plan_addresses (i : Fin 9) :
    (argumentAddresses i).result = slotAddress (plan i).target ∧
      (argumentAddresses i).left = operandAddress (plan i).lhs ∧
      (argumentAddresses i).right = operandAddress (plan i).rhs := by
  have checked : ∀ j : Fin 9,
      (argumentAddresses j).result = slotAddress (plan j).target ∧
        (argumentAddresses j).left = operandAddress (plan j).lhs ∧
        (argumentAddresses j).right = operandAddress (plan j).rhs := by decide +kernel
  exact checked i

end Crypto.P256.PointLoad
