import Proofs.AES128GHASH.ARM64.ABI
import Proofs.AES128GHASH.ARM64.NativeInner
import Proofs.AES128GHASH.ARM64.Tail

namespace AES128GHASH.ARM64

theorem abiSafety_fragments :
    beginCode.all abiSafe = true ∧ emptyGate.all abiSafe = true ∧ fullGate.all abiSafe = true ∧
    prepareFull.all abiSafe = true ∧ multiplyCycleCode.all abiSafe = true ∧ saveProduct.all abiSafe = true ∧
    clearTail.all abiSafe = true ∧ copyTailByte.all abiSafe = true ∧ selectTail.all abiSafe = true ∧
    returnCode.all abiSafe = true := by decide +kernel

theorem abiSafety_inner (n : Nat) : (innerCode n).all abiSafe = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [innerCode, ih, abiSafety_fragments.2.2.2.2.1]

private theorem abiSafety_copy (n : Nat) : (tailCopyCode n).all abiSafe = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tailCopyCode, ih, abiSafety_fragments.2.2.2.2.2.2.2.1]

theorem abiSafety_tail (n : Nat) : (prepareTailCode n).all abiSafe = true := by
  simp [prepareTailCode, abiSafety_copy n, abiSafety_fragments.2.2.2.2.2.2.1,
    abiSafety_fragments.2.2.2.2.2.2.2.2.1]

end AES128GHASH.ARM64
