import Proofs.BlsFp2Inverse.ARMArguments
import Proofs.ARM64.ImportedABI
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

def keptRegister (r : Nat) : Bool := decide (r = 18 ∨ 21 ≤ r ∧ r ≤ 28)
abbrev Kept (s out : State) := RegisterFrame keptRegister s out

private theorem kept_implies_used (r : BitVec 5) (h : keptRegister r.toNat = true) : 18 ≤ r.toNat := by
  rcases of_decide_eq_true h with eq | range
  · exact eq.ge
  · omega

theorem kept_of_abi {s out : State} (abi : ModeledCPUABI s out) : Kept s out := by
  refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
  intro r used
  let index : Fin 31 := ⟨r.toNat, by have h := of_decide_eq_true used; omega⟩
  have reg : BitVec.ofNat 5 index.val = r := by
    simp [index]
  simpa only [reg] using abi.x18_to_x30 index (kept_implies_used r used)

theorem enter_kept (s : State) : Kept s (captured s) := by
  apply decoded_register_frame
  decide +kernel

theorem leave_kept (s : State) : Kept s (runDecoded leave s) := by
  apply decoded_register_frame
  decide +kernel

theorem arguments_kept (site : Site) (s : State) : Kept s (entered site s) := by
  have head : Kept s (runDecoded (arguments site) s) := by
    apply decoded_register_frame
    cases site <;> decide +kernel
  apply head.trans
  let args := runDecoded (arguments site) s
  change Kept args (execute (call site) args)
  rw [call, call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r h
  have notSP : r ≠ 31#5 := by intro eq; subst r; simp [keptRegister] at h
  have notLink : r ≠ 30#5 := by intro eq; subst r; simp [keptRegister] at h
  simp [State.readReg64, State.writeReg64, Reg.lr, RegFile.read, RegFile.write, State.setPC, notSP, notLink]

end Crypto.BlsFp2Inverse.ARM64
