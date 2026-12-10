import Proofs.Ed25519ScalarReduce.ARMReturn

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private def holdsPlatformRegister (r : Nat) : Bool := r == 18

private theorem dispatch_frame (s : Arm64.State) (delta : Addr) :
    RegisterFrame holdsPlatformRegister s (linkedBranch s delta) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r selected
  have number : r.toNat = 18 := by simpa [holdsPlatformRegister] using selected
  apply branch_gpr
  intro opposite
  subst r
  contradiction

private theorem multiply_frame (s : Arm64.State) (delta : Addr) :
    RegisterFrame holdsPlatformRegister s (ScalarMul.ARM64.execute (linkedBranch s delta)) :=
  (dispatch_frame s delta).trans
    (decoded_register_frame holdsPlatformRegister ScalarMul.ARM64.code _ (by decide +kernel))

private theorem addition_frame (s : Arm64.State) (delta : Addr) :
    RegisterFrame holdsPlatformRegister s (Crypto.Ed25519.ScalarAdd.ARM64.execute (linkedBranch s delta)) :=
  (dispatch_frame s delta).trans
    (decoded_register_frame holdsPlatformRegister Crypto.Ed25519.ScalarAdd.ARM64.code _ (by decide +kernel))

private theorem platform_frame (s : Arm64.State) : RegisterFrame holdsPlatformRegister s (returned s) := by
  have entry := decoded_register_frame holdsPlatformRegister (setup ++ mulLowerArgs) s (by decide +kernel)
  rw [first_prefix] at entry
  have lower := entry.trans (multiply_frame (beforeFirstMultiply s) firstDisplacement)
  have prepareUpper := decoded_register_frame holdsPlatformRegister mulUpperArgs (afterFirstMultiply s) (by decide +kernel)
  have upper := (lower.trans prepareUpper).trans (multiply_frame (beforeUpperMultiply s) upperDisplacement)
  have prepareAdd := decoded_register_frame holdsPlatformRegister addArgs (afterUpperMultiply s) (by decide +kernel)
  have added := (upper.trans prepareAdd).trans (addition_frame (beforeAddition s) additionDisplacement)
  have prepareFinal := decoded_register_frame holdsPlatformRegister finalArgs (afterAddition s) (by decide +kernel)
  have final := (added.trans prepareFinal).trans (multiply_frame (beforeFinalMultiply s) finalDisplacement)
  exact final.trans (decoded_register_frame holdsPlatformRegister release (afterFinalMultiply s) (by decide +kernel))

private theorem saved_index :
    ∀ i : Fin 13, i ≠ 0 → ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by
  decide +kernel

theorem Invocation.return_abi {base : Addr} (call : Invocation base) :
    ModeledCPUABI call.cpu (returned call.cpu) := by
  have ordinary := call.return_facts.1
  have platform := platform_frame call.cpu
  refine ⟨?_, ordinary.sp, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases first : i = 0
  · subst i
    exact platform.regs 18 (by decide)
  · obtain ⟨j, save⟩ := saved_index i first
    rw [← save]
    exact ordinary.saved j

end Crypto.Ed25519.ScalarReduce.ARM64
