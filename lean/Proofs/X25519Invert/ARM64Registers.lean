import Proofs.X25519Invert.ARM64Native
import Proofs.X25519Invert.ARM64Platform

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state localInstruction extraScalar)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private def noGPR (_ : Nat) := false

private theorem registers_of_local (op : Arm64.Instr) (allowed : localInstruction op = true) :
    preservesRegisters noGPR op = true := by
  cases op <;> simp_all only [localInstruction, permittedInstruction, extraScalar, preservesRegisters,
    Bool.true_or, Bool.false_or, Bool.false_eq_true]
  all_goals repeat' first | rfl | cases ‹Arm64.AddrMode› | cases ‹Arm64.Reg›

private theorem StepForm.other_registers {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State) :
    RegisterFrame noGPR s (execute op s) := by
  cases form with
  | localStep allowed => exact instruction_register_frame _ s _ (registers_of_local _ allowed)
  | call d =>
    rw [call_state]
    exact ⟨by simp [noGPR], rfl, rfl, rfl⟩
  | shift =>
    rw [shift_effect]
    exact ⟨by simp [noGPR], rfl, rfl, rfl⟩
  | skip =>
    rw [skip_effect]
    split <;> exact ⟨by simp [noGPR], rfl, rfl, rfl⟩

theorem LinkedReplay.other_registers {base : BitVec 64} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events out) :
    RegisterFrame noGPR s out := by
  induction path with
  | nil => exact .refl _ _
  | step form _ _ _ _ ih => exact (form.other_registers _).trans ih

theorem NativeResult.abi {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (result : NativeResult s out) (path : LinkedReplay base s events out)
    (platformRegister : out.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)) : ModeledCPUABI s out := by
  have platform := path.other_registers
  refine ⟨?_, result.sp, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases zero : i.val = 0
  · simpa [zero] using platformRegister
  by_cases link : i.val = 12
  · simpa [link, savedRegister, Arm64.Reg.lr] using result.saved (1 : Fin 12)
  by_cases frame : i.val = 11
  · simpa [frame, savedRegister, Arm64.Reg.x29] using result.saved (0 : Fin 12)
  have index : i.val + 1 < 12 := by have := i.isLt; omega
  have saved := result.saved ⟨i.val + 1, index⟩
  have h0 : i.val + 1 ≠ 0 := by omega
  have h1 : i.val + 1 ≠ 1 := by omega
  simpa only [savedRegister, Fin.val_mk, h0, h1, if_false, show ∀ n : Nat, 17 + (n + 1) = 18 + n by intro n; omega] using saved

end Crypto.X25519.Invert.ARM64
