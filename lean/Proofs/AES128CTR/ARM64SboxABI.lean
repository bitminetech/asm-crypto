import Proofs.AES128CTR.ARM64SboxExecution
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)

private def unmodified (r : Nat) : Bool := decide (r = 18 ∨ (23 ≤ r ∧ r ≤ 30))

private theorem multiplication_abi (s : Arm64.State) (count : Nat) : RegisterFrame unmodified s (runMultiplication s count) := by
  induction count generalizing s with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    let shifted := runDecoded timesXCode s
    let loaded := runDecoded [coefficientLoad] shifted
    let added := runDecoded coefficientCode loaded
    have shift : RegisterFrame unmodified s shifted := decoded_register_frame _ timesXCode _ (by decide +kernel)
    have load : RegisterFrame unmodified shifted loaded := decoded_register_frame _ [coefficientLoad] _ (by decide +kernel)
    have add : RegisterFrame unmodified loaded added := decoded_register_frame _ coefficientCode _ (by decide +kernel)
    have control : RegisterFrame unmodified added (multiplyIteration s) :=
      decoded_register_frame _ multiplyControl _ (by decide +kernel)
    exact (((shift.trans load).trans add).trans control).trans (ih (multiplyIteration s))

set_option maxRecDepth 4096 in
private theorem step_abi (step : SboxStep) (s : Arm64.State) : RegisterFrame unmodified s (runSboxStep step s) := by
  have direct (code : List Arm64.Instr) (safe : code.all (preservesRegisters unmodified) = true) :=
    decoded_register_frame unmodified code s safe
  cases step with
  | square => exact direct squareCode (by decide +kernel)
  | copyResult => exact direct copyResultCode (by decide +kernel)
  | affine => exact direct affineCode (by decide +kernel)
  | save slot =>
    have store : ∀ i : Fin 4, (sboxStoreCode i.castSucc).all (preservesRegisters unmodified) = true := by
      decide +kernel
    exact direct _ (store slot)
  | multiply site =>
    have prelude : ∀ i : Fin 4, (multiplyPrelude (multiplyDisplacements.get i)).all (preservesRegisters unmodified) = true := by
      decide +kernel
    exact (direct _ (prelude site)).trans (multiplication_abi _ 8)

private theorem core_abi (s : Arm64.State) (steps : List SboxStep) :
    RegisterFrame unmodified s (steps.foldl (fun state step => runSboxStep step state) s) := by
  induction steps generalizing s with
  | nil => exact RegisterFrame.refl _ _
  | cons step steps ih => exact (step_abi step s).trans (ih (runSboxStep step s))

set_option maxRecDepth 4096 in
theorem sbox_register_frame (s : Arm64.State) (access : SboxAccess s) : RegisterFrame nativeSaved s (executeSbox s) := by
  let entered := runDecoded sboxEnter s
  let loaded := runDecoded sboxLoadCode entered
  let computed := executeSboxCore loaded
  let stored := runDecoded (sboxStoreCode 4) computed
  have entry : RegisterFrame unmodified s entered := decoded_register_frame _ sboxEnter _ (by decide +kernel)
  have load : RegisterFrame unmodified entered loaded := decoded_register_frame _ sboxLoadCode _ (by decide +kernel)
  have core : RegisterFrame unmodified loaded computed := core_abi loaded sboxSteps
  have store : RegisterFrame unmodified computed stored := decoded_register_frame _ (sboxStoreCode 4) _ (by decide +kernel)
  have leave : RegisterFrame unmodified stored (executeSbox s) := decoded_register_frame _ sboxLeave _ (by decide +kernel)
  have unchanged := (((entry.trans load).trans core).trans store).trans leave
  have saved := (sbox_execution_effect s access).2.2.2.2.1
  refine ⟨?_, unchanged.vectors, unchanged.fpsr, unchanged.threadPointer⟩
  intro r kept
  by_cases untouched : unmodified r.toNat = true
  · exact unchanged.regs r untouched
  · have high : 18 ≤ r.toNat ∧ r.toNat ≤ 30 := of_decide_eq_true kept
    have range : 19 ≤ r.toNat ∧ r.toNat ≤ 22 := by
      have used : ¬(r.toNat = 18 ∨ (23 ≤ r.toNat ∧ r.toNat ≤ 30)) := by simpa [unmodified] using untouched
      omega
    let i : Fin 4 := ⟨r.toNat - 19, by omega⟩
    have physical : sboxSavedRegister i.val = .gpr r := by
      change Arm64.Reg.gpr (BitVec.ofNat 5 (19 + (r.toNat - 19))) = _
      simp [Nat.add_sub_of_le range.1, BitVec.ofNat_toNat]
    simpa only [physical] using saved i

theorem sbox_status_zero (s : Arm64.State) : (executeSbox s).readReg64 .x0 = 0#64 := by
  let stored := runDecoded (sboxStoreCode 4) (executeSboxCore (runDecoded sboxLoadCode (runDecoded sboxEnter s)))
  let clear := runDecoded [sboxClearStatus] stored
  let tail := restoreSboxRegs ++ [Crypto.Poly1305.ARM64.addImm .sp .sp sboxFrameSize, .ret .lr]
  have preserved : RegisterFrame (fun r => r == 0) clear (runDecoded tail clear) :=
    decoded_register_frame _ tail clear (by decide +kernel)
  have status : clear.readReg64 .x0 = 0#64 := by
    simp (config := {decide := true}) [clear, runDecoded, sboxClearStatus, Arm64.execInstWithSvc,
      Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.RegFile.read, Arm64.RegFile.write]
  change (runDecoded sboxLeave stored).readReg64 .x0 = 0#64
  rw [show sboxLeave = [sboxClearStatus] ++ tail from rfl, Crypto.Poly1305.ARM64.run_append]
  exact (preserved.regs 0 (by decide)).trans status

end Crypto.AES128CTR.ARM64
