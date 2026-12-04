import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.AES128CTR.RISCV64SboxLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

set_option maxRecDepth 8192

/-- Callee-saved registers that neither the S-box nor its frame operations write. -/
def sboxUntouched : List Reg := [24#5, 25#5, 26#5, 27#5]

private def keeps (code : List Op) : Bool :=
  sboxUntouched.all (fun r => code.all (fun op => decide (op.registerTarget ≠ some r)))

private theorem checked_register (code : List Op) (checked : keeps code = true)
    (s : CPU) (r : Reg) (member : r ∈ sboxUntouched) : (runDecoded code s).reg r = s.reg r :=
  run_keeps_register code s r (fun op hit =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r member) op hit))

private theorem run_square_decode (s : CPU) : runSquare s = runDecoded squareCode s := rfl

private theorem run_multiply_decode (s : CPU) :
    runMultiplyStep s = runDecoded [multiplyBranch] (runDecoded multiplyBody s) := by
  simp only [runMultiplyStep, runMultiplyBody, runDecoded, List.foldl_cons, List.foldl_nil]

private theorem run_affine_decode (s : CPU) (lane : Fin 8) :
    runAffineLane s lane = runDecoded (affineLaneCode lane) s := rfl

attribute [local irreducible] runDecoded runMultiplyStep runSquare runAffineLane

private theorem multiply_register (r : Reg) (member : r ∈ sboxUntouched) (s : CPU) (count : Nat) :
    (runMultiplication s count).reg r = s.reg r := by
  induction count generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run_multiplication_succ, ih, run_multiply_decode]
    have branch := checked_register [multiplyBranch] (by decide +kernel) (runDecoded multiplyBody s) r member
    have body := checked_register multiplyBody (by decide +kernel) s r member
    exact branch.trans body

private theorem operation_register (r : Reg) (member : r ∈ sboxUntouched) (s : CPU) (op : SboxOperation) :
    (runSboxOperation s op).reg r = s.reg r := by
  cases op with
  | square =>
    rw [runSboxOperation, run_square_decode]
    exact checked_register squareCode (by decide +kernel) s r member
  | copyResult => exact checked_register copySboxResultCode (by decide +kernel) s r member
  | save slot =>
    exact checked_register (saveSboxCode (slot != 0) slot) (by fin_cases slot <;> decide +kernel) s r member
  | multiply slot =>
    rw [runSboxOperation]
    have prep := checked_register (multiplyPrep slot) (by fin_cases slot <;> decide +kernel) s r member
    have body := multiply_register r member (runDecoded (multiplyPrep slot) s) 8
    exact body.trans prep

private theorem core_register (r : Reg) (member : r ∈ sboxUntouched) (s : CPU) (ops : List SboxOperation) :
    (ops.foldl runSboxOperation s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact (ih (runSboxOperation s op)).trans (operation_register r member s op)

private theorem affine_register (r : Reg) (member : r ∈ sboxUntouched) (s : CPU) (lanes : List (Fin 8)) :
    (lanes.foldl runAffineLane s).reg r = s.reg r := by
  induction lanes generalizing s with
  | nil => rfl
  | cons lane rest ih =>
    have step : (runAffineLane s lane).reg r = s.reg r := by
      rw [run_affine_decode]
      exact checked_register (affineLaneCode lane) (by fin_cases lane <;> decide +kernel) s r member
    exact (ih (runAffineLane s lane)).trans step

theorem sbox_keeps_untouched (s : CPU) (r : Reg) (member : r ∈ sboxUntouched) :
    (executeSbox s).reg r = s.reg r := by
  let framed := runDecoded sboxFrameSave s
  let input := runDecoded sboxLoadInputs framed
  let core := executeSboxCore input
  let body := executeSboxBody input
  have save := checked_register sboxFrameSave (by decide +kernel) s r member
  have load := checked_register sboxLoadInputs (by decide +kernel) framed r member
  have compute : core.reg r = input.reg r := core_register r member input sboxOperations
  have output : body.reg r = core.reg r := affine_register r member core (List.finRange 8)
  have restore := checked_register sboxFrameRestore (by decide +kernel) body r member
  change (runDecoded sboxFrameRestore body).reg r = s.reg r
  exact restore.trans (output.trans (compute.trans (load.trans save)))

end Crypto.AES128CTR.RISCV64
