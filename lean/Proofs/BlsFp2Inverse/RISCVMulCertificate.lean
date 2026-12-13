import Proofs.BlsFp2Inverse.RISCVMulWindows
import Proofs.BlsFp2Inverse.RISCVAddNeg
import Proofs.BlsFp2MulFpStandard.RISCVReplay

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryStep)
open Crypto.BlsFp2Mul (FieldWrite)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints SerialResult)
open Crypto.Kzg.FrMul.RISCV64 (saveRegs save_outside savedMemory)

set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def mulCode : List Op := Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map .core

def mulTrace (site : Site) (s : CPU) := headTrace site s ++ observations mulCode (entered site s)

theorem mul_checked : checkFragment (codeBytes .multiply) 0 mulCode = true := by decide +kernel

theorem mul_sail : Crypto.P256.ModAdd.RISCV64.Linked.CheckedSailImage (codeBytes .multiply) :=
  Crypto.BlsFp2MulFpStandard.RISCV64.ImageId.verified .fpMul

theorem core_grants (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    DataGrants (ops.map .core) s ↔ Crypto.Poly1305.RISCV64.DataGrants ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, DataGrants, Crypto.Poly1305.RISCV64.DataGrants, Op.accesses, Op.step, ih]

theorem multiply_kept (s : CPU) (answer : Words) (foot : Footprints s)
    (result : SerialResult s (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode s) answer) :
    Kept s (runDecoded mulCode s) := by
  have coverage : ∀ r : Reg, r ∈ abiRegs →
      (∀ op ∈ mulCode, op.registerTarget ≠ some r) ∨ ∃ i : Fin 9, (r, i.val) ∈ saveRegs.zipIdx := by
    decide +kernel
  intro r tracked
  rcases coverage r tracked with untouched | ⟨slot, saved⟩
  · exact run_keeps_register _ _ _ untouched
  · rw [mulCode, run_core]
    exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved _ _ _ foot result (r, slot.val) saved

end Crypto.BlsFp2Inverse.RISCV64
