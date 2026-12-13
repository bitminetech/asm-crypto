import Proofs.BlsFp2SquareStandard.RISCVLinked
import Proofs.BlsFpMul.RISCVStandardGrants
import Proofs.BlsFpMul.RISCVStandardSerial

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def montgomeryCode : List Op := Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map .core

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem montgomery_code : checkFragment Image.montgomery.bytes 0 montgomeryCode = true := by
  decide +kernel

private theorem core_grants (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    DataGrants (ops.map .core) s ↔ Crypto.Poly1305.RISCV64.DataGrants ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, DataGrants, Crypto.Poly1305.RISCV64.DataGrants,
      Op.accesses, Op.step, ih]

theorem execute_montgomery {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.montgomery.addr start)
    (input : Crypto.BlsFpMul.RISCV64.StandardCall.Inputs curr)
    (allowed : Crypto.BlsFpMul.RISCV64.StandardCall.CallGrants curr) :
    ∃ answer,
      Path start curr (observations montgomeryCode curr)
        (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode curr) ∧
      Crypto.BlsFpMul.RISCV64.StandardCall.SerialResult curr
        (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode curr) answer := by
  obtain ⟨answer, serial⟩ := Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect curr input
  have data := (core_grants Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode curr).mpr
    (Crypto.BlsFpMul.RISCV64.StandardCall.call_grants curr allowed)
  have path := Path.one placed .montgomery montgomery_code (by simpa using pc) data
  rw [show runDecoded montgomeryCode curr = Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode curr
    by exact run_core _ _] at path
  exact ⟨answer, path, serial⟩

end Crypto.BlsFp2SquareStandard.RISCV64
