import Proofs.P256PointLoad.RISCVFramePath
import Proofs.P256PointLoad.RISCVCallSail
import Proofs.P256PointLoad.ARMCallCode
import Proofs.P256ModMul.RISCVSail
import Proofs.ModularAdd.RISCVSerial
import Proofs.ModularAdd.RISCVReplay
import Proofs.ModularSub.RISCVEffects

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute Replay CodeGrants DataGrants loaded checkFragment fragment_replay)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

def operationAt (i : Fin 9) : FieldOp :=
  #[.mul, .mul, .mul, .mul, .add, .add, .sub, .add, .mul][i]

def fieldOffset : FieldOp → Nat
  | .mul => 0xca0
  | .add => 0x1130
  | .sub => 0x1220

theorem target_operation (i : Fin 9) : targetOffset i = fieldOffset (operationAt i) := by
  have checked : ∀ j : Fin 9, targetOffset j = fieldOffset (operationAt j) := by decide +kernel
  exact checked i

def callPath (i : Fin 9) : List Op := callArguments i ++ [callInstruction i]

theorem call_checked (i : Fin 9) : checkFragment frameImage (argumentOffset i) (callPath i) = true := by
  have checked : ∀ j : Fin 9, checkFragment frameImage (argumentOffset j) (callPath j) = true := by decide +kernel
  exact checked i

theorem call_observations (i : Fin 9) (s : CPU) :
    Crypto.Poly1305.RISCV64.dataEvents (callPath i) s = [] := by
  have cases_i : ∀ j : Fin 9, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 :=
    by decide +kernel
  rcases cases_i i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem call_path_replay {base : Addr} {s : CPU} (i : Fin 9) (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (image : loaded frameImage base s) (exec : CodeGrants frameImage base s) :
    ∃ events, Replay frameImage base s (callPath i) events (entered i s) := by
  have run : execute (callPath i) s = entered i s := by
    simp only [callPath, Crypto.X25519.Add.RISCV64.execute_append, entered]
    rfl
  rw [← run]
  exact fragment_replay (call_checked i) pc image exec
    (Crypto.Poly1305.RISCV64.data_grants_of_events _ _
      (fun event member => by rw [call_observations] at member; exact (List.not_mem_nil member).elim))

end Crypto.P256.PointLoad.RISCV64
