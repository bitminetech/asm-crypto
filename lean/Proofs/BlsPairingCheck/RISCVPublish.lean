import Proofs.BlsPairingCheck.RISCVProbeFlag

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)

theorem publish_checked : checkFragment Image.riscvInstructions 400 publish = true := by
  decide +kernel

theorem publish_effect (ptr : s.reg 19 = l.valid) :
    let t := runDecoded publish s
    Preserved s t ∧ t.pc = s.pc + 8#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  dsimp only
  simp (config := {decide := true}) [CPU.reg] at ptr
  simp only [publish,runDecoded,List.foldl_cons,List.foldl_nil,scalar_step]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Op.step,Instruction.step,CPU.advance,CPU.reg,CPU.put,
    CPU.write,Width.store,memory,BlsMillerLoop.RISCV64.memory,ptr,zeroFlag,BitVec.add_assoc]

#print axioms publish_checked
#print axioms publish_effect

end Crypto.BlsPairingCheck.RISCV64
