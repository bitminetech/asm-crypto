import Proofs.BlsPairingCheck.RISCVFinalRun
import Proofs.BlsPairingCheck.Write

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)

def lengthCode : List Op := finalArgs.take 3

theorem length_checked : fragment 298 lengthCode = true := by
  decide +kernel
theorem length_effect (h : Pointers l i n k s) :
    let t := runDecoded lengthCode s
    Preserved s t ∧ t.pc = s.pc + 10#64 ∧ memory t = (memory s).write64 l.queue 2888#64 ∧
    Pointers l i n k t := by
  dsimp only
  obtain ⟨work,output,remaining,current,count⟩ := h
  simp only [lengthCode,finalArgs,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
    runDecoded,List.foldl_cons,List.foldl_nil,scalar_step]
  simp (config := {decide := true}) [CPU.reg] at work output remaining current count
  refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Instruction.step,CPU.advance,CPU.reg,CPU.put,
    CPU.write,Width.store,memory,BlsMillerLoop.RISCV64.memory,work,output,remaining,current,count,Layout.queue,BitVec.add_assoc]

#print axioms length_checked
#print axioms length_effect

end Crypto.BlsPairingCheck.RISCV64
