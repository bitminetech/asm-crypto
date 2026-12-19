import Proofs.BlsMillerLoop.RISCVScanAll

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def passStart (add : Bool) : Nat := if add then 244 else 244
def restart (s : Crypto.RISCV64.CPU) := execute beginPass s
def restartEvents (s : Crypto.RISCV64.CPU) := observations beginPass s

theorem restart_checked (add : Bool) :
    checkFragment (passStart add) beginPass = true := by
  cases add <;> decide +kernel

theorem restart_length (s : Crypto.RISCV64.CPU) : (restartEvents s).length = 2 := rfl

structure Restart (b : Buffers) (s t : Crypto.RISCV64.CPU) : Prop where
  regs : InPass s t
  row : OnRow b 0 t
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 4#64
  mem : t.mem = s.mem


theorem restart_effect (a : Arguments b s) :
    Restart b s (restart s) := by
  obtain ⟨_,pairs,size⟩ := a
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  all_goals first | apply InPass.mk | skip
  all_goals simp (config := {decide := true}) [restart,remaining,beginPass,execute,scalar_step,
    Instruction.step,CPU.put,CPU.reg,CPU.advance,← pairs,← size,Buffers.row,addr,BitVec.add_assoc]

#print axioms restart_checked
#print axioms restart_length
#print axioms restart_effect

end Crypto.BlsMillerLoop.RISCV64
