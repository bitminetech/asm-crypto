import Proofs.BlsMillerLoop.RISCVRestart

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

theorem restart_public (pc : s.pc = t.pc) : restartEvents s = restartEvents t := by
  simp (config := {decide := true}) [restartEvents,beginPass,observations,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Instruction.step,CPU.advance,CPU.put,pc]

#print axioms restart_public

end Crypto.BlsMillerLoop.RISCV64
