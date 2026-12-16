import Proofs.KzgEvaluate.RISCVCallPath

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

variable {c d : Context} {s t : CPU} {k : Site} {i : Nat}


theorem call_public (k : Site) (pc : s.pc = t.pc) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 7 := by
  have control : (prepared k s).pc = (prepared k t).pc :=
    (prepare_effect k s).2.2.2.1.trans (by rw [pc];exact (prepare_effect k t).2.2.2.1.symm)
  have call : observations [linkedCall (delta k) (site k)] (prepared k s) =
      observations [linkedCall (delta k) (site k)] (prepared k t) := by
    change [[Access.fetch (prepared k s).pc 4]] = [[Access.fetch (prepared k t).pc 4]]
    rw [control]
  rw [callEvents,callEvents,call]
  cases k <;> simp (config := {decide := true}) [
    arguments,subArgs_bytes,subArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,powerArgs_bytes,powerArgsOps,minusArgs_bytes,minusArgsOps,factorArgs_bytes,factorArgsOps,finishArgs_bytes,finishArgsOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,pc]


end Crypto.Kzg.Evaluate.RISCV64
