import Proofs.KzgBatchInverse.RISCVCallPath

namespace Crypto.Kzg.BatchInverse.RISCV64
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

theorem Cursor.call_public (h : Cursor c i (startPC k) s) (g : Cursor d i (startPC k) t)
    (same : Public c d) :
    callEvents k s = callEvents k t ∧ (callEvents k s).length ≤ 4 := by
  have pc := h.pc.trans (by rw [same.base];exact g.pc.symm : c.base + BitVec.ofNat 64 (startPC k) = t.pc)
  have control : (prepared k s).pc = (prepared k t).pc := by
    cases k <;> simp [prepared,CPU.advance,CPU.put,pc]
  have call : observations [linkedCall (delta k) (site k)] (prepared k s) =
      observations [linkedCall (delta k) (site k)] (prepared k t) := by
    change [[Access.fetch (prepared k s).pc 4]] = [[Access.fetch (prepared k t).pc 4]]
    rw [control]
  rw [callEvents,callEvents,arg_bytes,call]
  cases k <;> simp (config := {decide := true}) [
    argCode,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

end Crypto.Kzg.BatchInverse.RISCV64
