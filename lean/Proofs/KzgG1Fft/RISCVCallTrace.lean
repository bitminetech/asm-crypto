import Proofs.KzgG1Fft.RISCVCalls
import Proofs.KzgG1Fft.RISCVCopyWord
import Proofs.KzgG1Fft.RISCVIndices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
variable {s t : Crypto.RISCV64.CPU}

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def prepared (k : Site) (s : CPU) := execute (arguments k) s

def callEvents (k : Site) (s : CPU) :=
  observations (arguments k) s ++ observations [linkedCall (delta k) (site k)] (prepared k s)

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
    arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,negArgs_bytes,negArgsOps,observations,Op.accesses,Op.step,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,pc]


end Crypto.Kzg.G1Fft.RISCV64
