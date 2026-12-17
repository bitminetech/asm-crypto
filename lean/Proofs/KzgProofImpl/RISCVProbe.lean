import Proofs.KzgProofImpl.RISCVOperations
import Proofs.KzgBatchInverse.Zero

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def denominator (s : CPU) := s.reg 20#5 + 262144#64 + (s.reg 23#5 <<< 5)
def denBits (s : CPU) := Crypto.Kzg.BatchInverse.combined s.mem (denominator s)
def scan := probeStart ++ probeWord ++ probeWord ++ probeWord ++ probeWord ++ probe
def inspected (s : CPU) := execute scan s

theorem inspect_data (s : CPU) :
    let u := inspected s
    u.reg 2#5 = s.reg 2#5 ∧
    u.reg 9#5 = s.reg 9#5 ∧
    u.reg 18#5 = s.reg 18#5 ∧
    u.reg 19#5 = s.reg 19#5 ∧
    u.reg 20#5 = s.reg 20#5 ∧
    u.reg 21#5 = s.reg 21#5 ∧
    u.reg 22#5 = s.reg 22#5 ∧
    u.reg 23#5 = s.reg 23#5 ∧
    u.reg 24#5 = (s.reg 23#5 <<< 5) ∧
    u.mem = s.mem ∧ u.pc = s.pc + if denBits s = 0#64 then 40#64 else 78#64 := by
  unfold inspected scan
  rw [probeStart_bytes,probeWord_bytes,probe_bytes]
  simp (config := {decide := true, maxSteps := 1000000}) [probeStartOps,probeWordOps,probeOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,denBits,Crypto.Kzg.BatchInverse.combined,denominator,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  split <;> simp_all

end Crypto.Kzg.ProofImpl.RISCV64
