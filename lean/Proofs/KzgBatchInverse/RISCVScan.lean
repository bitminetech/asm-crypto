import Proofs.KzgBatchInverse.RISCVCache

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



open Crypto.X25519.Invert.RISCV64 (DataGrants)

theorem frontTest_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (s.reg 21#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants testForward s := by
  rw [test_bytes.1]
  simp (config := {decide := true}) [reduceInput,branchZero,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants]
  simpa [CPU.reg] using And.intro (r 0 (by decide)) (And.intro (r 1 (by decide))
    (And.intro (r 2 (by decide)) (r 3 (by decide))))

theorem frontTest_public (s t : CPU)
    (pc : s.pc = t.pc) (src : s.reg 21#5 = t.reg 21#5) :
    observations testForward s = observations testForward t ∧ (observations testForward s).length ≤ 10 := by
  rw [test_bytes.1]
  simp (config := {decide := true}) [CPU.reg] at src
  simp (config := {decide := true}) [reduceInput,branchZero,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,src]

theorem backTest_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (s.reg 21#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants testBack s := by
  rw [test_bytes.2]
  simp (config := {decide := true}) [reduceInput,branchNonzero,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants]
  simpa [CPU.reg] using And.intro (r 0 (by decide)) (And.intro (r 1 (by decide))
    (And.intro (r 2 (by decide)) (r 3 (by decide))))

theorem backTest_public (s t : CPU)
    (pc : s.pc = t.pc) (src : s.reg 21#5 = t.reg 21#5) :
    observations testBack s = observations testBack t ∧ (observations testBack s).length ≤ 10 := by
  rw [test_bytes.2]
  simp (config := {decide := true}) [CPU.reg] at src
  simp (config := {decide := true}) [reduceInput,branchNonzero,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,src]

end Crypto.Kzg.BatchInverse.RISCV64
