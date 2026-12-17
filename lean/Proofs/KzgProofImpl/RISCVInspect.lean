import Proofs.KzgProofImpl.RISCVRead
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (canWrite_write64)


theorem inspect_grants (s : CPU)
    (r : ∀ j < 4, (Access.read (denominator s + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true)
    :
    DataGrants scan s := by
  unfold scan
  rw [probeStart_bytes,probeWord_bytes,probe_bytes]
  simp (config := {decide := true, maxSteps := 1000000}) [probeStartOps,probeWordOps,probeOps,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants,Access.permitted,canWrite_write64]
  have a := r 0 (by decide)
  have b := r 1 (by decide)
  have c := r 2 (by decide)
  have d := r 3 (by decide)
  simp (config := {decide := true, maxSteps := 1000000}) [denominator,CPU.reg,Access.permitted,BitVec.add_assoc] at a b c d
  simp [BitVec.add_assoc,a,b,c,d]

theorem inspect_public (s t : CPU) (pc : s.pc = t.pc)
    (roots : s.reg 20#5 = t.reg 20#5) (idx : s.reg 23#5 = t.reg 23#5) :
    observations scan s = observations scan t ∧ (observations scan s).length ≤ 30 := by
  unfold scan
  rw [probeStart_bytes,probeWord_bytes,probe_bytes]
  simp (config := {decide := true, maxSteps := 1000000}) [CPU.reg] at roots idx
  simp (config := {decide := true, maxSteps := 1000000}) [probeStartOps,probeWordOps,probeOps,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,roots,idx]

end Crypto.Kzg.ProofImpl.RISCV64
